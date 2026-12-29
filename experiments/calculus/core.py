"""An executable core of SPEC.md §5.3-§5.5: a checker and an interpreter.

The checker transcribes the static rules. The interpreter runs a program and
raises Stuck where memory safety is really broken. A program the checker accepts
and the interpreter gets stuck on is a counterexample to the rules.
docs/05-core-calculus.md explains both. Standard library only.
"""
import copy
import itertools
import random

# ---- types -------------------------------------------------------------------
INT = ("int",)
ARENA = ("arena",)                                  # hands out storage, like §12.5
def View(m, t): return ("view", m, t)               # Span.of / MutSpan.of: one element
def Opt(t): return ("opt", t)
def Cell(t): return ("cell", t)                     # RawCell behind a safe wrapper
def St(n): return ("st", n)
def Arr(t): return ("arr", t)                       # [3]T
def Seg(t): return ("seg", t)                       # some elements of an array: only what a view views
def Slice(m, t): return View(m, Seg(t))             # Span[T] / MutSpan[T] of several elements
def Chunks(t): return ("chunks", t)                 # MutChunks[T], §5.3 rule 5
def Fun(params, ret, how=""):                       # nonescaping (T) -> U; how: "", "linear" or "shareable"
    return ("fun", tuple(params), ret, how)

def Err(members):
    """An error set: one member is its own type."""
    ms = tuple(sorted(set(members), key=str))
    return ms[0] if len(ms) == 1 else ("set", ms)
def members(e): return e[1] if e[0] == "set" else (e,)
def Res(t, *errors): return ("res", t, Err(errors))  # Result[T, A | B]

R, W = View("r", INT), View("w", INT)
STRUCTS = {                                         # name: (fields, flags)
    "S": ({"a": INT, "b": INT}, ""),
    "L": ({"id": INT}, "linear"),
    "U": ({"id": INT}, "unique"),
    "P": ({"x": W, "y": W}, ""),
    "Q": ({"r": R, "w": W}, ""),
    "C": ({"rest": R, "n": INT}, ""),
    "G": ({"w": W}, "linear"),                      # a guard: linear and nonescaping
    "H": ({"own": INT, "rest": R}, ""),
    "K": ({"f": Fun([], INT)}, ""),                  # structs that store a function value
    "X": ({"r": R, "m": View("w", R)}, ""),          # a view, and a slot it could be put in
    "V": ({"at": R}, ""),                            # an error that views something
    "M": ({"at": W}, "linear"),                      # and one that must be handled
    "J": ({"g": Fun([("read", Fun([], INT))], INT)}, ""),
    "D": ({"p": Opt(St("L")), "q": Opt(St("L"))}, ""),      # two slots for linear values
    "E": ({"p": Opt(St("L"))}, "linear"),                   # one, in a struct that is itself linear
}

def Two(t):
    """The pair that `split` gives."""
    n = "Two " + show_t(t); STRUCTS.setdefault(n, ({"l": Slice("w", t), "r": Slice("w", t)}, "")); return St(n)

def parts(t):
    if t[0] == "st": return list(STRUCTS[t[1]][0].values())
    if t[0] in ("opt", "cell", "arr", "seg"): return [t[1]]
    if t[0] == "chunks": return [Slice("w", t[1])]
    if t[0] == "res": return [t[1], t[2]]
    if t[0] == "set": return list(t[1])
    return []
def holds(t, f): return f(t) or any(holds(p, f) for p in parts(t))
def nonescaping(t): return holds(t, lambda u: u[0] in ("view", "fun"))
def can_write(t): return holds(t, lambda u: u[0] == "view" and u[1] == "w")
def outer_views(t):
    """The views and function values a value holds itself, not those behind a view."""
    return [t] if t[0] in ("view", "fun") else [u for p in parts(t) for u in outer_views(p)] * (2 if t[0] == "arr" else 1)      # an array holds several
def plants(t):
    """It holds a `MutSpan` of what holds a view. One behind a `Span` does not count: nothing is stored through that (M4)."""
    return any(u[0] == "view" and u[1] == "w" and nonescaping(u[2]) for u in outer_views(t))
def views_a_view(t):
    """A value of this type may hold a view of a place that holds a view."""
    return any(u[0] == "view" and (nonescaping(u[2]) or views_a_view(u[2])) for u in outer_views(t))
def one_route(t, several=True):
    """All that can be stored through it is one place, so a view found in there may go back in there."""
    if not several and t[0] == "arr": return one_route(t[1])
    return len(outer_views(t)) == 1 and not any(u[0] == "view" and plants(u[2]) for u in outer_views(t))
def linear(t): return holds(t, lambda u: u[0] == "st" and STRUCTS[u[1]][1] == "linear" or u[0] == "fun" and u[3] == "linear")
def copyable(t, funs=False):
    return not holds(t, lambda u: u[0] in ("arena", "cell") or u[0] == "view" and u[1] == "w"
                     or u[0] == "fun" and u[3] != "shareable" and not (funs and u[3] == "")
                     or u[0] == "st" and STRUCTS[u[1]][1] != "")

# ---- syntax ------------------------------------------------------------------
# path:  (root, step, ...)            a step is a field name or "*" (through a view), or an index:
#        "#0" "#1" "#2" of an array, "@0" "@1" of what a span views, "#?" "@?" if only known when it runs
# expr:  ("int",) ("nil",T) ("move",p) ("copy",p) ("borrow",m,p) ("make",S,[expr])
#        ("call",f,[arg]) ("take",p) ("unwrap",expr) ("new",T)     T: arena or cell
#        ("array",[expr]) ("span",m,p)                              [a, b, c]; p.span(), p.mutSpan()
#        ("callv",p,[arg])                                          calls a function value
#        ("try",expr) ("try?",expr) ("try!",expr)                   of a Result
#        ("okay",T,expr) ("fail",T,expr)                            a Result of type T
# arg:   ("read",p) ("inout",p) ("sink",expr) ("fn",type,[x],body)    a closure literal
#        ("rtemp",expr) ("itemp",expr)                a temporary, borrowed `read` or `inout`; it ends with the statement
# stmt:  ("let",x,expr) ("assign",p,expr) ("put",p,expr) ("eval",expr)
#        ("destructure",[x],p) ("if",cond,A,B) ("while",A) ("return",expr) ("break",) ("continue",)
#        ("for",m,x,p,A) ("forsink",x,p,A)      each element borrowed as x[0], or moved into x
#        ("throw",expr) ("do",A,[(T,x,B)]) ("match",expr,x,A,y,B)
#        a `catch`: T(let x), or all that is left if T is None; without a name if x is None
#        cond: None (either way) or ("isnil",p)

class Fn:
    def __init__(self, name, params, ret, body=None, bounded=None, disjoint=False, throws=()):
        self.throws, self.out = tuple(throws), Res(ret, *throws) if throws else ret      # §9: sugar for a Result
        self.name, self.params, self.ret, self.body = name, params, ret, body
        self.bounded, self.disjoint = bounded, disjoint     # bounded: [("by"|"through", param)]

def Body(name, params, ret, body):
    """The function that a closure's body is."""
    if ret[0] == "res": return Fn(name, params, ret[1], body, throws=members(ret[2]))
    return Fn(name, params, ret, body)

BUILTIN = {
    "alloc": Fn("alloc", [("self", "read", ARENA)], W, None, [("by", "self")], True),
    # Two pieces of one view, like split.
    "split": Fn("split", [("self", "inout", View("w", St("S")))], St("P")),
    # An ordinary writable view minted from a `read` receiver, as in A34-A36.
    "whole": Fn("whole", [("self", "read", ARENA)], W, None, [("by", "self")]),
    "mint": Fn("mint", [("self", "read", Cell(Opt(St("L"))))], View("w", Opt(St("L"))), None, [("by", "self")]),
    "get_mut": Fn("get_mut", [("self", "inout", Cell(Opt(St("L"))))], View("w", Opt(St("L")))),
    "uncell": Fn("uncell", [("self", "sink", Cell(Opt(St("L"))))], Opt(St("L"))),
}

ELEMENTS = {"i": INT, "r": R, "w": W, "o": Opt(St("L"))}
def array_builtins():
    for n, t in ELEMENTS.items():
        BUILTIN["split_" + n] = Fn("split_" + n, [("self", "inout", Slice("w", t))], Two(t))
        BUILTIN["chunks_" + n] = Fn("chunks_" + n, [("self", "inout", Slice("w", t))], Chunks(t))
        BUILTIN["next_" + n] = Fn("next_" + n, [("self", "inout", Chunks(t))], Opt(Slice("w", t)))      # does not hold the sequence
PIECES = {"next_" + n for n in ELEMENTS}

class Rules:
    """Which rules are on. AS_WRITTEN is SPEC.md before the change of 2026-12-26; REPAIRED is SPEC.md since."""
    def __init__(self, **kw):
        self.turns = False              # the former §5.3 rule 6: views that share a source take turns, by age
        self.any_access_is_use = True   # rule 6 counts borrowing or assigning into a holder as a use
        self.merge_check = True         # one value may not gather views that should take turns
        self.args_take_turns = True     # rule 6 counts an argument's place as a view of it
        self.nil_by_alias = True        # known-nil ends when any view sharing a source may write
        self.writable_needs_right = True  # a writable result needs a writable source, or @disjoint
        self.fun_copy = False           # a nonescaping function value may be copied
        self.fun_through_read = False   # one stored in a struct may be called through `read`
        self.nil_in_capture = False     # a closure body starts with what was known to be nil outside
        self.one_route = True           # H8: no part of an argument is stored behind another part
        self.own_stores = True          # False: nothing with a source is stored where the caller sees it, as in proofs/
        self.disjoint_as_held = True    # H9: a @disjoint result holds its sources as the arguments did, not all `read`
        self.temp_view = True           # M8 of docs/06: a temporary MutSpan is a source if the result may view it
        self.closure_source = False     # True: a function value is a source by default even if the result cannot hold it
        self.closure_temp = True        # M10: so is a closure literal that is lent
        self.anchors = False            # a @disjoint body returns only what another @disjoint call gave
        self.off = frozenset()          # mutations: rules deliberately broken, to test the search
        self.__dict__.update(kw)

AS_WRITTEN = Rules(turns=True, any_access_is_use=False, merge_check=False, nil_by_alias=False, args_take_turns=False,
                   writable_needs_right=False, one_route=False, disjoint_as_held=False, anchors=True, temp_view=False, closure_temp=False)
PATCHED = Rules(turns=True, writable_needs_right=False, args_take_turns=False, one_route=False,
                disjoint_as_held=False, anchors=True, temp_view=False, closure_temp=False)    # rule 6 kept, its wording tightened
CLOSURES_AS_WRITTEN = Rules(fun_copy=True, fun_through_read=True, nil_in_capture=True, one_route=False, disjoint_as_held=False,
                            temp_view=False, closure_temp=False)
REPAIRED = Rules()
BEFORE_M8, BEFORE_M10 = Rules(temp_view=False), Rules(closure_temp=False)
BEFORE_H8, BEFORE_H9 = Rules(one_route=False), Rules(disjoint_as_held=False)

class Reject(Exception):
    def __init__(self, tag, msg=""):
        super().__init__(f"{tag}: {msg}")
        self.tag = tag

def meet(s, t):
    """May two steps from one place lead to the same storage? §5.3 rule 4: only an array's elements at different constants do not."""
    return s == t or s[0] == t[0] == "@" or s[0] == t[0] == "#" and "?" in s + t
def overlap(p, q): return all(meet(s, t) for s, t in zip(p[1:], q[1:])) and p[0] == q[0]
def indexed(p): return any(s[0] in "#@" for s in p[1:])
def fixed(p): return not any(s in ("#?", "@?") for s in p)
def before_index(p):
    """What a closure captures for `p`: an index that is worked out in the body is not known outside."""
    return p[:next((i for i, s in enumerate(p) if s in ("#?", "@?")), len(p))]

def type_at(t, steps):
    """The type at a path, and whether every view on the way is writable."""
    w = True
    for s in steps:
        if s == "*":
            if t[0] != "view": raise Reject("type", "deref")
            w = w and t[1] == "w"
            t = t[2]
        elif s[0] in "#@":
            if t[0] != ("arr" if s[0] == "#" else "seg"): raise Reject("type", "index")
            t = t[1]
        else:
            if t[0] != "st" or s not in STRUCTS[t[1]][0]: raise Reject("type", s)
            t = STRUCTS[t[1]][0][s]
    return t, w

# ---- the checker ---------------------------------------------------------------
class Var:
    def __init__(self, t, mode="local", bound=frozenset()):
        self.t, self.mode, self.bound = t, mode, bound
        self.poison = None                       # why its views may no longer be used
        self.maybe, self.moved = set(), set()    # paths moved out: on some path / on every path
        self.nil = set()                         # paths known to be nil
        self.cap = False                         # captured by borrow by the closure being checked

# A source is (kind, key, access, anchor):
#   ("place", path, "r"|"w", anchor), ("own", param, "r"|"w", anchor), ("fresh", label, "w", False)

class Checker:
    def __init__(self, fns, rules=REPAIRED):
        self.fns, self.rules = {**BUILTIN, **fns}, rules
        self.types, self.outer, self.log = {}, (), {}
        self.came = {}                                    # parameters by name, those of enclosing functions too

    def check(self, fn, partial=False):
        self.fn, self.n = fn, itertools.count()
        self.vars, self.older, self.scopes, self.dead = {}, set(), [[]], False
        self.loops, self.partial, self.handlers = [], partial, []
        self.check_signature(fn)
        self.came = {x: t for x, _, t in fn.params}
        for x, mode, t in fn.params:
            b = {("own", x, "w" if can_write(t) else "r", False)} if nonescaping(t) else set()
            self.vars[x] = Var(t, mode, frozenset(b))
        self.stmts(fn.body)
        if partial or self.dead: return self
        if fn.ret != INT: raise Reject("no-return")
        self.leave(None)
        return self

    def check_signature(self, fn):
        if not (self.rules.writable_needs_right and can_write(fn.out)) or fn.disjoint: return
        for x, mode, t, by in contributions(fn, self.rules):
            if by and mode == "inout" or nonescaping(t) and can_write(t) and mode != "read": return
        raise Reject("needs-disjoint", fn.name)

    # -- state helpers
    def temp(self, t, bound=frozenset()):
        x = f"%{next(self.n)}"
        self.vars[x] = Var(t, "temp", frozenset(bound))
        return x

    def shares(self, u, v):
        """Do two holders share a source that is not merely an anchor of both?"""
        a = {}
        for s in self.vars[u].bound: a[s[:2]] = a.get(s[:2], True) and s[3]
        return any(s[:2] in a and not (s[3] and a[s[:2]]) for s in self.vars[v].bound)

    def born(self, v):
        """`v` holds a view made just now: every other holder is older."""
        for u in self.vars:
            if u != v and self.vars[u].bound: self.older.add((u, v))

    def inherit(self, v, u):
        """`v` now holds what `u` holds: it takes u's place in the order of ages."""
        for a, b in list(self.older):
            if a == u and b != v: self.older.add((v, b))
            if b == u and a != v: self.older.add((a, v))

    def spoil(self, v, why):
        if self.vars[v].poison is None: self.vars[v].poison = why

    def used(self, x):
        if self.vars[x].poison and "poison" not in self.rules.off:
            raise Reject("exclusivity", f"{x}: {self.vars[x].poison}")

    # -- the central judgement: an access to a place
    def access(self, p, k, overwrite=False, borrow=False, span=False):
        """k is "r" or "w". Moving, assigning, dropping and inout are all "w"."""
        x = p[0]
        if x not in self.vars: raise Reject("scope", x)
        v = self.vars[x]
        if type_at(v.t, p[1:])[0][0] == "seg" and not span: raise Reject("type", "the elements of a span are no value")
        if x in self.outer: q = before_index(p); self.log[q] = max(k, self.log.get(q, "r"))      # "w" > "r"
        whole = overwrite and len(p) == 1
        if not whole:
            self.used(x)
            for m in v.maybe:
                if p[:len(m)] == m and not (overwrite and m == p) or m[:len(p)] == p and not overwrite:
                    raise Reject("use-after-move", str(m))
        for y, o in self.vars.items():                       # §5.4: a live view holds its sources
            for kind, q, m, _ in o.bound:
                if kind == "place" and self.over(p, q) and (k == "w" or m == "w"):
                    self.spoil(y, f"{'.'.join(p)} was {'changed' if k == 'w' else 'read'}")
        if self.rules.turns and not whole and (self.rules.any_access_is_use or "*" in p or len(p) == 1 and not borrow):
            self.turn(x, k)
        if k == "w":
            v.nil = {n for n in v.nil if not self.over(n, p)}
            if self.rules.nil_by_alias and self.rules.turns:
                for y, o in self.vars.items():
                    if y != x and self.shares(x, y): o.nil = {n for n in o.nil if "*" not in n}

    def over(self, p, q):
        if "index" in self.rules.off: return p[:min(len(p), len(q))] == q[:min(len(p), len(q))]
        return overlap(p, q)

    def known_nil(self, p):
        if fixed(p) or "nil_index" in self.rules.off: self.vars[p[0]].nil.add(p)

    def turn(self, u, k):
        """§5.3 rule 6: using the older of two views ends the younger."""
        cu = can_write(self.vars[u].t) and k == "w"
        for a, b in self.older:
            if a == u and b in self.vars and (cu or can_write(self.vars[b].t)) and self.shares(a, b):
                self.spoil(b, f"the older {u} was used")

    def together(self, xs):
        """Values used at the same time: none spoiled, and none that must take turns."""
        for x in xs: self.used(x)
        if self.rules.turns and self.rules.merge_check:
            for a in xs:
                for b in xs:
                    if (a, b) in self.older and (can_write(self.vars[a].t) or can_write(self.vars[b].t)) and self.shares(a, b):
                        raise Reject("exclusivity", f"{a} and {b} must take turns")

    def held(self, p, m, t):
        """The bound of a borrow of `p`: the place, and what the way there or the value itself views."""
        x = p[0]
        first, w = type_at(self.vars[x].t, p[1:p.index("*") + 1])if "*" in p else (None, True)
        b = set() if not w else {("place", p, m, False)}
        if "*" in p or nonescaping(t): b |= self.vars[x].bound
        return b

    # -- expressions: each yields a fresh temporary
    def expr(self, e):
        k = e[0]
        if k == "int": return self.temp(INT)
        if k == "new":
            return self.temp(e[1])
        if k == "nil":
            x = self.temp(Opt(e[1])); self.vars[x].nil.add((x,)); return x
        if k in ("move", "copy"):
            p = e[1]; v = self.need(p[0]); t, _ = type_at(v.t, p[1:])
            known = set(v.nil)                          # a move ends it here, and the value takes it along
            if k == "copy":
                if not copyable(t, self.rules.fun_copy): raise Reject("copy-of-move-only")
                self.access(p, "r")
            else:
                if "*" in p or v.mode == "read" or indexed(p): raise Reject("move-out-of-borrow")
                if v.cap: raise Reject("move-out-of-capture", p[0])
                if any(STRUCTS[type_at(v.t, p[1:i])[0][1]][1] == "linear" for i in range(1, len(p))):
                    raise Reject("linear-not-consumed", "partial move")
                self.access(p, "w")
            x = self.temp(t, v.bound if nonescaping(t) else ())
            if v.bound: self.inherit(x, p[0])
            for n in known:
                if n[:len(p)] == p: self.vars[x].nil.add((x,) + n[len(p):])
            if k == "move":
                v.nil = {n for n in v.nil if not overlap(n, p)}
                for s in (v.maybe, v.moved): s.add(p)
            return x
        if k == "borrow":
            _, m, p = e; v = self.need(p[0]); t, w = type_at(v.t, p[1:])
            if m == "w": self.writable(p)
            b = self.held(p, m, t)
            self.access(p, m, borrow=True)
            x = self.temp(View(m, t), b); self.born(x); return x
        if k == "span":
            _, m, p = e; v = self.need(p[0]); t, _ = type_at(v.t, p[1:])
            if t[0] not in ("arr", "seg"): raise Reject("type", "span")
            if m == "w": self.writable(p)
            b = self.held(p, m, t); self.access(p, m, borrow=True, span=True)
            x = self.temp(Slice(m, t[1]), b); self.born(x); return x
        if k == "array":
            xs = [self.expr(a) for a in e[1]]; et = self.vars[xs[0]].t; self.types[id(e)] = et
            if len(xs) != 3 or any(self.vars[x].t != et for x in xs) or et[0] in ("fun", "res", "arena", "cell"): raise Reject("type", "array")
            self.together(xs)
            t = self.temp(Arr(et), frozenset().union(*(self.vars[x].bound for x in xs)))
            for i, x in enumerate(xs):
                self.vars[t].nil |= {(t, f"#{i}") + n[1:] for n in self.vars[x].nil}
                self.inherit(t, x); del self.vars[x]
            return t
        if k == "make":
            xs = [self.expr(a) for a in e[2]]
            want = list(STRUCTS[e[1]][0].values())
            if [self.vars[x].t for x in xs] != want: raise Reject("type", "make")
            self.together(xs)
            t = self.temp(St(e[1]), frozenset().union(*(self.vars[x].bound for x in xs)))
            for f, x in zip(STRUCTS[e[1]][0], xs):                       # a part known to be nil still is
                self.vars[t].nil |= {(t, f) + n[1:] for n in self.vars[x].nil}
                self.inherit(t, x); del self.vars[x]
            return t
        if k == "take":
            p = e[1]; v = self.need(p[0]); t, _ = type_at(v.t, p[1:])
            if t[0] != "opt": raise Reject("type", "take")
            self.writable(p); self.access(p, "w")
            x = self.temp(t, v.bound if nonescaping(t) else ())
            if v.bound: self.inherit(x, p[0])
            self.known_nil(p); return x
        if k == "unwrap":
            y = self.expr(e[1]); v = self.vars[y]
            if v.t[0] != "opt": raise Reject("type", "unwrap")
            v.t = v.t[1]; v.nil = set(); return y
        if k in ("okay", "fail"):
            y = self.expr(e[2]); t = e[1]; self.types[id(e[2])] = self.vars[y].t
            if t[0] != "res": raise Reject("type", k)
            self.fits(y, t[1] if k == "okay" else t[2], k == "fail")
            return self.wrap(y, t)
        if k in ("try", "try?", "try!"):
            y = self.expr(e[1]); t = self.vars[y].t
            if t[0] != "res": raise Reject("type", k)
            self.used(y)
            if k == "try?" and linear(t[2]): raise Reject("linear-not-consumed", "try? drops the error")
            if k == "try": self.fail(y, t[2])
            return self.open(y, Opt(t[1]) if k == "try?" else t[1])
        if k == "call": return self.call(e)
        if k == "callv":
            p = e[1]; v = self.need(p[0]); ft, _ = type_at(v.t, p[1:])
            if ft[0] != "fun": raise Reject("type", "callv")
            if ft[3] == "linear": callee = self.expr(("move", p))       # the call consumes it
            else: callee, _, _ = self.lend(p, ft)
            f = Fn("a function value", [(f"p{i}", m, t) for i, (m, t) in enumerate(ft[1])], ft[2])
            return self.call(("call", f, e[2]), [callee])
        raise ValueError(e)

    # -- errors
    def fits(self, y, t, error):
        u = self.vars[y].t
        if not (set(members(u)) <= set(members(t)) if error else u == t): raise Reject("type", "error set" if error else "result")

    def wrap(self, y, t):
        """`y` becomes the payload of an enum of type `t`. No place names what is in there."""
        self.used(y); v = self.vars[y]; v.t, v.nil = t, set(); return y

    def open(self, y, t):
        """The payload of type `t`, taken out of the enum `y`."""
        v = self.vars[y]; v.t, v.nil = t, set()
        if not nonescaping(t): v.bound = frozenset()
        return y

    def fail(self, y, e, result=True):
        """The error path of a `try` or a `throw`: the innermost `do`, or the function, gets the error. Then the
        other path. `result` says that `y` is the `Result` of a `try`, and not yet the error itself."""
        here = self.save()
        if result: self.open(y, e)
        for x in [x for x in self.unfinished() if x != y]:         # an unfinished expression is given up
            if "unfinished" in self.rules.off: self.vars[x].t = INT
            self.drop(x)
        if self.handlers:
            h = self.handlers[-1]
            for sc in reversed(self.scopes[h["depth"]:]):
                for x in reversed(sc): self.drop(x)
            v = self.vars.pop(y); self.vars["%error"] = v
            self.older = {("%error" if a == y else a, "%error" if b == y else b) for a, b in self.older}
            h["members"] |= set(members(e))
            if h["state"] and "catch" not in self.rules.off: self.join(h["state"])
            h["state"] = self.save()
        else: self.throw(y)
        self.load(here)

    def throw(self, y):
        """§9: out of the function, where no `do` is around."""
        if not self.fn.throws: raise Reject("type", "throws nothing")
        self.fits(y, Err(self.fn.throws), True)
        if "thrown" in self.rules.off: self.vars[y].bound = frozenset()
        self.leave(y)

    def lend(self, p, ft):
        """§7.4: calling, passing or capturing a nonescaping function value is an `inout` access
        to its place, though the parameter that holds it is `read`."""
        k = "r" if ft[3] == "shareable" or "exclusive" in self.rules.off else "w"
        if ft[3] == "linear": raise Reject("linear-not-consumed", "lent, not called")
        if k == "w" and len(p) > 1 and not self.rules.fun_through_read: self.writable(p)
        b = self.held(p, k, ft)
        self.access(p, k)
        return self.temp(View(k, ft), b), set(b), set()

    def closure(self, a, want):
        """A closure literal. The body is checked alone, over a copy of the state; what it did to the
        variables around it is then one access to each, all held by the closure value."""
        _, ft, names, body = a
        if want not in (None, ft): raise Reject("type", "closure")
        gone = {x for x in self.vars if x in (m := moves(body)) or ("called", x) in m and linear(self.vars[x].t)}
        moved = sorted(gone) if ft[3] == "linear" else []
        c = type(self)({}, self.rules); c.loops, c.partial, c.handlers = [], self.partial, []
        c.fns, c.n, c.types, c.older, c.dead = self.fns, self.n, self.types, set(), False
        c.fn = Body("closure", [(x, m, t) for x, (m, t) in zip(names, ft[1])], ft[2], body)
        c.came = {**self.came, **{x: t for x, _, t in c.fn.params}}
        c.vars = {x: copy.deepcopy(v) for x, v in self.vars.items() if x[0] != "%"}
        for x, v in c.vars.items():
            if x not in moved:
                v.cap = True
                if not self.rules.nil_in_capture: v.nil = set()          # an earlier run may have filled it
            elif v.mode == "read": raise Reject("move-out-of-borrow", x)
            elif v.cap: raise Reject("move-out-of-capture", x)
            else: v.mode = "local"
        c.outer = {x for x in c.vars if x not in moved}
        c.scopes = [list(moved)]
        for x, m, t in c.fn.params:
            if x in c.vars: raise Reject("scope", "name reused")
            c.vars[x] = Var(t, m, frozenset({("own", x, "w" if can_write(t) else "r", False)} if nonescaping(t) else ()))
        c.stmts(body)
        if not c.dead:
            if c.fn.ret != INT: raise Reject("no-return")
            c.leave(None)
        caps = []                                                        # overlapping captures are one
        for p in sorted(c.log, key=len):
            k = c.log[p]
            i = next((i for i, (q, _) in enumerate(caps) if p[:len(q)] == q), None)
            if i is None: caps.append((p, k))
            else: caps[i] = (caps[i][0], max(k, caps[i][1]))
        if ft[3] == "shareable" and any(k == "w" for _, k in caps): raise Reject("not-shareable")
        b = set()
        for p, k in caps:
            b |= self.held(p, k, type_at(self.vars[p[0]].t, p[1:])[0]); self.access(p, k)
        for x in moved:
            self.access((x,), "w"); v = self.vars[x]
            if nonescaping(v.t): b |= v.bound
        for x in moved + [p[0] for p, _ in caps]:                       # they must not disturb each other
            if nonescaping(self.vars[x].t): self.used(x)
        for x in moved:
            v = self.vars[x]; v.nil = set(); v.maybe.add((x,)); v.moved.add((x,))
        self.types[id(a)] = (caps, [(x, self.vars[x].t) for x in moved])
        if "frame" not in self.rules.off:                                # M18: what it captured is kept in the block that wrote it
            x = f"$captures{id(a)}"
            if x not in self.vars: self.vars[x] = Var(INT, "local", frozenset()); self.scopes[-1].append(x)
            b.add(("place", (x,), "r", False))
        return self.temp(ft, b)

    def need(self, x):
        if x not in self.vars: raise Reject("scope", x)
        return self.vars[x]

    def writable(self, p):
        v = self.need(p[0]); _, w = type_at(v.t, p[1:])
        if not w or v.mode == "read" or v.mode == "sink" and "*" not in p: raise Reject("not-writable", ".".join(p))

    def call(self, e, temps=()):
        _, name, args = e
        if name == "touch":                                   # any callee at all, §5 of the document
            params = []
            for i, a in enumerate(args):
                t = None if a[0] in ("sink", "rtemp", "itemp") else a[1] if a[0] == "fn" else type_at(self.need(a[1][0]).t, a[1][1:])[0]
                params.append((f"p{i}", {"fn": "sink", "rtemp": "read", "itemp": "inout"}.get(a[0], a[0]), t))
            f = Fn("touch", params, INT)
        else: f = name if isinstance(name, Fn) else self.fns[name]
        if name in ("whole", "mint") and self.rules.writable_needs_right: raise Reject("needs-disjoint", name)
        if len(args) != len(f.params): raise Reject("type", "arity")
        temps, given = list(temps), {}
        for a, (x, mode, t) in zip(args, f.params):
            if a[0] == "fn":
                if t[0] != "fun" or mode == "inout" or t[3] == "linear" and mode != "sink": raise Reject("type", "closure")
                y = self.closure(a, t); own = self.vars[y].bound; place = set()
                if "captures" in self.rules.off: own = frozenset()
                if mode == "read" and self.rules.closure_temp:           # lent: the value itself is a temporary
                    k = "r" if t[3] == "shareable" else "w"
                    place = {("place", (y,), k, False)}; y = self.temp(View(k, t), own | place)
            elif a[0] in ("rtemp", "itemp"):
                if mode != ("read" if a[0] == "rtemp" else "inout"): raise Reject("type", "mode")
                z = self.expr(a[1]); zt = self.types[id(a)] = self.vars[z].t; m = "w" if mode == "inout" else "r"
                if t is not None and zt != t or zt[0] in ("fun", "res"): raise Reject("type", "arg")
                if linear(zt): raise Reject("linear-not-consumed", "a temporary is only borrowed")
                b = self.held((z,), m, zt); self.access((z,), m)
                y = self.temp(View(m, zt), b); self.born(y)
                own = self.vars[z].bound if nonescaping(zt) else frozenset(); place = b - own
                if zt[:2] == ("view", "w") and not (self.rules.temp_view and views_a_view(f.out)): place = set()
                if f.name[:6] in ("split_", "chunks"): place = set()     # M15: pieces view the array, never the span
            elif a[0] != mode: raise Reject("type", "mode")
            elif mode == "read" and type_at(self.need(a[1][0]).t, a[1][1:])[0][0] == "fun":
                ft = type_at(self.vars[a[1][0]].t, a[1][1:])[0]
                if t != ft: raise Reject("type", "arg")
                y, own, place = self.lend(a[1], ft)
            elif mode == "sink":
                y = self.expr(a[1]); self.types[id(a)] = self.vars[y].t
                own = self.vars[y].bound; place = set()
                if t is not None and self.vars[y].t != t: raise Reject("type", "arg")
            else:
                p = a[1]; v = self.need(p[0]); pt, _ = type_at(v.t, p[1:])
                if t is not None and pt != t: raise Reject("type", "arg")
                m = "w" if mode == "inout" else "r"
                if m == "w": self.writable(p)
                b = self.held(p, m, pt)
                self.access(p, m)
                y = self.temp(View(m, pt), b)
                if self.rules.args_take_turns: self.born(y)
                elif v.bound and len(b) > 1: self.inherit(y, p[0])      # it stands for the view it came through
                own = v.bound if nonescaping(pt) else frozenset()
                place = b - own
            temps.append(y); given[x] = (own, place)
        self.together(temps)
        bound = set()
        if nonescaping(f.out):
            for x, mode, t, by in contributions(f, self.rules, True):
                own, place = given[x]
                bound |= own
                if by and mode != "sink" and not (mode == "read" and t[:2] == ("view", "r")) and f.name not in PIECES: bound |= place
            if "pieces" in self.rules.off and f.name[:6] in ("split_", "chunks"): bound = set()
            if "next" in self.rules.off and f.name in PIECES: bound = set()
            if f.disjoint:
                bound = {(k, q, m if self.rules.disjoint_as_held else "r", True) for k, q, m, _ in bound} | {("fresh", id(e), "w", False)}
        for y in temps: del self.vars[y]
        r = self.temp(f.out, bound)
        if bound: self.born(r)
        return r

    # -- statements
    def stmts(self, body):
        for s in body:
            if self.dead: raise Reject("unreachable")
            self.stmt(s)
            for x in self.unfinished(): self.drop(x)
            self.older = {(a, b) for a, b in self.older if a in self.vars and b in self.vars}     # or a loop never settles

    def unfinished(self):
        """The temporaries of this statement, and not those of a `match` around it."""
        around = {x for sc in self.scopes for x in sc}
        return [x for x in self.vars if x[0] == "%" and x not in around]

    def bind(self, x, t):
        """Give the temporary `t` a name."""
        if x in self.vars: raise Reject("scope", "name reused")
        v = self.vars.pop(t); v.mode = "local"
        v.nil = {(x,) + n[1:] for n in v.nil}
        self.vars[x] = v
        self.older = {(x if a == t else a, x if b == t else b) for a, b in self.older}
        self.scopes[-1].append(x)

    def stmt(self, s):
        k = s[0]
        if k == "let":
            t = self.expr(s[2]); self.used(t); self.bind(s[1], t)
        elif k == "eval":
            t = self.expr(s[1]); self.used(t)
            if self.vars[t].t[0] == "res": raise Reject("unused-result")
        elif k in ("assign", "put"):
            self.store(s[1], s[2], k == "put")
        elif k == "destructure":
            t = self.expr(("move", s[2])); v = self.vars[t]
            if v.t[0] != "st" or len(s[1]) != len(STRUCTS[v.t[1]][0]): raise Reject("type", "pattern")
            ys = []
            for ft in STRUCTS[v.t[1]][0].values():
                y = self.temp(ft, v.bound if nonescaping(ft) else ()); self.inherit(y, t); ys.append(y)
            del self.vars[t]
            for x, y in zip(s[1], ys): self.bind(x, y)
        elif k == "if":
            if s[1]: self.access(s[1][1], "r")
            if s[1] and type_at(self.vars[s[1][1][0]].t, s[1][1][1:])[0][0] != "opt": raise Reject("type")
            start = self.save()
            if s[1]: self.known_nil(s[1][1])
            self.block(s[2]); a = self.save()
            self.load(start); self.block(s[3])
            self.join(a)
        elif k == "while": self.repeat(lambda: self.block(s[1]))
        elif k == "for":
            _, m, x, p, body = s; v = self.need(p[0]); t, _ = type_at(v.t, p[1:])
            if t[0] not in ("arr", "seg"): raise Reject("type", "for")
            if m == "w": self.writable(p)
            b = self.held(p, m, t); self.access(p, m, borrow=True, span=True)
            it = self.temp(Slice(m, t[1]), b if "loop" not in self.rules.off else ()); self.scopes.append([it])      # held while the loop runs
            def once(): self.used(it); y = self.temp(View(m, t[1]), b); self.block(body, (x, y))
            self.repeat(once); self.scopes.pop()
            if not self.dead: self.drop(it)
        elif k == "forsink":
            _, x, p, body = s; a = self.expr(("move", p)); v = self.vars[a]; t = v.t
            if t[0] != "arr": raise Reject("type", "for sink")
            v.nil = set(); self.types[id(s)] = t[1]; self.scopes.append([a]); hard = linear(t) and "leave" not in self.rules.off
            if "leave" in self.rules.off: v.t = INT
            def once(): self.used(a); y = self.temp(t[1], self.vars[a].bound if nonescaping(t) else ()); self.block(body, (x, y))
            self.repeat(once, hard); self.scopes.pop()
            if not self.dead: self.vars[a].t = INT; self.drop(a)          # by now its elements are gone
        elif k in ("break", "continue"):
            if self.loops and k == "break" and self.loops[-1].get("hard"): raise Reject("linear-not-consumed", "a loop that consumes an array is left")
            if self.loops and k not in self.rules.off:
                loop = self.loops[-1]
                for sc in reversed(self.scopes[loop["depth"]:]):
                    for x in reversed(sc): self.drop(x)
                if k in loop: self.join(loop[k])
                loop[k] = self.save()
            elif not self.loops and not self.partial: raise Reject("type", f"{k} outside a loop")
            self.dead = True
        elif k == "return":
            t = self.expr(s[1])
            if self.vars[t].t != self.fn.ret: raise Reject("type", "return")
            self.leave(t); self.dead = True
            del self.vars[t]                            # it goes to the caller, a linear one too
        elif k == "throw":
            t = self.expr(s[1]); self.types[id(s)] = self.vars[t].t
            if any(m[0] not in ("int", "st") for m in members(self.vars[t].t)): raise Reject("type", "not an error")
            self.fail(t, self.vars[t].t, False); self.dead = True
            del self.vars[t]
        elif k == "match":                              # `match sink`, of a Result
            t = self.expr(s[1]); r = self.vars[t].t
            if r[0] != "res": raise Reject("type", "match")
            self.used(t); self.types[id(s)] = r
            self.scopes.append([x for x in self.unfinished() if x != t]); start = self.save()      # they last as long as the `match`
            self.block(s[3], (s[2], self.open(t, r[1]))); a = self.save()
            self.load(start); self.block(s[5], (s[4], self.open(t, r[2])))
            self.join(a); self.scopes.pop()
        elif k == "do":
            h = {"depth": len(self.scopes), "state": None, "members": set()}
            self.handlers.append(h); self.block(s[1]); self.handlers.pop()
            if not h["state"]:
                if self.partial: return                 # still being written
                raise Reject("type", "nothing to catch")
            ways, left = [self.save()], set(h["members"])
            for c in s[2]:
                if c[0] and c[0] not in left or not left: raise Reject("type", "catch")
                t = c[0] or Err(left); left = left - {t} if c[0] else set(); self.types[id(c)] = t
                self.load(h["state"]); self.open("%error", t)
                if c[1]: self.block(c[2], (c[1], "%error"))
                else: self.drop("%error"); self.block(c[2])       # not a use: what it viewed may be gone
                ways.append(self.save())
            if left and not self.partial: raise Reject("type", "catch is not exhaustive")
            for w in ways[:-1]: self.join(w)
        else: raise ValueError(s)

    def repeat(self, once, hard=False):
        for _ in range(20):
            before = self.save(); self.loops.append({"depth": len(self.scopes), "hard": hard})
            once(); out = self.loops.pop()
            if "continue" in out: self.join(out["continue"])
            self.join(before)
            if self.same(before): break
        else: raise Reject("no-fixpoint")
        if "break" in out: self.join(out["break"])

    def store(self, p, e, put):
        t = self.expr(e); v = self.need(p[0]); pt, _ = type_at(v.t, p[1:])
        if put:
            if pt != Opt(self.vars[t].t): raise Reject("type", "put")
        elif pt != self.vars[t].t: raise Reject("type", "assign")
        self.writable(p) if v.mode != "local" or len(p) > 1 else None
        if v.mode == "sink" and len(p) == 1: raise Reject("not-writable")
        if len(p) > 1 or not put: pass
        if not put and linear(pt) and not self.consumed(v, p, pt): raise Reject("slot-not-empty", ".".join(p))
        tnil = {n[1:] for n in self.vars[t].nil}
        self.access(p, "w", overwrite=not put)
        self.used(t)
        b = self.vars[t].bound
        if nonescaping(pt):
            if len(p) == 1 and not put and v.mode == "local" and not v.cap:          # replaces everything
                v.bound, v.poison = b, None
                self.older = {(x, y) for x, y in self.older if p[0] not in (x, y)}
                self.inherit(p[0], t)
            else:
                if self.rules.turns and self.rules.merge_check and len(p) > 1: self.together_with(p[0], t)
                for d in self.destinations(p):
                    self.may_store(d, b)
                    if "self" not in self.rules.off and any(s[0] == "place" and s[1][0] == d for s in b):
                        raise Reject("view-escapes", f"{d} would hold a view of itself")
                    if d in self.vars:
                        self.vars[d].bound |= b; self.inherit(d, t)
        for s in (v.maybe, v.moved):
            for m in [m for m in s if m[:len(p)] == p]: s.discard(m)
        if not put:
            for n in tnil: self.known_nil(p + n)
        del self.vars[t]

    def together_with(self, x, t):
        if ((x, t) in self.older or (t, x) in self.older) and self.shares(x, t) and (can_write(self.vars[x].t) or can_write(self.vars[t].t)):
            raise Reject("exclusivity", f"storing into {x} what must take turns with it")

    def destinations(self, p):
        """§5.4: a store through a view is a store into that view's sources, and into the view."""
        out = [p[0]]
        if "*" in p:
            for kind, q, _, _ in self.vars[p[0]].bound:
                d = q[0] if kind == "place" else ("own", q) if kind == "own" else None
                if d in self.vars and not nonescaping(self.vars[d].t): continue
                if d and d not in out: out.append(d)
        return out

    def may_store(self, d, b):
        if "store" in self.rules.off: return
        if isinstance(d, tuple): ok = {("own", d[1])} if self.rules.own_stores and (not self.rules.one_route or one_route(self.came[d[1]], "several" not in self.rules.off)) else set()
        elif d not in self.vars: return                  # only with a rule broken: what it viewed is gone
        elif self.vars[d].cap:
            if "capture" in self.rules.off: return
            ok = {s[:2] for s in self.vars[d].bound if not (s[0] == "place" and s[1][0] == d)}
        elif self.vars[d].mode in ("local", "temp", "sink"): return
        elif not self.rules.own_stores: ok = set()
        else: ok = {("own", d)}
        for s in b:
            if s[:2] not in ok: raise Reject("view-escapes", f"stored where the caller sees it: {s}")

    def consumed(self, v, p, t):
        if not linear(t): return True
        if any(p[:len(m)] == m for m in v.moved): return True
        if t[0] == "opt" and p in v.nil: return True
        if t[0] == "arr": return all(self.consumed(v, p + (f"#{i}",), t[1]) for i in range(3))
        if t[0] == "st" and STRUCTS[t[1]][1] != "linear":
            return all(self.consumed(v, p + (f,), ft) for f, ft in STRUCTS[t[1]][0].items())
        return False

    def drop(self, x):
        v = self.vars[x]
        if "linear" not in self.rules.off and not self.consumed(v, (x,), v.t): raise Reject("linear-not-consumed", x)
        for y, o in self.vars.items():
            if any(s[0] == "place" and s[1][0] == x for s in o.bound): self.spoil(y, f"{x} is gone")
        del self.vars[x]
        self.older = {(a, b) for a, b in self.older if x not in (a, b)}

    def block(self, body, given=None):
        self.scopes.append([])
        if given: self.used(given[1]); self.bind(*given)
        self.stmts(body)
        names = self.scopes.pop()
        if not self.dead:
            for x in reversed(names): self.drop(x)

    def leave(self, ret):
        for x in [x for sc in reversed(self.scopes) for x in reversed(sc)] + [x for x, m, _ in self.fn.params if m == "sink"]:
            self.drop(x)
        for x, mode, t in self.fn.params:
            if mode == "inout":
                if self.vars[x].maybe: raise Reject("use-after-move", f"{x} not whole at exit")
                if nonescaping(t): self.used(x)
        if ret is None: return
        self.used(ret)
        ok, some = set(), False
        for x, mode, t, by in contributions(self.fn, self.rules):
            some = True
            ok.add(("own", x))
            if by and mode != "sink" and not (mode == "read" and t[:2] == ("view", "r")): ok.add(("place", x))
        for kind, q, _, anchor in self.vars[ret].bound:
            if "return" in self.rules.off: break
            if kind == "fresh": fine = some
            elif self.rules.anchors and self.fn.disjoint and not anchor: fine = False
            else: fine = (kind, q[0] if kind == "place" else q) in ok
            if "returned" in self.rules.off and kind == "place" and q[0] in self.outer: fine = True
            if not fine: raise Reject("view-escapes", f"returned {kind} {q}")

    # -- control flow
    def save(self): return copy.deepcopy((self.vars, self.older, self.dead))
    def load(self, s): self.vars, self.older, self.dead = copy.deepcopy(s)
    def join(self, other):
        vars_, older, dead = other
        if dead: return
        if self.dead: self.load(other); return
        for x, v in self.vars.items():
            o = vars_[x]
            v.bound |= o.bound; v.poison = v.poison or o.poison
            v.maybe |= o.maybe; v.moved = {m for m in v.moved if any(m[:len(n)] == n for n in o.moved)} | {m for m in o.moved if any(m[:len(n)] == n for n in v.moved)}
            v.nil &= o.nil
        self.older |= older
    def same(self, s):
        return self.older == s[1] and all(vars(v) == vars(s[0][x]) for x, v in self.vars.items())

def moves(x):
    """The variables a closure body moves out of, whole or in part, nested closures included."""
    if not isinstance(x, (tuple, list)): return set()
    if x and x[0] == "move": return {x[1][0]}
    if x and x[0] == "destructure": return {x[2][0]}
    if x and x[0] == "forsink": return {x[2][0]} | moves(x[3])
    if x and x[0] == "callv": return moves(x[2]) | {("called", x[1][0])}      # a move if it is linear
    return set().union(*(moves(y) for y in x)) if x else set()

def may_hold_function(t):
    """A value of this type may hold a function value, or a view of a place that holds one."""
    return holds(t, lambda u: u[0] == "fun") or views_a_view(t)

def contributions(f, rules=REPAIRED, caller=False):
    """The parameters that give a result its sources: (name, mode, type, whether its place counts)."""
    for x, mode, t in f.params:
        entry = None if f.bounded is None else next((b for b, y in f.bounded if y == x), "no")
        if entry == "no" or mode == "read" and t == INT or mode == "sink" and not nonescaping(t): continue
        if entry is None and t is not None and t[0] == "fun" and ("forgets" in rules.off and caller or not rules.closure_source and not may_hold_function(f.out)): continue
        yield x, mode, t, entry != "through"

def bad_attribute(f):
    ts = {x: (m, t) for x, m, t in f.params}
    for b, x in f.bounded or []:
        m, t = ts[x]
        if m == "read" and t == INT or m == "sink" and not nonescaping(t): return True
        if b == "through" and not (nonescaping(t) and copyable(t) and copyable(f.out)): return True
    if f.bounded == []: return True
    if f.disjoint:
        cs = list(contributions(f))
        return not cs or any(m != "read" for _, m, _, _ in cs) or not nonescaping(f.out)
    return False

def check_program(prog, rules=REPAIRED):
    fns = {f.name: f for f in prog}
    for f in prog:
        if bad_attribute(f): raise Reject("attribute", f.name)
        Checker(fns, rules).check(f)

# ---- the interpreter --------------------------------------------------------------
class Stuck(Exception): pass
class Trap(Exception): pass
class Break(Exception): pass
class Continue(Exception): pass
class Ret(Exception):
    def __init__(self, v): self.v = v
class Thrown(Exception):
    """An error on its way: a member of the set, and its value."""
    def __init__(self, t, v): self.t, self.v = t, v
    def as_(self, e): return Case("in", self.t, self.v) if e[0] == "set" else self.v
class Case:
    """An enum at run time: which case, and the payload with its type."""
    def __init__(self, tag, t, v): self.tag, self.t, self.v = tag, t, v
    def thrown(self): return self.v.thrown() if isinstance(self.v, Case) and self.v.tag == "in" else Thrown(self.t, self.v)

class Clo:
    hook, frame = None, [True]
    """A closure at run time: captured places with their own borrows, and moved-in values."""
    def __init__(self, a, caps, owned): self.ft, self.names, self.body, self.caps, self.owned, self.busy = a[1], a[2], a[3], caps, owned, False
    def writes(self): return any(t.m == "w" for _, _, t in self.caps)

class Tag:
    """One borrow. It dies when something it excludes touches its storage."""
    clock = itertools.count()
    def __init__(self, parent, m): self.parent, self.m, self.live, self.guard, self.at = parent, m, True, False, next(Tag.clock)
    def under(self, u):
        t = self
        while t: 
            if t is u: return True
            t = t.parent
        return False

class Node:
    def __init__(self, t, up=None): self.t, self.up, self.alive, self.tags, self.v = t, up, True, [], None
    def kids(self):
        if self.t[0] in ("st", "arr") and self.v: return list(self.v.values())
        if self.t[0] in ("opt", "res", "set") and self.v: return self.v
        return []
    def inner(self):
        if self.t[0] == "cell" and self.v: return self.v
        if self.t[0] == "arena" and self.v: return self.v["all"]
        return []

class Part(Node):
    """Some elements of an array, as a span views them. A borrow of it is a borrow of each."""
    def __init__(self, t, arr, cells): self.t, self.up, self.cells = Seg(t), arr, cells
    alive = property(lambda self: self.up.alive and all(c.alive for c in self.cells))
    v = property(lambda self: self.up.v and self.cells)
    def kids(self): return self.cells

class Run:
    inside = None                                 # while a callee runs: use everything else it was given
    def __init__(self, prog, seed, strict):
        self.fns, self.rng, self.strict, self.fuel = {f.name: f for f in prog}, random.Random(seed), strict, 4000
        self.linears, self.temps, self.frame = 0, [], [True]

    def main(self, f):
        try: self.invoke(f, [])
        except Trap: pass

    # -- storage
    def write(self, n, v):
        """Put a value (a plain tree) into an empty node."""
        k = n.t[0]
        if k == "st": n.v = {f: self.new(t, v[f], n) for f, t in STRUCTS[n.t[1]][0].items()}
        elif k == "arr": n.v = {f: self.new(n.t[1], c, n) for f, c in v.items()}
        elif k == "opt": n.v = [] if v is None else [self.new(n.t[1], v, n)]
        elif k == "cell": n.v = [self.new(n.t[1], v, n)]
        elif k in ("res", "set"): n.tag = v.tag; n.v = [self.new(v.t, v.v, n)]
        elif k == "arena": n.v = {"whole": Node(INT, n), "all": []}; n.v["whole"].v = 0; n.v["all"].append(n.v["whole"])
        else: n.v = v
    def new(self, t, v, up=None):
        if t[0] == "seg": n = self.new(Arr(t[1]), v); return Part(t[1], n, n.kids())
        n = Node(t, up); self.write(n, v); return n
    def read(self, n):
        k = n.t[0]
        if n.v is None: raise Stuck("read of an uninitialized place")
        if k in ("st", "arr"): return {f: self.read(c) for f, c in n.v.items()}
        if k == "opt": return self.read(n.v[0]) if n.v else None
        if k == "cell": return self.read(n.v[0])
        if k in ("res", "set"): return Case(n.tag, n.v[0].t, self.read(n.v[0]))
        return 0 if k == "arena" else n.v
    def bury(self, n):
        for c in n.kids() + n.inner():
            self.bury(c); c.alive = False
        n.v = None
    def leaks(self, n):
        if n.v is None: return False
        if n.t[0] == "st" and STRUCTS[n.t[1]][1] == "linear" or n.t[0] == "fun" and n.t[3] == "linear": return True
        return any(self.leaks(c) for c in n.kids() + (n.inner() if n.t[0] == "cell" else []))

    def region(self, n, k):
        if isinstance(n, Part): return [m for c in n.cells for m in self.region(c, k)]
        out, up = [n], n.up
        while up: out.append(up); up = up.up
        def down(m):
            for c in m.kids() + (m.inner() if k == "w" else []): out.append(c); down(c)
        down(n)
        if n.up and n.up.t[0] == "arena":                    # `whole` covers every allocation
            out += n.up.v["all"] if n is n.up.v["whole"] else [n.up.v["whole"]]
        # Contents of a cell or arena are outside the exclusivity of the owner: stop there.
        if any(m.t[0] in ("cell", "arena") for m in out[1:]) and n.t[0] not in ("cell", "arena"):
            inside = []; m = n
            while m and m.t[0] not in ("cell", "arena"): inside.append(m); m = m.up
            if m: out = [o for o in out if o in inside or o not in ancestors(n)]
        return out

    def touch(self, n, tag, k):
        if not n.alive: raise Stuck("access to storage that is gone")
        if tag and not tag.live: raise Stuck("use of a view after a conflicting access")
        for m in self.region(n, k):
            for u in m.tags:
                if not u.live or k != "w" and u.m != "w" or tag and tag.under(u): continue
                if not self.strict and tag and tag.at > u.at: continue      # the younger may interrupt
                if u.guard: raise Stuck("a parameter's storage was accessed behind its back")
                u.live = False

    def at(self, env, p, k):
        if p[0] in env: (n, tag), rest = env[p[0]], p[1:]
        else:
            n, tag, rest = next((n, t, p[len(q):]) for q, n, t in env["captures"] if p[:len(q)] == q)
        for s in rest:
            if n.v is None: raise Stuck("path through an uninitialized place")
            if s == "*":
                self.touch(n, tag, "r"); n, tag = n.v
                if not tag.live: raise Stuck("use of a view after a conflicting access")
            elif s[0] == "@":
                if s != "@?" and int(s[1]) >= len(n.cells) or not n.cells: raise Trap()          # out of bounds
                n = self.rng.choice(n.cells) if s == "@?" else n.cells[int(s[1])]
            else: n = n.v[self.rng.choice(sorted(n.v)) if s == "#?" else s]
        self.touch(n, tag, k)
        return n, tag

    def view(self, n, tag, m):
        t = Tag(tag, m)
        for c in n.cells if isinstance(n, Part) else [n]: c.tags.append(t)
        return (n, t)
    def part(self, n): return n if isinstance(n, Part) else Part(n.t[1], n, n.kids())

    # -- evaluation
    def expr(self, env, e):
        self.fuel -= 1
        if self.fuel < 0: raise Trap()
        k = e[0]
        if k == "int": return 1
        if k == "new":
            return None if e[1][0] == "cell" else 0
        if k == "nil": return None
        if k == "copy": return self.read(self.at(env, e[1], "r")[0])
        if k == "move":
            n, _ = self.at(env, e[1], "w"); v = self.read(n); self.bury(n); return v
        if k == "borrow":
            n, tag = self.at(env, e[2], e[1])
            if n.v is None: raise Stuck("borrow of an uninitialized place")
            return self.view(n, tag, e[1])
        if k == "span":
            n, tag = self.at(env, e[2], e[1])
            if n.v is None: raise Stuck("borrow of an uninitialized place")
            return self.view(self.part(n), tag, e[1])
        if k == "array":
            vs = []
            for a in e[1]:
                try: vs.append(self.expr(env, a))
                except Thrown: self.given_up([(self.types[id(e)], v) for v in vs]); raise
            return {f"#{i}": v for i, v in enumerate(vs)}
        if k == "make":
            fs, vs = STRUCTS[e[1]][0], []
            for a in e[2]:
                try: vs.append(self.expr(env, a))
                except Thrown: self.given_up(zip(fs.values(), vs)); raise
            return dict(zip(fs, vs))
        if k == "okay": return Case("ok", e[1][1], self.expr(env, e[2]))
        if k == "fail": return Case("err", e[1][2], self.set_value(e[1][2], self.expr(env, e[2]), e[2]))
        if k in ("try", "try?", "try!"):
            v = self.expr(env, e[1])
            if v.tag == "ok": return v.v
            if k == "try!": raise Trap()
            if k == "try?": return None
            raise v.thrown()
        if k == "take":
            n, _ = self.at(env, e[1], "w"); v = self.read(n); self.bury(n); n.v = []; return v
        if k == "unwrap":
            v = self.expr(env, e[1])
            if v is None: raise Trap()
            return v
        if k == "call":
            return self.with_args(env, e[2], self.fns[e[1]].params if e[1] in self.fns else None,
                                  lambda args: self.builtin(e[1], args) if e[1] in BUILTIN or e[1] == "touch" else self.invoke(self.fns[e[1]], args))
        if k == "callv":
            n, _ = self.at(env, e[1], "r"); f = n.v
            if f is None: raise Stuck("call of a function value that is gone")
            if f.ft[3] == "linear": n.v = None
            return self.with_args(env, e[2], [(x, m, t) for x, (m, t) in zip(f.names, f.ft[1])], lambda args: self.run_closure(f, args))

    def set_value(self, t, v, e):
        """An error as a value of the set `t`."""
        if t[0] != "set" or isinstance(v, Case): return v
        return Case("in", self.types[id(e)], v)
    def given_up(self, vs):
        for t, v in vs:
            if self.leaks(self.new(t, v)): raise Stuck("linear value lost in an unfinished expression")

    def closure(self, env, a):
        caps, moved = self.types[id(a)]
        c = [(p,) + self.at(env, p, k) + (k,) for p, k in caps]
        owned = []
        for x, t in moved:
            n, _ = self.at(env, (x,), "w"); owned.append((x, t, self.read(n))); self.bury(n)
        f = Clo(a, [(p, *self.view(n, tag, k)) for p, n, tag, k in c], owned)
        f.frame = self.frame; return f

    def run_closure(self, f, args):
        if not f.frame[0]: raise Stuck("the captures of a closure are gone")
        if f.busy and f.writes(): raise Stuck("a closure was entered again while running")
        busy, f.busy = f.busy, True
        try:
            if f.hook: f.hook()
            return self.invoke(Body("closure", [(x, m, t) for x, (m, t) in zip(f.names, f.ft[1])], f.ft[2], f.body), args, f)
        finally: f.busy = busy

    def with_args(self, env, given, params, body):
        args = []
        for i, a in enumerate(given):
            if a[0] == "fn":
                f = self.closure(env, a)
                if params is None or params[i][1] == "sink": args.append(("sink", f))
                else: n = self.new(a[1], f); self.temps.append(n); args.append(("read",) + self.view(n, None, "r"))
            elif a[0] in ("rtemp", "itemp"):
                n = self.new(self.types[id(a)], self.expr(env, a[1])); self.temps.append(n)
                args.append(("read",) + self.view(n, None, "r") if a[0] == "rtemp" else ("inout",) + self.view(n, None, "w"))
            elif a[0] == "sink":
                try: args.append(("sink", self.expr(env, a[1])))
                except Thrown: self.given_up([(self.types[id(b)] if b[0] == "sink" else b[1], c[1]) for b, c in zip(given, args) if c[0] == "sink"]); raise
            else:
                m = "w" if a[0] == "inout" else "r"
                n, tag = self.at(env, a[1], m)
                if n.v is None: raise Stuck("argument is uninitialized")
                args.append((a[0],) + self.view(n, tag, m))
        guards = [a[2] for a in args if a[0] != "sink"]
        for a in args:
            if a[0] != "sink" and not a[2].live: raise Stuck("arguments conflict")
        for g in guards: g.guard = True
        try: return body(args)
        finally:
            for g in guards: g.guard = False

    def builtin(self, f, args):
        if f == "uncell": return args[0][1]
        if f == "touch":                          # a callee that uses everything it was given, twice
            def use(a):
                if a[0] == "sink": self.deep_value(a[1])
                elif a[0] == "read" and a[1].t[0] == "fun": self.touch(a[1], a[2], "r"); self.poke(a[1].v)      # a call writes nothing there
                else: self.deep(a[1], a[2], "w" if a[0] == "inout" else "r")
            def others(i):                        # what a closure written in the callee may capture and use
                for j, a in enumerate(args):
                    if j != i and not (a[0] == "sink" and self.has_linear(a[1])): use(a)
            for _ in range(2):
                for i, a in enumerate(args):
                    keep, self.inside = self.inside, lambda i=i: others(i)
                    try: use(a)
                    finally: self.inside = keep
            return 1
        n, tag = args[0][1:]
        if f == "alloc":
            c = Node(INT, n); c.v = 0; n.v["all"].append(c); return self.view(c, None, "w")
        if f == "whole": return self.view(n.v["whole"], None, "w")
        if f == "mint": return self.view(n.v[0], None, "w")
        if f == "get_mut": return self.view(n.v[0], tag, "w")
        if f[:6] == "split_":
            self.touch(n, tag, "r"); s, st = n.v
            self.touch(s, st, "w"); i = self.rng.randrange(len(s.cells) + 1)
            return {"l": self.view(Part(s.t[1], s.up, s.cells[:i]), st, "w"), "r": self.view(Part(s.t[1], s.up, s.cells[i:]), st, "w")}
        if f[:7] == "chunks_":
            self.touch(n, tag, "r"); s, st = n.v
            self.touch(s, st, "w"); return self.view(s, st, "w")
        if f[:5] == "next_":
            self.touch(n, tag, "w"); s, st = n.v
            if not st.live: raise Stuck("use of a view after a conflicting access")
            if not s.cells: return None
            i = self.rng.randrange(1, 3); self.touch(Part(s.t[1], s.up, s.cells[:i]), st, "w")
            n.v = (Part(s.t[1], s.up, s.cells[i:]), st)
            return self.view(Part(s.t[1], s.up, s.cells[:i]), st, "w")
        if f == "split":
            self.touch(n, tag, "r"); s, st = n.v
            self.touch(s, st, "w")
            return {"x": self.view(s.v["a"], st, "w"), "y": self.view(s.v["b"], st, "w")}

    def deep(self, n, tag, k):
        self.touch(n, tag, k)
        if n.v is None: raise Stuck("read of an uninitialized place")
        if n.t[0] == "view":
            m, t = n.v; self.deep(m, t, "w" if k == "w" and n.t[1] == "w" else "r")
        if n.t[0] == "chunks": self.deep(*n.v, k)
        if n.t[0] == "fun" and n.t[3] != "linear" and (k == "w" or n.t[3] == "shareable" or self.rules.fun_through_read): self.poke(n.v)
        for c in n.kids(): self.deep(c, tag, k)
    def poke(self, f):
        """Call a function value with made-up arguments. A closure among them uses whatever else
        the callee was given, so two of them that reach one closure are found out."""
        inside, self.inside, args = self.inside, None, []
        def hook():
            keep, self.inside = self.inside, None
            try: inside()
            finally: self.inside = keep
        for m, t in f.ft[1]:
            if m == "sink": args.append(("sink", default(t)))
            else: args.append((m,) + self.view(self.new(t, self.some_view(t)), None, "w" if m == "inout" else "r"))
            v = args[-1][1].v if m != "sink" else args[-1][1]
            if inside and isinstance(v, Clo): v.hook = hook
        try: self.run_closure(f, args)
        finally: self.inside = inside
    def has_linear(self, v):
        if isinstance(v, Clo): return v.ft[3] == "linear"
        if isinstance(v, Case): return self.has_linear(v.v)
        return isinstance(v, dict) and ("id" in v or any(self.has_linear(c) for c in v.values()))
    def some_view(self, t):
        if t[0] in ("arr", "seg"): return {f"#{i}": self.some_view(t[1]) for i in range(3)}
        if t[0] == "chunks": return self.some_view(Slice("w", t[1]))
        return self.view(self.new(t[2], self.some_view(t[2])), None, t[1]) if t[0] == "view" else default(t)
    def deep_value(self, v):
        if isinstance(v, Clo):
            if v.ft[3] != "linear" or v.body is not None: self.poke(v)
            if v.ft[3] == "linear": v.body = None
        if isinstance(v, Case): self.deep_value(v.v)
        if isinstance(v, tuple): self.deep(v[0], v[1], v[1].m)
        elif isinstance(v, dict):
            for c in v.values(): self.deep_value(c)

    def invoke(self, f, args, closure=None):
        self.fuel -= 1
        if self.fuel < 0: raise Trap()
        env, locals_ = {"captures": closure.caps if closure else []}, []
        for x, t, v in closure.owned if closure else []:
            env[x] = (self.new(t, v), None); locals_.append(x)
        for (x, mode, t), a in zip(f.params, args):
            if a[0] == "sink": env[x] = (self.new(t, a[1]), None); locals_.append(x)
            else: env[x] = a[1:]
        ret, tag = 1, "ok"
        try: self.block(env, f.body)
        except Ret as r: ret = r.v
        except Thrown as r: ret, tag = r.as_(f.out[2]), "err"
        if f.throws: ret = Case(tag, f.out[1 if tag == "ok" else 2], ret)
        for x in locals_: self.kill(env, x)
        for (x, mode, t), a in zip(f.params, args):
            if mode == "inout" and self.hole(a[1]): raise Stuck("inout argument left uninitialized")
        return ret
    def hole(self, n): return n.v is None or any(self.hole(c) for c in n.kids())

    def kill(self, env, x):
        n, _ = env.pop(x)
        if self.leaks(n): raise Stuck(f"linear value lost in {x}")
        self.touch(n, None, "w"); self.bury(n); n.alive = False

    def block(self, env, body, given=None):
        mine = []
        def bind(x, t, v): env[x] = (self.new(t, v), None); mine.append(x)
        if given: bind(*given)
        around, self.frame = self.frame, [True]
        def close():
            self.frame[0] = False; self.frame = around
            for x in reversed(mine): self.kill(env, x)
        try:
            for s in body:
                keep, self.temps = self.temps, []
                try: self.stmt(env, s, bind)
                finally:
                    mine_, self.temps = self.temps, keep
                    for n in reversed(mine_):                       # a temporary ends with its statement
                        if self.leaks(n): raise Stuck("linear value lost in a temporary")
                        self.touch(n, None, "w"); self.bury(n); n.alive = False
        except (Ret, Break, Continue, Thrown): close(); raise
        close()

    def stmt(self, env, s, bind):
        k = s[0]
        if k == "let": bind(s[1], self.types[id(s)], self.expr(env, s[2]))
        elif k == "eval":
            v = self.expr(env, s[1]); t = self.types[id(s)]
            if self.leaks(self.new(t, v)): raise Stuck("linear value discarded")
        elif k in ("assign", "put"):
            v = self.expr(env, s[2])
            n, _ = self.at(env, s[1], "w")
            if k == "put" and n.v: raise Trap()
            if self.leaks(n): raise Stuck("linear value overwritten")
            self.bury(n); self.write(n, v)
        elif k == "destructure":
            v = self.expr(env, ("move", s[2])); t = self.types[id(s)]
            for x, (f, ft) in zip(s[1], STRUCTS[t[1]][0].items()): bind(x, ft, v[f])
        elif k == "if":
            if s[1]: c = not self.at(env, s[1][1], "r")[0].v
            else: c = self.rng.random() < .5
            self.block(env, s[2] if c else s[3])
        elif k == "while":
            for _ in range(self.rng.randrange(4)):
                try: self.block(env, s[1])
                except Break: break
                except Continue: pass
        elif k == "for":
            _, m, x, p, body = s; n, tag = self.at(env, p, m); n = self.part(n); t = View(m, n.t[1])
            _, it = self.view(n, tag, m)
            for c in list(n.cells):
                if not it.live: raise Stuck("the array changed under a loop")
                self.touch(c, it, m)
                try: self.block(env, body, (x, t, self.view(c, it, m)))
                except Break: break
                except Continue: pass
        elif k == "forsink":
            _, x, p, body = s; t = self.types[id(s)]; vs = list(self.expr(env, ("move", p)).values())
            while vs:
                try: self.block(env, body, (x, t, vs.pop(0)))
                except Continue: pass
                except (Break, Ret, Thrown) as out:
                    self.given_up([(t, v) for v in vs])
                    if isinstance(out, Break): break
                    raise
        elif k == "break": raise Break()
        elif k == "continue": raise Continue()
        elif k == "return": raise Ret(self.expr(env, s[1]))
        elif k == "throw":
            v = self.expr(env, s[1]); raise v.thrown() if isinstance(v, Case) else Thrown(self.types[id(s)], v)
        elif k == "match":
            v = self.expr(env, s[1]); t = self.types[id(s)]
            if v.tag == "ok": self.block(env, s[3], (s[2], t[1], v.v))
            else: self.block(env, s[5], (s[4], t[2], v.v))
        elif k == "do":
            try: self.block(env, s[1])
            except Thrown as x:
                c = next(c for c in s[2] if c[0] in (None, x.t)); t = self.types[id(c)]; v = x.v if c[0] else x.as_(t)
                if not c[1] and self.leaks(self.new(t, v)): raise Stuck("linear value discarded")
                self.block(env, c[2], (c[1], t, v) if c[1] else None)

def default(t):
    if t[0] == "st": return {f: default(ft) for f, ft in STRUCTS[t[1]][0].items()}
    if t[0] in ("arr", "seg"): return {f"#{i}": default(t[1]) for i in range(3)}
    if t[0] == "res": return Case("ok", t[1], default(t[1]))
    if t[0] == "set": return Case("in", t[1][0], default(t[1][0]))
    if t[0] == "fun": return Clo(("fn", t, [f"q{i}" for i in range(len(t[1]))], []), [], [])
    return 1 if t[0] == "int" else None

def ancestors(n):
    out = []
    while n.up: n = n.up; out.append(n)
    return out

class Typed(Checker):
    """Records the types the interpreter needs. Runs with every safety rule as given."""
    def check(self, fn, types):
        self.types = types; return super().check(fn)
    def stmt(self, s):
        if s[0] == "let":
            super().stmt(s)
            self.types[id(s)] = self.vars[s[1]].t
        elif s[0] == "eval":
            t = self.expr(s[1]); self.used(t); self.types[id(s)] = self.vars[t].t
            if self.vars[t].t[0] == "res": raise Reject("unused-result")
        else:
            if s[0] == "destructure": self.types[id(s)] = type_at(self.vars[s[2][0]].t, s[2][1:])[0]
            super().stmt(s)

def execute(prog, rules, seeds=range(6), strict=False):
    """Run an accepted program. Returns None, or what went wrong and with which seed."""
    fns, types = {f.name: f for f in prog}, {}
    for f in prog: Typed(fns, rules).check(f, types)
    for seed in seeds:
        run = Run(prog, seed, strict); run.types, run.rules = types, rules
        try: run.main(prog[-1])
        except Stuck as x: return str(x), seed
    return None

# ---- printing, in Vestra's syntax where there is one ---------------------------------
def show_t(t):
    if t[0] == "fun":
        how = {"": "nonescaping ", "linear": "nonescaping linear ", "shareable": "@shareable nonescaping "}[t[3]]
        return how + "(" + ", ".join(("" if m == "read" else m + " ") + show_t(u) for m, u in t[1]) + ") -> " + ("Unit" if t[2] == INT else show_t(t[2]))
    if t[0] in ("arr", "chunks"): return ("[3]" if t[0] == "arr" else "MutChunks[") + show_t(t[1]) + "]" * (t[0] == "chunks")
    if t[0] == "seg": return show_t(t[1]) + ", many"
    if t[0] == "view": return ("MutSpan[" if t[1] == "w" else "Span[") + show_t(t[2]) + "]"
    if t[0] == "res": return f"Result[{show_t(t[1])}, {show_t(t[2])}]"
    if t[0] == "set": return " | ".join(map(show_t, t[1]))
    return {"int": lambda: "Int", "arena": lambda: "Arena", "opt": lambda: show_t(t[1]) + "?",
            "cell": lambda: f"Cell[{show_t(t[1])}]", "st": lambda: t[1]}[t[0]]()
def show_p(p):
    return p[0] + "".join(("" if s == "*" and p[i + 2:] and p[i + 2][0] == "@" else "[0]") if s == "*" else "[i]" if s[1:] == "?" else f"[{s[1:]}]" if s[0] in "#@" else "." + s for i, s in enumerate(p[1:]))
def show_e(e):
    k = e[0]
    if k == "int": return "1"
    if k == "new": return show_t(e[1]) + ".new()"
    if k == "nil": return "nil"
    if k == "move": return show_p(e[1])
    if k == "copy": return "copy " + show_p(e[1])
    if k == "borrow": return ("MutSpan.of(&" if e[1] == "w" else "Span.of(") + show_p(e[2]) + ")"
    if k == "span": return show_p(e[2]) + (".mutSpan()" if e[1] == "w" else ".span()")
    if k == "array": return "[" + ", ".join(map(show_e, e[1])) + "]"
    if k == "make": return e[1] + "(" + ", ".join(f"{f}: {show_e(a)}" for f, a in zip(STRUCTS[e[1]][0], e[2])) + ")"
    if k == "take": return show_p(e[1]) + ".take()"
    if k == "unwrap": return show_e(e[1]) + "!"
    if k in ("okay", "fail"): return f"{show_t(e[1])}.{'ok' if k == 'okay' else 'err'}({show_e(e[2])})"
    if k in ("try", "try?", "try!"): return f"({k} {show_e(e[1])})"
    a = ["{ " + (", ".join(x[2]) + " => " if x[2] else "") + "; ".join(show_s(s, 0).strip() for s in x[3]) + " }" if x[0] == "fn" else "&" + show_p(x[1]) if x[0] == "inout" else "&" * (x[0] == "itemp") + show_e(x[1]) if x[0] in ("sink", "rtemp", "itemp") else show_p(x[1]) for x in e[2]]
    return f"{show_p(e[1]) if k == 'callv' else e[1]}({', '.join(a)})"
def show_s(s, d=1):
    i, k = "    " * d, s[0]
    if k == "let": return f"{i}var {s[1]} = {show_e(s[2])}\n"
    if k == "eval": return f"{i}_ = {show_e(s[1])}\n" if s[1][0] not in ("call", "callv") or s[1][1] in BUILTIN else f"{i}{show_e(s[1])}\n"
    if k == "assign": return f"{i}{show_p(s[1])} = {show_e(s[2])}\n"
    if k == "put": return f"{i}{show_p(s[1])}.put({show_e(s[2])})\n"
    if k == "destructure": return f"{i}var ({', '.join(s[1])}) = {show_p(s[2])}      // destructured\n"
    if k in ("break", "continue"): return f"{i}{k}\n"
    if k in ("return", "throw"): return f"{i}{k} {show_e(s[1])}\n"
    if k == "do":
        out = f"{i}do {{\n" + "".join(show_s(x, d + 1) for x in s[1]) + i + "}"
        for t, x, b in s[2]: out += " catch" + (f" {t[1]}({'let ' + x if x else '_'})" if t and t[0] == "st" else f" {show_t(t)}({'let ' + x if x else '_'})" if t else f" let {x}" if x else "") + " {\n" + "".join(show_s(y, d + 1) for y in b) + i + "}"
        return out + "\n"
    if k == "match": return f"{i}match sink {show_e(s[1])} {{\n{i}.ok({s[2]}):\n" + "".join(show_s(x, d + 1) for x in s[3]) + f"{i}.err({s[4]}):\n" + "".join(show_s(x, d + 1) for x in s[5]) + i + "}\n"
    if k in ("for", "forsink"): return f"{i}for {'inout ' if s[1] == 'w' and k == 'for' else ''}{s[-3]} in {'sink ' if k == 'forsink' else ''}{show_p(s[-2])} {{\n" + "".join(show_s(x, d + 1) for x in s[-1]) + i + "}\n"
    if k == "while": return f"{i}while maybe() {{\n" + "".join(show_s(x, d + 1) for x in s[1]) + i + "}\n"
    c = f"{show_p(s[1][1])} == nil" if s[1] else "maybe()"
    return f"{i}if {c} {{\n" + "".join(show_s(x, d + 1) for x in s[2]) + (f"{i}}} else {{\n" + "".join(show_s(x, d + 1) for x in s[3]) if s[3] else "") + i + "}\n"
array_builtins()

def show(prog):
    out = ""
    for f in prog:
        if f.bounded: out += "@bounded(" + ", ".join(f"{b}: {x}" for b, x in f.bounded) + ") "
        if f.disjoint: out += "@disjoint "
        ps = ", ".join(f"_ {x}: {'' if m == 'read' else m + ' '}{show_t(t)}" for x, m, t in f.params)
        out += f"func {f.name}({ps})" + (f" throws({show_t(f.out[2])})" if f.throws else "") + (f" -> {show_t(f.ret)}" if f.ret != INT else "") + " {\n"
        out += "".join(show_s(s) for s in f.body) + "}\n"
    return out
