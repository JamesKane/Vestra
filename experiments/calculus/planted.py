"""A search aimed at H8: python3 planted.py [programs] [first seed]

`main` always sets up the danger (separate variables, slots, one value that holds views of both,
a call, then a change), and the callees are random."""
import sys
from run import *
import run as RR
WR=View("w",R)
STRUCTS["X2"]=({"m":View("w",WR),"q":R},"")          # two levels
STRUCTS["X3"]=({"a":WR,"b":WR},"")                   # two slots
STRUCTS["X4"]=({"o":View("w",Opt(R)),"r":R},"")
STRUCTS["X5"]=({"c":View("w",St("C")),"r":R},"")
X=[St(n) for n in ("X","X2","X3","X4","X5")]
def program(self):
    r=self.rng; t=r.choice(X+X+[WR,View("w",WR),View("w",St("C")),View("w",St("X")),View("w",Opt(R))])
    self.types=[t,R,WR,INT]; self.calls=.4
    for i in range(r.choice([1,1,2])):
        ps=[(f"a{i}",r.choice(["inout","sink"]),t)]+([(f"b{i}",r.choice(["sink","read","inout"]),r.choice([R,WR,INT,t]))] if r.random()<.35 else [])
        f=self.function(f"f{i}",ps,r.choice([INT,INT,R]),r.choice([1,2,4]),None,False)
        if f: self.prog.append(f)
    if not self.prog: return None
    self.fn=Fn("main",[],INT,[]); b=self.sink=self.fn.body; self.env=[]
    def let(x,u,e): b.append(("let",x,e)); self.env.append((x,u))
    for x in ("i","j","k"): let(x,INT,("int",))
    for x,y in (("s","i"),("u","j")): let(x,R,("borrow","r",(y,)))
    let("c",St("C"),("make","C",[("borrow","r",("i",)),("int",)])); let("o",Opt(R),("nil",R))
    let("w",WR,("borrow","w",("s",)))
    r_=lambda: ("borrow","r",(r.choice("ijk"),))
    deep=("borrow","w",("w",))
    make={"X":[r_(),("borrow","w",("u",))],"X2":[deep,r_()],"X3":[("move",("w",)),("borrow","w",("u",))],"X4":[("borrow","w",("o",)),r_()],"X5":[("borrow","w",("c",)),r_()]}
    e=("make",t[1],make[t[1]]) if t[0]=="st" else {WR:("move",("w",)),View("w",WR):deep,View("w",St("C")):("borrow","w",("c",)),View("w",Opt(R)):("borrow","w",("o",))}.get(t)
    if e is None: let("x",St("X"),("make","X",make["X"])); e=("borrow","w",("x",))
    let("p",t,e)
    if not self.ok(): return None
    done=False
    for _ in range(6):
        f=r.choice(self.prog); a=self.args(f.params)
        if not a: continue
        b.append(("eval",("call",f.name,a)))
        if self.ok(): done=True; break
        b.pop()
    if not done: return None
    for _ in range(r.randrange(3)): self.step(b,0)
    for x in r.sample("ijk",r.choice([1,1,2])):
        b.append(("assign",(x,),("int",)))
        if not self.ok(): b.pop()
    for x,u in r.sample(self.env,len(self.env)):
        if nonescaping(u):
            b.append(("eval",("call","touch",[("read",(x,))])))
            if not self.ok(): b.pop()
    return self.prog+[self.fn] if self.ok(False) else None
RR.Gen.program=program
if __name__=="__main__":
    n=int(sys.argv[1]) if len(sys.argv)>1 else 20000; start=int(sys.argv[2]) if len(sys.argv)>2 else 0
    for name,rules in (("before H8 was closed",BEFORE_H8),("repaired",REPAIRED)):
        old=RR.shrink; RR.shrink=lambda p,*_:(p,None)
        found,k,m=RR.fuzz(rules,n,True,start,10**9); RR.shrink=old
        print(f"== directed, {name}: {k} accepted, {m} statements, {len(found)} went wrong",flush=True)
        for seed,prog,_ in found[:4]:
            q,why=RR.shrink(prog,rules,True); print(f"-- seed {seed}: {why and why[0]}\n{RR.show(q)}",flush=True)
