/// A grammar for highlighting and navigation, not for checking: it knows tokens,
/// brackets and the heads of declarations, and leaves the rest to `vestrac`. It
/// accepts more than Vestra does, so that a file being typed stays coloured.
/// Keywords are those of `compiler/Sources/VestraSyntax/Token.swift`.

const KEYWORDS = [
  'forbid', 'deinit', 'return', 'if', 'else', 'match', 'case', 'default', 'for',
  'in', 'while', 'break', 'continue', 'do', 'catch', 'throw', 'throws', 'with',
  'using', 'where', 'comptime', 'copy', 'inout', 'sink', 'nonescaping', 'some',
  'dyn', 'linear', 'unique', 'try', 'as', 'derive', 'defer', 'capability', 'fn',
  'private', 'internal', 'package', 'public', 'extension',
];

module.exports = grammar({
  name: 'vestra',

  word: $ => $.identifier,
  extras: $ => [/\s/, $.line_comment, $.block_comment],

  rules: {
    source_file: $ => repeat($._item),

    _item: $ => choice(
      $.module_declaration,
      $.function_declaration,
      $.type_declaration,
      $.binding,
      $.member,
      $.call,
      $.attribute,
      $.block,
      $.parenthesized,
      $.bracketed,
      $.identifier,
      $.self,
      $.boolean,
      $.nil,
      $.number,
      $.string,
      $.multiline_string,
      $.byte_string,
      $.byte_character,
      $.keyword,
      $.operator,
      $.punctuation,
    ),

    module_declaration: $ => prec.right(seq(
      field('keyword', choice('module', 'import')),
      optional(field('name', $.dotted_name)),
    )),
    dotted_name: $ => prec.right(seq($.identifier, repeat(seq('.', $.identifier)))),

    function_declaration: $ => prec.right(seq('func', optional(field('name', $.identifier)))),
    type_declaration: $ => prec.right(seq(
      field('keyword', choice('struct', 'enum', 'protocol', 'typealias')),
      optional(field('name', $.identifier)),
    )),
    binding: $ => prec.right(seq(
      field('keyword', choice('let', 'var', 'const', 'static')),
      optional(field('name', $.identifier)),
    )),

    member: $ => prec.right(seq(
      choice('.', '?.'),
      optional(choice($.call, field('name', $.identifier))),
    )),
    call: $ => prec(1, seq(field('function', $.identifier), field('arguments', $.parenthesized))),
    attribute: $ => seq('@', field('name', $.identifier)),

    block: $ => seq('{', repeat($._item), '}'),
    parenthesized: $ => seq('(', repeat($._item), ')'),
    bracketed: $ => seq('[', repeat($._item), ']'),

    keyword: _ => choice(...KEYWORDS),
    self: _ => choice('self', 'Self'),
    boolean: _ => choice('true', 'false'),
    nil: _ => 'nil',

    identifier: _ => /[A-Za-z_][A-Za-z0-9_]*/,
    number: _ => token(choice(
      /0x[0-9A-Fa-f_]+/,
      /0b[01_]+/,
      /0o[0-7_]+/,
      /[0-9][0-9_]*(\.[0-9][0-9_]*)?([eE][+-]?[0-9_]+)?/,
    )),

    escape: _ => token.immediate(/\\(u\{[0-9A-Fa-f]+\}|x[0-9A-Fa-f]{2}|.)/),
    string: $ => seq('"', repeat(choice(token.immediate(prec(1, /[^"\\\n]+/)), $.escape)), token.immediate('"')),
    multiline_string: $ => seq('"""', repeat(choice(token.immediate(prec(1, /[^"\\]+/)), $.escape, token.immediate('"'), token.immediate('""'))), token.immediate('"""')),
    byte_string: _ => token(seq('b"', repeat(choice(/[^"\\\n]/, /\\./)), '"')),
    byte_character: _ => token(seq("b'", repeat(choice(/[^'\\\n]/, /\\./)), "'")),

    operator: _ => choice(
      '->', '=>', '=', '==', '!=', '<', '<=', '>', '>=', '<<', '>>', '<<=', '>>=', '&+=', '&-=', '&*=',
      '+', '-', '*', '/', '%', '+=', '-=', '*=', '/=', '%=', '&+', '&-', '&*',
      '&', '|', '^', '~', '!', '&&', '||', '&=', '|=', '^=', '?', '??', '..', '..<',
    ),
    punctuation: _ => choice(',', ':', ';'),

    line_comment: _ => token(seq('//', /[^\n]*/)),
    // Block comments nest.
    block_comment: $ => seq('/*', repeat(choice($.block_comment, /[^*\/]+/, '*', '/')), '*/'),
  },
});
