; Later patterns win in Zed.
(identifier) @variable

((identifier) @type
  (#match? @type "^[A-Z]"))

((identifier) @constant
  (#match? @constant "^[A-Z][A-Z0-9_]+$"))

(call function: (identifier) @function)

((call function: (identifier) @type)
  (#match? @type "^[A-Z]"))

(member name: (identifier) @property)
(member (call function: (identifier) @function.method))

(function_declaration "func" @keyword name: (identifier)? @function)
(type_declaration keyword: _ @keyword name: (identifier)? @type)
(binding keyword: _ @keyword)
(module_declaration keyword: _ @keyword)
(dotted_name (identifier) @title)

(attribute "@" @attribute name: (identifier) @attribute)

(keyword) @keyword
(self) @variable.special
(boolean) @boolean
(nil) @constant.builtin

(number) @number
(string) @string
(multiline_string) @string
(byte_string) @string
(byte_character) @string
(escape) @string.escape

(operator) @operator
(punctuation) @punctuation.delimiter
["." "?."] @punctuation.delimiter
["(" ")" "[" "]" "{" "}"] @punctuation.bracket

(line_comment) @comment
(block_comment) @comment

((line_comment) @comment.doc
  (#match? @comment.doc "^///"))
