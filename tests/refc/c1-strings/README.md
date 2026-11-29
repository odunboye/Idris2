# DEL/C1 string literal regression

C universal character names cannot encode U+007F through U+009F. RefC must emit
DEL as one byte and the C1 range as valid two-byte UTF-8 (C2 80..9F), not raw
single-byte codepoints or forbidden `\\u00xx` escapes. The source deliberately
contains actual characters followed by hexadecimal ASCII digits. Printing the
literal forces C string emission; the golden output compares its bytes, decoded
codepoints and character length. Embedded NUL is not covered by this regression.
