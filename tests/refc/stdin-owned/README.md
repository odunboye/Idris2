# Prelude getLine owns the native buffer

idris2_getStr returns the malloc-compatible buffer from idris2_readLine/getline.
The RefC binding must opt into owned-string so the generated wrapper copies and
then frees it. Empty lines and EOF can still return allocated buffers.

This regression reads CRLF, an empty line, Unicode and EOF. The prior borrowed
binding leaked a native getline buffer per call (including a 120-byte empty-line
buffer in the Linux streaming-snapshot test). Run with validate.py's address
mode and instrumented dependencies; Linux forces LeakSanitizer on.

The C fallback binding is unchanged for other backends.
