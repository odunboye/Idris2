module Language.JSON.String.Parser

import Language.JSON.String.Tokens
import Text.Lexer
import Text.Parser

%default total

private
decodeLow : Int -> Int -> Grammar state JSONStringToken False Char
decodeLow high low =
  if low < 0xdc00 || low > 0xdfff then fail "Expected a low Unicode surrogate"
    else pure (chr (0x10000 + (high - 0xd800) * 0x400 + low - 0xdc00))

private
surrogateTail : Int -> Grammar state JSONStringToken True Char
surrogateTail high =
  if high < 0xd800 || high > 0xdbff then fail "Expected a high Unicode surrogate"
    else seq (match JSTUnicodeEscape) (decodeLow high)

private
unicodePair : Grammar state JSONStringToken True Char
unicodePair = seq (match JSTUnicodeEscape) surrogateTail

private
decodeScalar : Int -> Grammar state JSONStringToken False Char
decodeScalar value =
  if value >= 0xd800 && value <= 0xdfff then fail "Unpaired Unicode surrogate"
    else pure (chr value)

private
unicodeScalar : Grammar state JSONStringToken True Char
unicodeScalar = seq (match JSTUnicodeEscape) decodeScalar

private
stringChar : Grammar state JSONStringToken True Char
stringChar = match JSTChar
         <|> match JSTSimpleEscape
         <|> unicodePair
         <|> unicodeScalar

private
quotedString : Grammar state JSONStringToken True String
quotedString = let q = match JSTQuote in
                   do chars <- between q q (many stringChar)
                      eof
                      pure $ pack chars

export
parseString : List (WithBounds JSONStringToken) -> Maybe String
parseString toks = case parse quotedString toks of
                        Right (str, []) => Just str
                        _ => Nothing
