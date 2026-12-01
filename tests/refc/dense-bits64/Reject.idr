module Reject

import Data.Buffer.DenseBits64 as Dense
import Data.Fin

mixed : DenseBits64 1 -> DenseBits64 2 -> IO Bits64
mixed one two = Dense.read one (Dense.index two FZ)
