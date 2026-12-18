module RewriteBudget

import Core.Context
import Core.Core
import Core.Env
import Core.Normalise.Convert
import Core.TT
import Core.TTC
import Data.String
import System

f, g, other : Name
f = UN (Basic "f")
g = UN (Basic "g")
other = UN (Basic "other")

applyHead : Name -> Term [] -> Term []
applyHead name = App EmptyFC (Ref EmptyFC Func name)

start : Name -> Term []
start name = applyHead name (PrimVal EmptyFC (I 0))

probe : TransformKind -> Bool -> Core Bool
probe kind grows = do
  c <- newRef Ctxt !initDefs
  if grows
    then addTransform EmptyFC
           (MkTransform kind f [] (start f) (applyHead f (start f)))
    else do addTransform EmptyFC (MkTransform kind f [] (start f) (start g))
            addTransform EmptyFC (MkTransform kind g [] (start g) (start f))
  convert !(get Ctxt) [] (start f) (start other)

check : String -> Bool -> IO ()
check label grows =
  coreRun (probe DefinitionalRewrite grows)
    (\err => case err of
       GenericMsg _ msg =>
         if "Definitional rewrite budget exhausted" `isPrefixOf` msg
            then putStrLn (label ++ " exhausted the conversion budget")
            else do putStrLn msg
                    exitFailure
       _ => do printLn err
               exitFailure)
    (\result => do printLn result
                   exitFailure)

main : IO ()
main = do
  check "Cycle" False
  check "Growth" True
  coreRun (probe CodegenTransform False)
    (\err => do printLn err
                exitFailure)
    (\result => if result
                   then exitFailure
                   else putStrLn "Codegen transforms did not affect conversion")
