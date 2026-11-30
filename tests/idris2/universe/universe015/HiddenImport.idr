module HiddenImport

import Facade

good : Type 2
good = widen (Type 1)

bad : Type 1
bad = widen (Type 1)
