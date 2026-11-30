module Facade

import UniverseSource

export
widen : (a : Type) -> Type
widen a = late a
