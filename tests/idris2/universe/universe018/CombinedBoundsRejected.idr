module CombinedBoundsRejected

missingFirst : (u, v, w : Level) -> (a : Type (lsuc u)) ->
               {0 second : LevelLTE v w} -> Type w
missingFirst u v w a {second} = a

missingSecond : (u, v, w : Level) -> (a : Type (lsuc u)) ->
                {0 first : LevelLTE (lsuc u) v} -> Type w
missingSecond u v w a {first} = a

reverseEdge : (u, v, w : Level) -> (a : Type (lsuc u)) ->
              {0 first : LevelLTE (lsuc u) v} ->
              {0 backwards : LevelLTE w v} -> Type w
reverseEdge u v w a {first} {backwards} = a

cycle : (u, v, w : Level) -> (a : Type (lsuc u)) ->
        {0 first : LevelLTE (lsuc u) v} ->
        {0 back : LevelLTE v (lsuc u)} -> Type w
cycle u v w a {first} {back} = a

equalLevels : (u, v, w : Level) ->
              {0 first : LevelLTE (lsuc u) v} ->
              {0 second : LevelLTE v w} -> Type (lsuc u) = Type w
equalLevels u v w {first} {second} = Refl

missingJoinEdge : (u, v, w : Level) -> (a : Type (lmax u v)) ->
                  {0 left : LevelLTE u w} -> Type w
missingJoinEdge u v w a {left} = a

oneSidedSuccessor : (u, v : Level) -> (a : Type (lsuc u)) ->
                    {0 bound : LevelLTE u v} -> Type v
oneSidedSuccessor u v a {bound} = a
