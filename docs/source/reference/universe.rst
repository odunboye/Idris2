.. _universe-levels:

Universe levels
===============

A type in ``Type u`` can be used where ``Type v`` is expected when
``u <= v``. The universe ``Type u`` itself inhabits ``Type (lsuc u)``.
A literal level such as ``0`` is part of the ``Type 0`` syntax. A
variable in that position must have type ``Level``.

Explicit bounds
---------------

An erased ``LevelLTE`` argument gives a definition evidence about the
levels in its signature. For example, this function can return its input
at level ``v`` when ``v`` is at least the successor of ``u``.

.. code-block:: idris

   widen : (u, v : Level) -> (a : Type (lsuc u)) ->
           {auto 0 bound : LevelLTE (lsuc u) v} -> Type v
   widen u v a = a

   example : Type 1
   example = widen lzero (lsuc lzero) (Type 0)

Automatic proof search can discharge the bound at a concrete call site.
The argument is part of the function type, including through an import,
partial application, or higher-order call. The bound applies to directed
cumulativity checks. Definitional equality uses the ordinary equality
rules for universes.

The elaborator can compose explicit bounds, lift an inequality through
``lsuc``, and reason about the operands of ``lmax``. These rules apply to
the finite set of subexpressions in the goal and the available
evidence. For example, ``u <= v`` and ``lsuc v <= w`` give
``lsuc u <= w`` by lifting the first inequality and then composing it
with the second.

Inferred bounds
---------------

In supported nonrecursive definitions, the compiler can add an erased
automatic argument and report the inferred signature. This includes simple
projections, applications, simple ``let`` bindings, and Boolean
``case`` or ``if`` expressions. A signature with named explicit parameters must
immediately precede its equations. The compiler can discover several bounds across those
equations, express them using the signature's level parameters, and
publish the augmented type after all equations check. Use an explicit
bound in declarations that use other elaboration forms, such as
``with`` rules or local declarations.

Write explicit bounds for recursive definitions and mutual blocks.
Each call must satisfy the callee's stated bounds, including calls which
change a universe argument between steps.
