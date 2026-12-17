(** * Unit types

  Whether the type theory has unit types: without them, the typing rules for [Unit] and
  [star], the η-rule for the unit types, and the corresponding rules of the algorithm and
  of long normal forms are removed. Each file of the development from Typing.v on is a
  functor over this interface and the levels (Levels.v); the syntax does not depend on
  it. Every result holds for both values, with the same proofs, except the completeness
  of the term-first and untyped checkers, which assume that there are no unit types,
  and the lifts of Lift.v, which use them. *)

Module Type UnitTypes.
  Parameter unit_on : bool.
End UnitTypes.
