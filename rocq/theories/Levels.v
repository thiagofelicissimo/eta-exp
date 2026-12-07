(** * Universe levels (Definition 2.1)

  The formalisation is parametrised by the universe levels: a type of levels, the level
  [lzero] of the type of natural numbers, the successor [lsucc l] of a level (the level
  [l⁺] of the report), and the level [lmax i j] of a dependent function or pair type whose
  domain and codomain have levels [i] and [j]. The only property used is the
  injectivity of [lsucc]. Each file of the development is a functor over this interface
  (and, from Typing.v on, over UnitTypes.v), which includes the previous files;
  [Instances.v] instantiates the whole development. *)

From Stdlib Require Import Utf8.

Module Type Levels.
  Parameter level : Type.
  Parameter lzero : level.
  Parameter lsucc : level → level.
  Parameter lmax : level → level → level.
  Axiom lsucc_inj : ∀ l l', lsucc l = lsucc l' → l = l'.
End Levels.
