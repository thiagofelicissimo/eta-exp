(** * Universe levels (Definition 2.1)

  The formalisation is parametrised by the universe levels: a type of levels, the level
  [lzero] of the type of natural numbers, the successor [lsucc l] of a level (the level
  [l⁺] of the report), and the level [lmax i j] of a dependent function or pair type whose
  domain and codomain have levels [i] and [j]. The only property used is the
  injectivity of [lsucc]. Each file of the development is a functor over this interface,
  which includes the previous files; [Instances.v] instantiates the whole development. *)

From Stdlib Require Import Utf8.

Module Type Levels.
  Parameter level : Type.
  Parameter lzero : level.
  Parameter lsucc : level → level.
  Parameter lmax : level → level → level.
  Axiom lsucc_inj : ∀ l l', lsucc l = lsucc l' → l = l'.
  (** Whether the type theory has unit types (Remark 2.9): without them, the typing rules
    for [Unit] and [star], the η-rule for the unit types, and the corresponding rules of
    the algorithm and of long normal forms are removed. Every result holds for both
    values, with the same proofs. *)
  Parameter unit_on : bool.
End Levels.
