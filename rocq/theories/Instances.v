(** * Instances of the levels (Remark 2.2)

  The development is a functor over the universe levels (Levels.v) and the presence of
  unit types (UnitTypes.v). We instantiate it with the hierarchy of the report, where
  levels are natural numbers, with the same hierarchy without unit types (the variant of
  Section 8), and with a single universe containing itself (type-in-type). *)

From Stdlib Require Import Utf8 Arith.
From DTT Require Import Levels UnitTypes.
From DTT Require Untyped.

(** ** Levels *)

(** The hierarchy of the report *)
Module NatLevels <: Levels.
  Definition level := nat.
  Definition lzero : level := 0.
  Definition lsucc : level → level := S.
  Definition lmax : level → level → level := max.
  Lemma lsucc_inj l l' : lsucc l = lsucc l' → l = l'.
  Proof. intros h. injection h. auto. Qed.
End NatLevels.

(** Type-in-type *)
Module TypeInType <: Levels.
  Definition level := unit.
  Definition lzero : level := tt.
  Definition lsucc (l : level) : level := tt.
  Definition lmax (i j : level) : level := tt.
  Lemma lsucc_inj l l' : lsucc l = lsucc l' → l = l'.
  Proof. destruct l, l'. reflexivity. Qed.
End TypeInType.

(** ** With and without unit types *)

Module UnitsOn <: UnitTypes.
  Definition unit_on := true.
End UnitsOn.

Module UnitsOff <: UnitTypes.
  Definition unit_on := false.
End UnitsOff.

(** ** The instances *)

(** The hierarchy of the report *)
Module DTTNat := Untyped.Make NatLevels UnitsOn.

(** The hierarchy of the report, without unit types (Section 8) *)
Module DTTNatNoUnit := Untyped.Make NatLevels UnitsOff.

(** Type-in-type *)
Module DTTTypeInType := Untyped.Make TypeInType UnitsOn.

(** In the type-in-type instance, the universe has itself as type. Theorem 4.7 for this
  instance is the result of Remark 4.8. *)
Module TypeInTypeExample.
  Import DTTTypeInType.
  Example type_in_type : ∙ ⊢< tt > Sort tt : Sort tt.
  Proof. apply type_sort. constructor. Qed.
End TypeInTypeExample.

(** For natural numbers, the order of Remark 2.5 is the usual order. *)
Module NatLift.
  Import DTTNat.
  Lemma lle_nat i j : lle i j ↔ i ≤ j.
  Proof. apply Nat.max_l_iff. Qed.
End NatLift.

(** The main results are closed under the global context, in all instances:
  no axioms. Hypothesis 2.9 appears as the argument [HI]. Each instance is imported
  in a module of its own, since the results are declared in the submodules of the
  instance given by the files of the development. *)

Module NatAssumptions.
  Import DTTNat.
  Print Assumptions algo_complete.
  Print Assumptions algo_sound.
  Print Assumptions algo_total.
  Print Assumptions decide_conversion.
  Print Assumptions whnf_injectivity.
  Print Assumptions x_app_not_whne_cmp.
  Print Assumptions Lift_eta.
  Print Assumptions tf_sound.
  Print Assumptions tf_complete.
  Print Assumptions lz_sound.
  Print Assumptions lz_complete.
  Print Assumptions lz_of_tf.
  Print Assumptions ut_sound.
End NatAssumptions.

Module TypeInTypeAssumptions.
  Import DTTTypeInType.
  Print Assumptions algo_complete.
  Print Assumptions algo_sound.
  Print Assumptions algo_total.
  Print Assumptions decide_conversion.
  Print Assumptions whnf_injectivity.
End TypeInTypeAssumptions.

Module NatNoUnitAssumptions.
  Import DTTNatNoUnit.
  Print Assumptions whn_no_unit.
  Print Assumptions lz_complete_no_unit.
  Print Assumptions ut_of_lz.
  Print Assumptions ut_complete.
  Print Assumptions algo_ne_inj.
  Print Assumptions whne_injectivity_all.
End NatNoUnitAssumptions.
