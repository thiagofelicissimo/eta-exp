(** * Instances of the levels (Remark 2.2)

  The development is a functor over the universe levels (Levels.v). We instantiate it
  with the hierarchy of the report, where levels are natural numbers, with the same
  hierarchy without unit types (the variant of Section 8), and with a single universe
  containing itself (type-in-type). *)

From Stdlib Require Import Utf8 Arith.
From DTT Require Import Levels.
From DTT Require LazyChecking.

(** ** The hierarchy of the report *)

Module NatLevels <: Levels.
  Definition level := nat.
  Definition lzero : level := 0.
  Definition lsucc : level → level := S.
  Definition lmax : level → level → level := max.
  Lemma lsucc_inj l l' : lsucc l = lsucc l' → l = l'.
  Proof. intros h. injection h. auto. Qed.
  Definition unit_on := true.
End NatLevels.

Module DTTNat := LazyChecking.Make NatLevels.

(** ** The hierarchy of the report, without unit types (Section 8) *)

Module NatLevelsNoUnit <: Levels.
  Definition level := nat.
  Definition lzero : level := 0.
  Definition lsucc : level → level := S.
  Definition lmax : level → level → level := max.
  Lemma lsucc_inj l l' : lsucc l = lsucc l' → l = l'.
  Proof. intros h. injection h. auto. Qed.
  Definition unit_on := false.
End NatLevelsNoUnit.

Module DTTNatNoUnit := LazyChecking.Make NatLevelsNoUnit.

(** ** Type-in-type *)

Module TypeInType <: Levels.
  Definition level := unit.
  Definition lzero : level := tt.
  Definition lsucc (l : level) : level := tt.
  Definition lmax (i j : level) : level := tt.
  Lemma lsucc_inj l l' : lsucc l = lsucc l' → l = l'.
  Proof. destruct l, l'. reflexivity. Qed.
  Definition unit_on := true.
End TypeInType.

Module DTTTypeInType := LazyChecking.Make TypeInType.

(** In the second instance, the universe has itself as type. Theorem 4.9 for this
  instance is the result of Remark 4.10. *)
Module TypeInTypeExample.
  Import DTTTypeInType.
  Example type_in_type : ∙ ⊢< tt > Sort tt : Sort tt.
  Proof. apply type_sort. constructor. Qed.
End TypeInTypeExample.

(** The main results are closed under the global context, in all instances:
  no axioms. Hypothesis 2.8 appears as the argument [HI]. *)

Print Assumptions DTTNat.algo_complete.
Print Assumptions DTTNat.algo_sound.
Print Assumptions DTTNat.algo_total.
Print Assumptions DTTNat.decide_conversion.
Print Assumptions DTTNat.spine_injectivity.

Print Assumptions DTTTypeInType.algo_complete.
Print Assumptions DTTTypeInType.algo_sound.
Print Assumptions DTTTypeInType.algo_total.
Print Assumptions DTTTypeInType.decide_conversion.
Print Assumptions DTTTypeInType.spine_injectivity.

Print Assumptions DTTNat.x_app_not_spine_cmp.

Print Assumptions DTTNatNoUnit.whn_no_unit.
Print Assumptions DTTNatNoUnit.strengthening_norm.
Print Assumptions DTTNatNoUnit.strengthening_conv.
Print Assumptions DTTNatNoUnit.spine_injectivity_all.
