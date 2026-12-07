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

(** In the second instance, the universe has itself as type. Theorem 4.8 for this
  instance is the result of Remark 4.9. *)
Module TypeInTypeExample.
  Import DTTTypeInType.
  Example type_in_type : ∙ ⊢< tt > Sort tt : Sort tt.
  Proof. apply type_sort. constructor. Qed.
End TypeInTypeExample.

(** The main results are closed under the global context, in all instances:
  no axioms. Hypothesis 2.9 appears as the argument [HI], and the results of Section 4
  take the key lemma (Lemma 4.3) as the argument [HK], an instance of the class
  [KeyLemma], which [key_lemma_holds] provides under Hypothesis 2.9. Each instance is imported
  in a module of its own, since the results are declared in the submodules of the
  instance given by the files of the development. *)

Module NatAssumptions.
  Import DTTNat.
  Print Assumptions algo_complete.
  Print Assumptions algo_sound.
  Print Assumptions algo_total.
  Print Assumptions decide_conversion.
  Print Assumptions key_lemma_holds.
  Print Assumptions whnf_injectivity.
  Print Assumptions x_app_not_spine_cmp.
End NatAssumptions.

Module TypeInTypeAssumptions.
  Import DTTTypeInType.
  Print Assumptions algo_complete.
  Print Assumptions algo_sound.
  Print Assumptions algo_total.
  Print Assumptions decide_conversion.
  Print Assumptions key_lemma_holds.
  Print Assumptions whnf_injectivity.
End TypeInTypeAssumptions.

Module NatNoUnitAssumptions.
  Import DTTNatNoUnit.
  Print Assumptions whn_no_unit.
  Print Assumptions algo_ne_inj.
  Print Assumptions spine_injectivity_all.
End NatNoUnitAssumptions.
