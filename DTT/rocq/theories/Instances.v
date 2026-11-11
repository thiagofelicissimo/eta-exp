(** * Instances of the levels (Remark 2.2)

  The development is a functor over the universe levels (Levels.v). We instantiate it
  with the hierarchy of the report, where levels are natural numbers, and with a single
  universe containing itself (type-in-type). *)

From Stdlib Require Import Utf8 Arith.
From DTT Require Import Levels.
From DTT Require SpineInjectivity.

(** ** The hierarchy of the report *)

Module NatLevels <: Levels.
  Definition level := nat.
  Definition lzero : level := 0.
  Definition lsucc : level → level := S.
  Definition lmax : level → level → level := max.
  Lemma lsucc_inj l l' : lsucc l = lsucc l' → l = l'.
  Proof. intros h. injection h. auto. Qed.
End NatLevels.

Module DTTNat := SpineInjectivity.Make NatLevels.

(** ** Type-in-type *)

Module TypeInType <: Levels.
  Definition level := unit.
  Definition lzero : level := tt.
  Definition lsucc (l : level) : level := tt.
  Definition lmax (i j : level) : level := tt.
  Lemma lsucc_inj l l' : lsucc l = lsucc l' → l = l'.
  Proof. destruct l, l'. reflexivity. Qed.
End TypeInType.

Module DTTTypeInType := SpineInjectivity.Make TypeInType.

(** In the second instance, the universe has itself as type. Theorem 12.3 for this
  instance is the result of Remark 12.4. *)
Module TypeInTypeExample.
  Import DTTTypeInType.
  Example type_in_type : ∙ ⊢< tt > Sort tt : Sort tt.
  Proof. apply type_sort. constructor. Qed.
End TypeInTypeExample.

(** The main results are closed under the global context, in both instances:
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
