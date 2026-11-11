(** * Injectivity of spines at non-negative types (Section 13.1) *)

From Stdlib Require Import Utf8 List Arith Lia Relation_Definitions Relation_Operators
  Operators_Properties.
From DTT Require Import core unscoped Util RAsimpl AbstractRewriting Levels.
From DTT Require Algorithm.

Module Make (Import L : Levels).

Include Algorithm.Make L.


Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

Section SpineInjectivity.

Context `{HI : Injectivity}.

(** ** Injectivity of spines at non-negative types (Theorem 13.1)

  A type is non-negative when it has no negative canonical form. *)

(** Theorem 13.1 *)
Theorem spine_injectivity Γ l T S S' :
  (∀ h, ¬ neg Γ T h) →
  spine S →
  spine S' →
  Γ ⊢< l > S ≡ S' : T →
  Γ ⊢ S ∼ S'.
Proof.
  intros hT hS hS' h.
  destruct (spine_pred_beta _ _ _ _ _ hT h hS') as (V & hSV & hVS').
  eapply spine_cmp_trans. 2: exact hVS'.
  eapply pbeta_star_spine_cmp. 1: exact hS. 2: exact hSV.
  eapply validity_conv_left. eassumption.
Qed.

End SpineInjectivity.

End Make.
