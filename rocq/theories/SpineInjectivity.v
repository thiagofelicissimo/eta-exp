(** * Injectivity of spines at non-negative types (Section 8.1) *)

From Stdlib Require Import Utf8 List Arith Lia Relation_Definitions Relation_Operators
  Operators_Properties.
From DTT Require Import core unscoped Util RAsimpl Levels.
From DTT Require Algorithm.

Module Make (Import L : Levels).

Include Algorithm.Make L.


Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

Section SpineInjectivity.

Context `{HI : Injectivity}.

(** ** Injectivity of spines at non-negative types (Proposition 8.1)

  A type is non-negative when it has no negative canonical form. *)

(** Proposition 8.1 *)
Theorem spine_injectivity Γ l T S S' :
  (∀ h, ¬ neg Γ T h) →
  spine S →
  spine S' →
  Γ ⊢< l > S ≡ S' : T →
  Γ ⊢ S ∼ne S'.
Proof.
  intros hT hS hS' h.
  apply head_cmp_spine_cmp. 1: exact hS.
  destruct (known_head_whnf _ _ _ _ _ hT (whnf_ne _ hS') h) as (V & [hSV _] & hVS').
  pose proof (whnf_refl _ _ (wnf_spine _ hS) hSV). subst.
  exact hVS'.
Qed.

End SpineInjectivity.

End Make.
