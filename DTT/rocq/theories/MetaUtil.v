(** * Consequences of the basic metatheory used throughout the development

  Conversions between the types of the premises of the typing rules, and context
  conversions for the premises under binders. *)

From Stdlib Require Import Utf8 List Arith Lia.
From DTT Require Import core unscoped Util RAsimpl Levels.
From DTT Require BasicMetaTheory.

Module Make (Import L : Levels).

Include BasicMetaTheory.Make L.


Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

Lemma subst_ty_sort Γ Δ σ i A :
  ⊢ Δ →
  Δ ⊢s σ : Γ →
  Γ ⊢< lsucc i > A : Sort i →
  Δ ⊢< lsucc i > A <[ σ ] : Sort i.
Proof.
  intros. eapply subst_ty. all: eauto.
Qed.

Lemma subst_conv_sort Γ Δ σ i A B :
  ⊢ Δ →
  Δ ⊢s σ : Γ →
  Γ ⊢< lsucc i > A ≡ B : Sort i →
  Δ ⊢< lsucc i > A <[ σ ] ≡ B <[ σ ] : Sort i.
Proof.
  intros hΔ hσ h. exact (proj2 typing_conversion_subst _ _ _ _ _ h _ _ hΔ hσ).
Qed.

Lemma ty_subst1 Γ i j A B u :
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  Γ ⊢< i > u : A →
  Γ ⊢< lsucc j > B <[ u .. ] : Sort j.
Proof.
  intros hB hu. eapply subst_ty_sort. 3: eassumption.
  - eauto using validity_ty_ctx.
  - apply subst_one. assumption.
Qed.

Lemma tm_subst1 Γ i j A B t u :
  Γ ,, (i , A) ⊢< j > t : B →
  Γ ⊢< i > u : A →
  Γ ⊢< j > t <[ u .. ] : B <[ u .. ].
Proof.
  intros ht hu. eapply subst_ty. 4: reflexivity. 3: eassumption.
  - eauto using validity_ty_ctx.
  - apply subst_one. assumption.
Qed.

(** [B[u/x]] and [B'[u'/x]] are convertible when [B] and [B'] are, and [u] and [u']
  are. *)
Lemma conv_subst1 Γ i j A B B' u u' :
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
  Γ ⊢< i > u ≡ u' : A →
  Γ ⊢< lsucc j > B <[ u .. ] ≡ B' <[ u' .. ] : Sort j.
Proof.
  intros hB hu. eapply subst_conv. 3: eassumption. 3: reflexivity.
  - eauto using validity_conv_ctx.
  - apply substs_one. assumption.
Qed.

Lemma conv_tm_subst1 Γ i j A B t t' u u' :
  Γ ,, (i , A) ⊢< j > t ≡ t' : B →
  Γ ⊢< i > u ≡ u' : A →
  Γ ⊢< j > t <[ u .. ] ≡ t' <[ u' .. ] : B <[ u .. ].
Proof.
  intros ht hu. eapply subst_conv. 3: eassumption. 3: reflexivity.
  - eauto using validity_conv_ctx.
  - apply substs_one. assumption.
Qed.

Lemma conv_sort_refl_subst1 Γ i j A B u u' :
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  Γ ⊢< i > u ≡ u' : A →
  Γ ⊢< lsucc j > B <[ u .. ] ≡ B <[ u' .. ] : Sort j.
Proof.
  intros hB hu. eapply conv_subst1. 2: eassumption.
  apply conv_refl. assumption.
Qed.

(** The type of the step case of a recursor. *)
Lemma ty_psucc Γ l P :
  Γ ,, (lzero , Nat) ⊢< lsucc l > P : Sort l →
  Γ ,, (lzero , Nat) ,, (l, P) ⊢< lsucc l > P <[ psucc ] : Sort l.
Proof.
  intros h. eapply subst_ty_sort. 3: eassumption.
  - econstructor. all: eauto using validity_ty_ctx.
  - apply subst_psucc. assumption.
Qed.

Lemma conv_psucc Γ l P P' :
  Γ ,, (lzero , Nat) ⊢< lsucc l > P ≡ P' : Sort l →
  Γ ,, (lzero , Nat) ,, (l, P) ⊢< lsucc l > P <[ psucc ] ≡ P' <[ psucc ] : Sort l.
Proof.
  intros h. eapply subst_conv_sort. 3: eassumption.
  - econstructor. all: eauto using validity_conv_ctx, validity_conv_left.
  - apply subst_psucc. eauto using validity_conv_left.
Qed.

Lemma ty_zero_subst Γ l P :
  Γ ,, (lzero , Nat) ⊢< lsucc l > P : Sort l →
  Γ ⊢< lsucc l > P <[ zero .. ] : Sort l.
Proof.
  intros h. eapply ty_subst1. 1: eassumption.
  constructor. eapply validity_ty_ctx in h. inversion h. assumption.
Qed.

Lemma ctx_nat Γ :
  ⊢ Γ →
  ⊢ Γ ,, (lzero , Nat).
Proof.
  intros. econstructor. 1: assumption. constructor. assumption.
Qed.

Lemma ctx_nat_inv Γ :
  ⊢ Γ ,, (lzero , Nat) →
  ⊢ Γ.
Proof.
  intros h. inversion h. assumption.
Qed.

(** Context conversions for the premises under binders. *)

Lemma ctx_conv_cons Γ Δ l A :
  ⊢ Γ ≡ Δ →
  Γ ⊢< lsucc l > A : Sort l →
  ⊢ Γ ,, (l , A) ≡ Δ ,, (l , A).
Proof.
  intros. constructor. 1: assumption. apply conv_refl. assumption.
Qed.


Lemma ctx_conv_ext Γ i A A' :
  Γ ⊢< lsucc i > A ≡ A' : Sort i →
  ⊢ Γ ,, (i , A) ≡ Γ ,, (i , A').
Proof.
  intros h. constructor. 2: assumption.
  apply ctx_conv_refl. eauto using validity_conv_ctx.
Qed.

Lemma ctx_conv_rec Γ l P P' :
  Γ ,, (lzero , Nat) ⊢< lsucc l > P ≡ P' : Sort l →
  ⊢ Γ ,, (lzero , Nat) ,, (l, P) ≡ Γ ,, (lzero , Nat) ,, (l, P').
Proof.
  intros h. apply ctx_conv_ext. assumption.
Qed.

Lemma ty_conv_ext Γ i A A' j t T :
  Γ ,, (i , A) ⊢< j > t : T →
  Γ ⊢< lsucc i > A ≡ A' : Sort i →
  Γ ,, (i , A') ⊢< j > t : T.
Proof.
  intros. eapply conv_in_ctx_ty. 2: eassumption. apply ctx_conv_ext. assumption.
Qed.

Lemma conv_conv_ext Γ i A A' j t u T :
  Γ ,, (i , A) ⊢< j > t ≡ u : T →
  Γ ⊢< lsucc i > A ≡ A' : Sort i →
  Γ ,, (i , A') ⊢< j > t ≡ u : T.
Proof.
  intros. eapply conv_in_ctx_conv. 2: eassumption. apply ctx_conv_ext. assumption.
Qed.

(** Congruence of conversion for type formers, without typing premises. *)

Lemma conv_pi' Γ i j A B A' B' :
  Γ ⊢< lsucc i > A ≡ A' : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
  Γ ⊢< lsucc (lmax i j) > Pi i j A B ≡ Pi i j A' B' : Sort (lmax i j).
Proof.
  intros. econstructor. all: eauto using validity_conv_left.
Qed.

Lemma conv_sigma' Γ i j A B A' B' :
  Γ ⊢< lsucc i > A ≡ A' : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
  Γ ⊢< lsucc (lmax i j) > Sigma i j A B ≡ Sigma i j A' B' : Sort (lmax i j).
Proof.
  intros. econstructor. all: eauto using validity_conv_left.
Qed.

(** Weakening by one variable. *)

Lemma ty_weak Γ l t T i A :
  Γ ⊢< l > t : T →
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< l > S ⋅ t : S ⋅ T.
Proof.
  intros h hA. eapply type_ren. 1: eassumption.
  - econstructor. all: eauto using validity_ty_ctx.
  - apply WellRen_S.
  - reflexivity.
Qed.

Lemma conv_weak Γ l t u T i A :
  Γ ⊢< l > t ≡ u : T →
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< l > S ⋅ t ≡ S ⋅ u : S ⋅ T.
Proof.
  intros h hA. eapply conv_ren. 1: eassumption.
  - econstructor. all: eauto using validity_ty_ctx.
  - apply WellRen_S.
  - reflexivity.
Qed.

(** Inversion of the typing of type formers. *)

Lemma pi_ty_inv Γ l i j A B :
  Γ ⊢< lsucc l > Pi i j A B : Sort l →
  l = lmax i j ∧ Γ ⊢< lsucc i > A : Sort i ∧ Γ ,, (i , A) ⊢< lsucc j > B : Sort j.
Proof.
  intros h. eapply type_inv in h. inversion h. subst. split. 2: auto. lvl.
Qed.

Lemma sigma_ty_inv Γ l i j A B :
  Γ ⊢< lsucc l > Sigma i j A B : Sort l →
  l = lmax i j ∧ Γ ⊢< lsucc i > A : Sort i ∧ Γ ,, (i , A) ⊢< lsucc j > B : Sort j.
Proof.
  intros h. eapply type_inv in h. inversion h. subst. split. 2: auto. lvl.
Qed.

(** Hints for the side conditions of substitution lemmas under binders. *)
Create HintDb binders.
#[export] Hint Resolve ctx_cons subst_ty_sort conv_substs_up WellSubst_up
  conv_substs_up_nat WellSubst_up_nat : binders.
#[export] Hint Extern 10 (_ = _) => reflexivity : binders.

End Make.
