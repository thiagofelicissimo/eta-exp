From Stdlib Require Import Utf8 List.
From EtaExp Require Import
  core unscoped Types Ast SubstNotations RAsimpl Ast_rasimpl.

Import ListNotations.

Set Default Goal Selector "!".

Open Scope subst_scope.

(** * Typing

  Typing is extrinsic: raw terms are given by the autosubst signature in
  [Ast.sig] and the judgement [Γ ⊢ t : A] is defined separately.
  Variables are de Bruijn indices, so contexts are lists of types, the
  head of the list being the type of [var 0]. *)

Definition ctx := list ty.

Notation "Γ ,, A" := (@cons ty A Γ) (at level 20, A at next level).

(** Judgements live at level 70 so that they can appear under [∧], with
    their arguments at level 60 so that [A ⇒ B] needs no parentheses. *)

Reserved Notation "Γ ∋ x : A" (at level 70, x at level 60, A at level 60).
Reserved Notation "Γ ⊢ t : A" (at level 70, t at level 60, A at level 60).

Definition varty (Γ : ctx) (x : nat) (A : ty) : Prop :=
  nth_error Γ x = Some A.

Notation "Γ ∋ x : A" := (varty Γ x A).

Inductive typing : ctx → term → ty → Prop :=

| type_var Γ x A :
    Γ ∋ x : A →
    Γ ⊢ var x : A

| type_lam Γ A B t :
    Γ ,, A ⊢ t : B →
    Γ ⊢ lam A t : A ⇒ B

| type_app Γ A B t u :
    Γ ⊢ t : A ⇒ B →
    Γ ⊢ u : A →
    Γ ⊢ app t u : B

| type_pair Γ A B t u :
    Γ ⊢ t : A →
    Γ ⊢ u : B →
    Γ ⊢ pair t u : A ⊗ B

| type_pi1 Γ A B t :
    Γ ⊢ t : A ⊗ B →
    Γ ⊢ pi1 t : A

| type_pi2 Γ A B t :
    Γ ⊢ t : A ⊗ B →
    Γ ⊢ pi2 t : B

| type_star Γ :
    Γ ⊢ star : tUnit

| type_zero Γ :
    Γ ⊢ zero : tNat

| type_succ Γ t :
    Γ ⊢ t : tNat →
    Γ ⊢ succ t : tNat

| type_rec Γ A n a b :
    Γ ⊢ n : tNat →
    Γ ⊢ a : A →
    Γ ,, tNat ,, A ⊢ b : A →
    Γ ⊢ rec A n a b : A

where "Γ ⊢ t : A" := (typing Γ t A).

(** ** Uniqueness of types *)

Theorem typing_unique Γ t A B :
  Γ ⊢ t : A →
  Γ ⊢ t : B →
  A = B.
Proof.
  intros h. induction h in B |- *.
  all: intros h'; inversion h'; subst.
  all: try reflexivity.
  - unfold varty in *. congruence.
  - f_equal. eauto.
  - match goal with h : _ ⊢ t : _ |- _ => apply IHh1 in h end.
    congruence.
  - f_equal. all: eauto.
  - match goal with h : _ ⊢ t : _ |- _ => apply IHh in h end.
    congruence.
  - match goal with h : _ ⊢ t : _ |- _ => apply IHh in h end.
    congruence.
Qed.

(** ** Renaming and substitution *)

Definition ren_typing (Δ : ctx) (ρ : nat → nat) (Γ : ctx) :=
  ∀ x A, Γ ∋ x : A → Δ ∋ ρ x : A.

Definition subst_typing (Δ : ctx) (σ : nat → term) (Γ : ctx) :=
  ∀ x A, Γ ∋ x : A → Δ ⊢ σ x : A.

Lemma ren_typing_up Δ ρ Γ A :
  ren_typing Δ ρ Γ →
  ren_typing (Δ ,, A) (upRen_term_term ρ) (Γ ,, A).
Proof.
  intros hρ [| x] B hx.
  - exact hx.
  - cbn. apply hρ. exact hx.
Qed.

Lemma ren_typing_shift Γ A :
  ren_typing (Γ ,, A) S Γ.
Proof.
  intros x B hx. exact hx.
Qed.

Theorem typing_ren Γ Δ ρ t A :
  Γ ⊢ t : A →
  ren_typing Δ ρ Γ →
  Δ ⊢ ρ ⋅ t : A.
Proof.
  intros h. induction h in Δ, ρ |- *.
  all: intros hρ; cbn.
  all: econstructor. all: eauto using ren_typing_up.
Qed.

Corollary typing_shift Γ t A B :
  Γ ⊢ t : A →
  Γ ,, B ⊢ S ⋅ t : A.
Proof.
  intros h. eapply typing_ren. 1: eassumption.
  apply ren_typing_shift.
Qed.

Lemma subst_typing_up Δ σ Γ A :
  subst_typing Δ σ Γ →
  subst_typing (Δ ,, A) (up_term_term σ) (Γ ,, A).
Proof.
  intros hσ [| x] B hx.
  - constructor. exact hx.
  - cbn. unfold funcomp. apply typing_shift. apply hσ. exact hx.
Qed.

Lemma subst_typing_one Γ u A :
  Γ ⊢ u : A →
  subst_typing Γ (u ..) (Γ ,, A).
Proof.
  intros hu [| x] B hx.
  - cbn in hx. inversion hx. subst. assumption.
  - constructor. exact hx.
Qed.

Theorem typing_subst Γ Δ σ t A :
  Γ ⊢ t : A →
  subst_typing Δ σ Γ →
  Δ ⊢ t <[ σ ] : A.
Proof.
  intros h. induction h in Δ, σ |- *.
  all: intros hσ; cbn.
  1: apply hσ ; assumption.
  all: econstructor. all: eauto using subst_typing_up.
Qed.

Corollary typing_subst_one Γ t u A B :
  Γ ,, A ⊢ t : B →
  Γ ⊢ u : A →
  Γ ⊢ t <[ u .. ] : B.
Proof.
  intros ht hu. eapply typing_subst. 1: eassumption.
  apply subst_typing_one. assumption.
Qed.

Lemma subst_typing_two Γ u v A B :
  Γ ⊢ u : B →
  Γ ⊢ v : A →
  subst_typing Γ (scons v (u ..)) (Γ ,, B ,, A).
Proof.
  intros hu hv [| [| x]] C hx.
  - cbn in hx. inversion hx. subst. assumption.
  - cbn in hx. inversion hx. subst. assumption.
  - constructor. exact hx.
Qed.

Corollary typing_subst_two Γ t u v A B C :
  Γ ,, B ,, A ⊢ t : C →
  Γ ⊢ u : B →
  Γ ⊢ v : A →
  Γ ⊢ t <[ scons v (u ..) ] : C.
Proof.
  intros ht hu hv. eapply typing_subst. 1: eassumption.
  apply subst_typing_two. all: assumption.
Qed.
