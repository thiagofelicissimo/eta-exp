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

(** * Conversion (Definition 2.3)

  βη-conversion [Γ ⊢ t ≡ u : A] is a typed equational theory, defined
  independently of any notion of reduction, as is usual for (dependent)
  type theories. It is related to reduction in [Conversion.v]. *)

Reserved Notation "Γ ⊢ t ≡ u : A"
  (at level 70, t at level 60, u at level 60, A at level 60).

Inductive conv : ctx → term → term → ty → Prop :=

(** Equivalence *)

| conv_refl Γ A t :
    Γ ⊢ t : A →
    Γ ⊢ t ≡ t : A

| conv_sym Γ A t u :
    Γ ⊢ t ≡ u : A →
    Γ ⊢ u ≡ t : A

| conv_trans Γ A t u v :
    Γ ⊢ t ≡ u : A →
    Γ ⊢ u ≡ v : A →
    Γ ⊢ t ≡ v : A

(** Congruence *)

| conv_lam Γ A B t t' :
    Γ ,, A ⊢ t ≡ t' : B →
    Γ ⊢ lam A t ≡ lam A t' : A ⇒ B

| conv_app Γ A B t t' u u' :
    Γ ⊢ t ≡ t' : A ⇒ B →
    Γ ⊢ u ≡ u' : A →
    Γ ⊢ app t u ≡ app t' u' : B

| conv_pair Γ A B t t' u u' :
    Γ ⊢ t ≡ t' : A →
    Γ ⊢ u ≡ u' : B →
    Γ ⊢ pair t u ≡ pair t' u' : A ⊗ B

| conv_pi1 Γ A B t t' :
    Γ ⊢ t ≡ t' : A ⊗ B →
    Γ ⊢ pi1 t ≡ pi1 t' : A

| conv_pi2 Γ A B t t' :
    Γ ⊢ t ≡ t' : A ⊗ B →
    Γ ⊢ pi2 t ≡ pi2 t' : B

| conv_succ Γ t t' :
    Γ ⊢ t ≡ t' : tNat →
    Γ ⊢ succ t ≡ succ t' : tNat

| conv_rec Γ A n n' a a' b b' :
    Γ ⊢ n ≡ n' : tNat →
    Γ ⊢ a ≡ a' : A →
    Γ ,, tNat ,, A ⊢ b ≡ b' : A →
    Γ ⊢ rec A n a b ≡ rec A n' a' b' : A

(** β-rules *)

| conv_beta_app Γ A B t u :
    Γ ,, A ⊢ t : B →
    Γ ⊢ u : A →
    Γ ⊢ app (lam A t) u ≡ t <[ u .. ] : B

| conv_beta_pi1 Γ A B t u :
    Γ ⊢ t : A →
    Γ ⊢ u : B →
    Γ ⊢ pi1 (pair t u) ≡ t : A

| conv_beta_pi2 Γ A B t u :
    Γ ⊢ t : A →
    Γ ⊢ u : B →
    Γ ⊢ pi2 (pair t u) ≡ u : B

| conv_beta_rec_zero Γ A a b :
    Γ ⊢ a : A →
    Γ ,, tNat ,, A ⊢ b : A →
    Γ ⊢ rec A zero a b ≡ a : A

| conv_beta_rec_succ Γ A n a b :
    Γ ⊢ n : tNat →
    Γ ⊢ a : A →
    Γ ,, tNat ,, A ⊢ b : A →
    Γ ⊢ rec A (succ n) a b ≡ b <[ scons (rec A n a b) (n ..) ] : A

(** η-rules *)

| conv_eta_arr Γ A B t :
    Γ ⊢ t : A ⇒ B →
    Γ ⊢ t ≡ lam A (app (S ⋅ t) (var 0)) : A ⇒ B

| conv_eta_prod Γ A B t :
    Γ ⊢ t : A ⊗ B →
    Γ ⊢ t ≡ pair (pi1 t) (pi2 t) : A ⊗ B

| conv_eta_unit Γ t :
    Γ ⊢ t : tUnit →
    Γ ⊢ t ≡ star : tUnit

where "Γ ⊢ t ≡ u : A" := (conv Γ t u A).

Lemma conv_typing Γ t u A :
  Γ ⊢ t ≡ u : A →
  Γ ⊢ t : A ∧ Γ ⊢ u : A.
Proof.
  intros h. induction h.
  all: try solve [ intuition (econstructor ; eauto) ].
  all: split.
  all: try assumption.
  all: try solve [ constructor ].
  all: try solve [ eapply typing_subst_one ; eassumption ].
  all: try solve [
    eapply typing_subst_two ; [ eassumption .. | constructor ; assumption ]
  ].
  all: try solve [ econstructor ; econstructor ; eassumption ].
  all: try solve [ constructor ; [ constructor | .. ] ; assumption ].
  all: try solve [ econstructor ; [ constructor ; eassumption | eassumption ] ].
  all: try solve [
    constructor ; econstructor ;
    [ apply typing_shift ; eassumption | constructor ; reflexivity ]
  ].
  all: econstructor. all: econstructor. all: eassumption.
Qed.

(** * η-long β-normal forms (Definition 2.4)

  Long normal forms [Γ ⊢nf v : A] and neutral forms [Γ ⊢ne n : A]. A
  neutral form is a long normal form only at a base type or at [tNat]. *)

Inductive negative : ty → Prop :=
| negative_arr A B : negative (A ⇒ B)
| negative_prod A B : negative (A ⊗ B)
| negative_unit : negative tUnit.

Reserved Notation "Γ ⊢nf t : A" (at level 70, t at level 60, A at level 60).
Reserved Notation "Γ ⊢ne t : A" (at level 70, t at level 60, A at level 60).

Inductive long_nf : ctx → term → ty → Prop :=

| nf_lam Γ A B v :
    Γ ,, A ⊢nf v : B →
    Γ ⊢nf lam A v : A ⇒ B

| nf_pair Γ A B v1 v2 :
    Γ ⊢nf v1 : A →
    Γ ⊢nf v2 : B →
    Γ ⊢nf pair v1 v2 : A ⊗ B

| nf_star Γ :
    Γ ⊢nf star : tUnit

| nf_zero Γ :
    Γ ⊢nf zero : tNat

| nf_succ Γ v :
    Γ ⊢nf v : tNat →
    Γ ⊢nf succ v : tNat

| nf_ne Γ A n :
    Γ ⊢ne n : A →
    ¬ negative A →
    Γ ⊢nf n : A

with neutral : ctx → term → ty → Prop :=

| ne_var Γ x A :
    Γ ∋ x : A →
    Γ ⊢ne var x : A

| ne_app Γ A B n v :
    Γ ⊢ne n : A ⇒ B →
    Γ ⊢nf v : A →
    Γ ⊢ne app n v : B

| ne_pi1 Γ A B n :
    Γ ⊢ne n : A ⊗ B →
    Γ ⊢ne pi1 n : A

| ne_pi2 Γ A B n :
    Γ ⊢ne n : A ⊗ B →
    Γ ⊢ne pi2 n : B

| ne_rec Γ A n v1 v2 :
    Γ ⊢ne n : tNat →
    Γ ⊢nf v1 : A →
    Γ ,, tNat ,, A ⊢nf v2 : A →
    Γ ⊢ne rec A n v1 v2 : A

where "Γ ⊢nf t : A" := (long_nf Γ t A)
and "Γ ⊢ne t : A" := (neutral Γ t A).

Scheme long_nf_mut := Induction for long_nf Sort Prop
with neutral_mut := Induction for neutral Sort Prop.

Combined Scheme long_nf_neutral_mut from long_nf_mut, neutral_mut.
