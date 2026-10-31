(** * Spine comparison (Section 3.4) *)

From Stdlib Require Import Utf8 List Arith Lia.
From DTT Require Import core unscoped Util RAsimpl Levels.
From DTT Require Erasure.

Module Make (Import L : Levels).

Include Erasure.Make L.


Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

(** ** Spine comparison (Definition 3.11)

  Two spines are compared by comparing their principal arguments, and by converting
  their other immediate subterms, at the types given by the annotations. *)

Inductive spine_cmp (Γ : ctx) : term → term → Prop :=

| sc_var x :
    spine_cmp Γ (var x) (var x)

| sc_app i j A B t u A' B' t' u' :
    Γ ⊢< lsucc i > A ≡ A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
    spine_cmp Γ t t' →
    Γ ⊢< i > u ≡ u' : A →
    spine_cmp Γ (app i j A B t u) (app i j A' B' t' u')

| sc_pi1 i j A B t A' B' t' :
    Γ ⊢< lsucc i > A ≡ A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
    spine_cmp Γ t t' →
    spine_cmp Γ (pi1 i j A B t) (pi1 i j A' B' t')

| sc_pi2 i j A B t A' B' t' :
    Γ ⊢< lsucc i > A ≡ A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
    spine_cmp Γ t t' →
    spine_cmp Γ (pi2 i j A B t) (pi2 i j A' B' t')

| sc_rec l P t a b P' t' a' b' :
    Γ ,, (lzero , Nat) ⊢< lsucc l > P ≡ P' : Sort l →
    spine_cmp Γ t t' →
    Γ ⊢< l > a ≡ a' : P <[ zero .. ] →
    Γ ,, (lzero , Nat) ,, (l , P) ⊢< l > b ≡ b' : P <[ psucc ] →
    spine_cmp Γ (rec l P t a b) (rec l P' t' a' b').

Notation "Γ ⊢ t ∼ u" := (spine_cmp Γ t u) (at level 50, t, u at next level).

(** ** Basic properties (Lemma 3.12) *)

(** Lemma 3.12(1) *)

Lemma conv_zero_subst Γ l P P' :
  Γ ,, (lzero , Nat) ⊢< lsucc l > P ≡ P' : Sort l →
  Γ ⊢< lsucc l > P <[ zero .. ] ≡ P' <[ zero .. ] : Sort l.
Proof.
  intros h. eapply conv_subst1. 1: exact h.
  assert (hc : ⊢ Γ ,, (lzero , Nat)) by (eapply validity_conv_ctx ; eassumption).
  inversion hc. subst.
  apply conv_refl. constructor. assumption.
Qed.

Lemma spine_cmp_spine Γ t u :
  Γ ⊢ t ∼ u →
  spine t ∧ spine u.
Proof.
  intros h. induction h. all: split. all: constructor. all: apply IHh.
Qed.

(** Lemma 3.12(2) *)
Lemma spine_cmp_sym Γ t u :
  Γ ⊢ t ∼ u →
  Γ ⊢ u ∼ t.
Proof.
  intros h. induction h.
  - constructor.
  - constructor. 3: assumption.
    + apply conv_sym. assumption.
    + eapply conv_conv_ext. 2: eassumption. apply conv_sym. assumption.
    + eapply conv_conv. 2: eassumption. apply conv_sym. assumption.
  - constructor. 3: assumption.
    + apply conv_sym. assumption.
    + eapply conv_conv_ext. 2: eassumption. apply conv_sym. assumption.
  - constructor. 3: assumption.
    + apply conv_sym. assumption.
    + eapply conv_conv_ext. 2: eassumption. apply conv_sym. assumption.
  - constructor. 2: assumption.
    + apply conv_sym. assumption.
    + eapply conv_conv. 1: (apply conv_sym ; eassumption). apply conv_zero_subst. assumption.
    + eapply conv_in_ctx_conv. 1: (apply ctx_conv_rec ; eassumption).
      eapply conv_conv. 1: (apply conv_sym ; eassumption). apply conv_psucc. assumption.
Qed.

Lemma spine_cmp_trans Γ t u v :
  Γ ⊢ t ∼ u →
  Γ ⊢ u ∼ v →
  Γ ⊢ t ∼ v.
Proof.
  intros h. induction h in v |- *. all: intros h'. all: inversion h'. all: subst.
  - constructor.
  - constructor. 3: auto.
    + eapply conv_trans. all: eassumption.
    + eapply conv_trans. 1: eassumption.
      eapply conv_conv_ext. 1: eassumption. apply conv_sym. assumption.
    + eapply conv_trans. 1: eassumption.
      eapply conv_conv. 1: eassumption. apply conv_sym. assumption.
  - constructor. 3: auto.
    + eapply conv_trans. all: eassumption.
    + eapply conv_trans. 1: eassumption.
      eapply conv_conv_ext. 1: eassumption. apply conv_sym. assumption.
  - constructor. 3: auto.
    + eapply conv_trans. all: eassumption.
    + eapply conv_trans. 1: eassumption.
      eapply conv_conv_ext. 1: eassumption. apply conv_sym. assumption.
  - constructor. 2: auto.
    + eapply conv_trans. all: eassumption.
    + eapply conv_trans. 1: eassumption.
      eapply conv_conv. 1: eassumption. apply conv_zero_subst. apply conv_sym. assumption.
    + eapply conv_trans. 1: eassumption.
      eapply conv_in_ctx_conv. 1: (apply ctx_conv_rec ; apply conv_sym ; eassumption).
      eapply conv_conv. 1: eassumption. apply conv_psucc. apply conv_sym. assumption.
Qed.

(** Lemma 3.12(3): spine comparison implies conversion. *)
Lemma spine_cmp_sound Γ l t u T :
  Γ ⊢< l > t : T →
  Γ ⊢ t ∼ u →
  Γ ⊢< l > t ≡ u : T.
Proof.
  intros ht h. induction h in l, T, ht |- *.
  1: (apply conv_refl ; assumption).
  all: apply type_inv in ht. all: inversion ht. all: subst.
  all: eapply conv_conv ; [ | apply conv_sym ; eassumption ].
  - econstructor. all: eauto.
  - econstructor. all: eauto.
  - econstructor. all: eauto.
  - econstructor. all: eauto.
Qed.

(** Lemma 3.12(4): annotation irrelevance implies spine comparison. *)
Lemma annirr_spine_cmp Γ l s s' T :
  spine s →
  Γ ⊢< l > s ≈ s' : T →
  Γ ⊢ s ∼ s'.
Proof.
  intros hs. induction hs in l, s', T |- *. all: intros h.
  - apply ai_var_inv in h. subst. constructor.
  - eapply ai_app_inv in h as (A' & B' & t' & u' & -> & hA & hB & ht & hu & _ & _).
    constructor. 1,2: assumption.
    + eauto.
    + apply annirr_conv. assumption.
  - eapply ai_pi1_inv in h as (A' & B' & t' & -> & hA & hB & ht & _ & _).
    constructor. 1,2: assumption. eauto.
  - eapply ai_pi2_inv in h as (A' & B' & t' & -> & hA & hB & ht & _ & _).
    constructor. 1,2: assumption. eauto.
  - eapply ai_rec_inv in h as (P' & t' & a' & b' & -> & hP & ht & ha & hb & _ & _).
    constructor. 2: eauto.
    all: apply annirr_conv. all: assumption.
Qed.

End Make.
