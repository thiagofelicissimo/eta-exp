(** * Head comparison (Section 3.4) *)

From Stdlib Require Import Utf8 List Arith Lia.
From DTT Require Import core unscoped Util RAsimpl Levels.
From DTT Require Erasure.

Module Make (Import L : Levels).

Include Erasure.Make L.


Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

(** ** Weak head normal forms

  Weak head normal forms, defined syntactically: canonical types, introductions and
  spines. In Section 11, the well-typed terms without weak head reduction step are shown
  to be exactly these. *)

Inductive whnf : term → Prop :=
| whnf_can C : canonical C → whnf C
| whnf_lam i j A B t : whnf (lam i j A B t)
| whnf_pair i j A B a b : whnf (pair i j A B a b)
| whnf_star l : whnf (star l)
| whnf_zero : whnf zero
| whnf_succ t : whnf (succ t)
| whnf_ne t : spine t → whnf t.

#[export] Hint Constructors whnf : core.

(** ** Head comparison (Definition 3.10)

  There is one rule for each typing rule whose conclusion is a weak head normal form
  (for eliminations, whose principal argument is then a spine): the principal argument is
  compared by head comparison, and the other immediate subterms by conversion, at the
  premises of the typing rule. *)

Inductive head_cmp (Γ : ctx) : term → term → Prop :=

| hc_var x :
    head_cmp Γ (var x) (var x)

| hc_app i j A B t u A' B' t' u' :
    spine t →
    Γ ⊢< lsucc i > A ≡ A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
    head_cmp Γ t t' →
    Γ ⊢< i > u ≡ u' : A →
    head_cmp Γ (app i j A B t u) (app i j A' B' t' u')

| hc_pi1 i j A B t A' B' t' :
    spine t →
    Γ ⊢< lsucc i > A ≡ A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
    head_cmp Γ t t' →
    head_cmp Γ (pi1 i j A B t) (pi1 i j A' B' t')

| hc_pi2 i j A B t A' B' t' :
    spine t →
    Γ ⊢< lsucc i > A ≡ A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
    head_cmp Γ t t' →
    head_cmp Γ (pi2 i j A B t) (pi2 i j A' B' t')

| hc_rec l P t a b P' t' a' b' :
    spine t →
    Γ ,, (lzero , Nat) ⊢< lsucc l > P ≡ P' : Sort l →
    head_cmp Γ t t' →
    Γ ⊢< l > a ≡ a' : P <[ zero .. ] →
    Γ ,, (lzero , Nat) ,, (l , P) ⊢< l > b ≡ b' : P <[ psucc ] →
    head_cmp Γ (rec l P t a b) (rec l P' t' a' b')

| hc_sort l :
    head_cmp Γ (Sort l) (Sort l)

| hc_pi i j A B A' B' :
    Γ ⊢< lsucc i > A ≡ A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
    head_cmp Γ (Pi i j A B) (Pi i j A' B')

| hc_sigma i j A B A' B' :
    Γ ⊢< lsucc i > A ≡ A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
    head_cmp Γ (Sigma i j A B) (Sigma i j A' B')

| hc_unit l :
    head_cmp Γ (Unit l) (Unit l)

| hc_nat :
    head_cmp Γ Nat Nat

| hc_lam i j A B t A' B' t' :
    Γ ⊢< lsucc i > A ≡ A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
    Γ ,, (i , A) ⊢< j > t ≡ t' : B →
    head_cmp Γ (lam i j A B t) (lam i j A' B' t')

| hc_pair i j A B a b A' B' a' b' :
    Γ ⊢< lsucc i > A ≡ A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
    Γ ⊢< i > a ≡ a' : A →
    Γ ⊢< j > b ≡ b' : B <[ a .. ] →
    head_cmp Γ (pair i j A B a b) (pair i j A' B' a' b')

| hc_star l :
    head_cmp Γ (star l) (star l)

| hc_zero :
    head_cmp Γ zero zero

| hc_succ t t' :
    Γ ⊢< lzero > t ≡ t' : Nat →
    head_cmp Γ (succ t) (succ t').

Notation "Γ ⊢ t ∼ u" := (head_cmp Γ t u) (at level 50, t, u at next level).

(** On canonical types, head comparison is componentwise conversion. *)
Lemma head_cmp_canonical_conv Γ C C' :
  canonical C' →
  Γ ⊢ C ∼ C' →
  canonical C ∧ canonical_conv Γ C C'.
Proof.
  intros hC h. destruct hC. all: inversion h. all: subst. all: split. all: constructor. all: assumption.
Qed.

Lemma canonical_conv_head_cmp Γ C C' :
  canonical_conv Γ C C' →
  Γ ⊢ C ∼ C'.
Proof.
  intros h. destruct h. all: constructor. all: assumption.
Qed.

(** ** Basic properties (Lemma 3.11) *)

Lemma conv_zero_subst Γ l P P' :
  Γ ,, (lzero , Nat) ⊢< lsucc l > P ≡ P' : Sort l →
  Γ ⊢< lsucc l > P <[ zero .. ] ≡ P' <[ zero .. ] : Sort l.
Proof.
  intros h. eapply conv_subst1. 1: exact h.
  assert (hc : ⊢ Γ ,, (lzero , Nat)) by (eapply validity_conv_ctx ; eassumption).
  inversion hc. subst.
  apply conv_refl. constructor. assumption.
Qed.

(** Lemma 3.11(1) *)

Lemma head_cmp_spine Γ t u :
  Γ ⊢ t ∼ u →
  spine t ↔ spine u.
Proof.
  intros h. induction h.
  all: split. all: intros hs. all: inversion hs. all: subst. all: constructor.
  all: apply IHh. all: assumption.
Qed.

Lemma head_cmp_whnf Γ t u :
  Γ ⊢ t ∼ u →
  whnf t ∧ whnf u.
Proof.
  intros h. destruct h.
  all: try solve [ split ; apply whnf_can ; constructor ].
  all: try solve [ split ; constructor ].
  all: try solve [ split ; apply whnf_ne ; constructor ].
  all: match goal with hs : spine ?a, hc : _ ⊢ ?a ∼ ?b |- _ =>
    pose proof (proj1 (head_cmp_spine _ _ _ hc) hs) end.
  all: split. all: apply whnf_ne. all: constructor. all: assumption.
Qed.

(** Lemma 3.11(2) *)
Lemma head_cmp_sym Γ t u :
  Γ ⊢ t ∼ u →
  Γ ⊢ u ∼ t.
Proof.
  intros h. induction h.
  all: try solve [ constructor ].
  - constructor. 4: assumption.
    + eapply head_cmp_spine. all: eassumption.
    + apply conv_sym. assumption.
    + eapply conv_conv_ext. 2: eassumption. apply conv_sym. assumption.
    + eapply conv_conv. 2: eassumption. apply conv_sym. assumption.
  - constructor. 4: assumption.
    + eapply head_cmp_spine. all: eassumption.
    + apply conv_sym. assumption.
    + eapply conv_conv_ext. 2: eassumption. apply conv_sym. assumption.
  - constructor. 4: assumption.
    + eapply head_cmp_spine. all: eassumption.
    + apply conv_sym. assumption.
    + eapply conv_conv_ext. 2: eassumption. apply conv_sym. assumption.
  - constructor. 3: assumption.
    + eapply head_cmp_spine. all: eassumption.
    + apply conv_sym. assumption.
    + eapply conv_conv. 1: (apply conv_sym ; eassumption). apply conv_zero_subst. assumption.
    + eapply conv_in_ctx_conv. 1: (apply ctx_conv_rec ; eassumption).
      eapply conv_conv. 1: (apply conv_sym ; eassumption). apply conv_psucc. assumption.
  - constructor.
    + apply conv_sym. assumption.
    + eapply conv_conv_ext. 2: eassumption. apply conv_sym. assumption.
  - constructor.
    + apply conv_sym. assumption.
    + eapply conv_conv_ext. 2: eassumption. apply conv_sym. assumption.
  - constructor.
    + apply conv_sym. assumption.
    + eapply conv_conv_ext. 2: eassumption. apply conv_sym. assumption.
    + eapply conv_conv_ext. 2: eassumption.
      eapply conv_conv. 2: eassumption. apply conv_sym. assumption.
  - constructor.
    + apply conv_sym. assumption.
    + eapply conv_conv_ext. 2: eassumption. apply conv_sym. assumption.
    + eapply conv_conv. 2: eassumption. apply conv_sym. assumption.
    + eapply conv_conv. 1: (apply conv_sym ; eassumption).
      eapply conv_subst1. all: eassumption.
  - constructor. apply conv_sym. assumption.
Qed.

Lemma head_cmp_trans Γ t u v :
  Γ ⊢ t ∼ u →
  Γ ⊢ u ∼ v →
  Γ ⊢ t ∼ v.
Proof.
  intros h. induction h in v |- *. all: intros h'. all: inversion h'. all: subst.
  all: try solve [ constructor ].
  - constructor. 1,4: auto.
    + eapply conv_trans. all: eassumption.
    + eapply conv_trans. 1: eassumption.
      eapply conv_conv_ext. 1: eassumption. apply conv_sym. assumption.
    + eapply conv_trans. 1: eassumption.
      eapply conv_conv. 1: eassumption. apply conv_sym. assumption.
  - constructor. 1,4: auto.
    + eapply conv_trans. all: eassumption.
    + eapply conv_trans. 1: eassumption.
      eapply conv_conv_ext. 1: eassumption. apply conv_sym. assumption.
  - constructor. 1,4: auto.
    + eapply conv_trans. all: eassumption.
    + eapply conv_trans. 1: eassumption.
      eapply conv_conv_ext. 1: eassumption. apply conv_sym. assumption.
  - constructor. 1,3: auto.
    + eapply conv_trans. all: eassumption.
    + eapply conv_trans. 1: eassumption.
      eapply conv_conv. 1: eassumption. apply conv_zero_subst. apply conv_sym. assumption.
    + eapply conv_trans. 1: eassumption.
      eapply conv_in_ctx_conv. 1: (apply ctx_conv_rec ; apply conv_sym ; eassumption).
      eapply conv_conv. 1: eassumption. apply conv_psucc. apply conv_sym. assumption.
  - constructor.
    + eapply conv_trans. all: eassumption.
    + eapply conv_trans. 1: eassumption.
      eapply conv_conv_ext. 1: eassumption. apply conv_sym. assumption.
  - constructor.
    + eapply conv_trans. all: eassumption.
    + eapply conv_trans. 1: eassumption.
      eapply conv_conv_ext. 1: eassumption. apply conv_sym. assumption.
  - constructor.
    + eapply conv_trans. all: eassumption.
    + eapply conv_trans. 1: eassumption.
      eapply conv_conv_ext. 1: eassumption. apply conv_sym. assumption.
    + eapply conv_trans. 1: eassumption.
      eapply conv_conv_ext. 2: (apply conv_sym ; eassumption).
      eapply conv_conv. 1: eassumption.
      eapply conv_conv_ext. 2: eassumption. apply conv_sym. assumption.
  - constructor.
    + eapply conv_trans. all: eassumption.
    + eapply conv_trans. 1: eassumption.
      eapply conv_conv_ext. 1: eassumption. apply conv_sym. assumption.
    + eapply conv_trans. 1: eassumption.
      eapply conv_conv. 1: eassumption. apply conv_sym. assumption.
    + eapply conv_trans. 1: eassumption.
      eapply conv_conv. 1: eassumption. apply conv_sym.
      eapply conv_subst1. all: eassumption.
  - constructor. eapply conv_trans. all: eassumption.
Qed.

(** Lemma 3.11(3): head comparison implies conversion. *)
Lemma head_cmp_sound Γ l t u T :
  Γ ⊢< l > t : T →
  Γ ⊢ t ∼ u →
  Γ ⊢< l > t ≡ u : T.
Proof.
  intros ht h. induction h in l, T, ht |- *.
  all: try solve [ apply conv_refl ; assumption ].
  all: apply type_inv in ht. all: inversion ht. all: subst.
  all: eapply conv_conv ; [ | apply conv_sym ; eassumption ].
  all: econstructor. all: eauto.
Qed.

(** Lemma 3.11(4): annotation irrelevance implies head comparison. *)
Lemma annirr_spine_head_cmp Γ l s s' T :
  spine s →
  Γ ⊢< l > s ≈ s' : T →
  Γ ⊢ s ∼ s'.
Proof.
  intros hs. induction hs in l, s', T |- *. all: intros h.
  - apply ai_var_inv in h. subst. constructor.
  - eapply ai_app_inv in h as (A' & B' & t' & u' & -> & hA & hB & ht & hu & _ & _).
    constructor. 1-3: assumption.
    + eauto.
    + apply annirr_conv. assumption.
  - eapply ai_pi1_inv in h as (A' & B' & t' & -> & hA & hB & ht & _ & _).
    constructor. 1-3: assumption. eauto.
  - eapply ai_pi2_inv in h as (A' & B' & t' & -> & hA & hB & ht & _ & _).
    constructor. 1-3: assumption. eauto.
  - eapply ai_rec_inv in h as (P' & t' & a' & b' & -> & hP & ht & ha & hb & _ & _).
    constructor. 1,3: eauto.
    all: apply annirr_conv. all: assumption.
Qed.

Lemma annirr_head_cmp Γ l s s' T :
  whnf s →
  Γ ⊢< l > s ≈ s' : T →
  Γ ⊢ s ∼ s'.
Proof.
  intros hs h. destruct hs as [C hC | | | | | | ].
  - destruct hC.
    + pose proof (ai_atom_inv _ _ _ _ _ h) as e. cbn in e. subst. constructor.
    + eapply ai_pi_inv in h as (A' & B' & -> & hA & hB & _ & _).
      constructor. all: apply annirr_conv. all: assumption.
    + eapply ai_sigma_inv in h as (A' & B' & -> & hA & hB & _ & _).
      constructor. all: apply annirr_conv. all: assumption.
    + pose proof (ai_atom_inv _ _ _ _ _ h) as e. cbn in e. subst. constructor.
    + pose proof (ai_atom_inv _ _ _ _ _ h) as e. cbn in e. subst. constructor.
  - eapply ai_lam_inv in h as (A' & B' & t' & -> & hA & hB & ht & _ & _).
    constructor. 1,2: assumption. apply annirr_conv. assumption.
  - eapply ai_pair_inv in h as (A' & B' & a' & b' & -> & hA & hB & ha & hb & _ & _).
    constructor. 1,2: assumption. all: apply annirr_conv. all: assumption.
  - pose proof (ai_atom_inv _ _ _ _ _ h) as e. cbn in e. subst. constructor.
  - pose proof (ai_atom_inv _ _ _ _ _ h) as e. cbn in e. subst. constructor.
  - eapply ai_succ_inv in h as (t' & -> & ht & _ & _).
    constructor. apply annirr_conv. assumption.
  - eapply annirr_spine_head_cmp. all: eassumption.
Qed.

End Make.
