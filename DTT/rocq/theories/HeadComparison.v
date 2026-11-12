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
  spines. In Section 12, the well-typed terms without weak head reduction step are shown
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

(** ** Spine comparison and head comparison (Definition 3.10)

  Spine comparison relates spines: their principal arguments are compared by spine
  comparison, and their other immediate subterms by conversion, at the premises of the
  typing rule. Head comparison relates weak head normal forms: spines are compared by
  spine comparison, canonical types by componentwise conversion (Definition 2.7), and
  introductions by converting their immediate subterms, at the premises of the typing
  rule. *)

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

Notation "Γ ⊢ t ∼ne u" := (spine_cmp Γ t u) (at level 50, t, u at next level).

Lemma spine_cmp_spine_r Γ t u :
  Γ ⊢ t ∼ne u →
  spine u.
Proof.
  intros h. induction h. all: constructor. all: assumption.
Qed.

Inductive head_cmp (Γ : ctx) : term → term → Prop :=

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
    head_cmp Γ (succ t) (succ t')

| hc_can C C' :
    canonical_conv Γ C C' →
    head_cmp Γ C C'

| hc_ne t t' :
    Γ ⊢ t ∼ne t' →
    head_cmp Γ t t'.

Notation "Γ ⊢ t ∼ u" := (head_cmp Γ t u) (at level 50, t, u at next level).

(** On canonical types, head comparison is componentwise conversion. *)
Lemma head_cmp_canonical_conv Γ C C' :
  canonical C' →
  Γ ⊢ C ∼ C' →
  canonical C ∧ canonical_conv Γ C C'.
Proof.
  intros hC h. destruct h as [ | | | | | C C' h | t u h].
  all: try solve [ inversion hC ].
  - split. 2: assumption. destruct h. all: constructor.
  - pose proof (spine_cmp_spine_r _ _ _ h) as hs. destruct hC. all: inversion hs.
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

Lemma spine_cmp_spine Γ t u :
  Γ ⊢ t ∼ne u →
  spine t ∧ spine u.
Proof.
  intros h. induction h. all: split. all: constructor. all: apply IHh.
Qed.

Lemma spine_cmp_sym Γ t u :
  Γ ⊢ t ∼ne u →
  Γ ⊢ u ∼ne t.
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
  Γ ⊢ t ∼ne u →
  Γ ⊢ u ∼ne v →
  Γ ⊢ t ∼ne v.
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

Lemma spine_cmp_sound Γ l t u T :
  Γ ⊢< l > t : T →
  Γ ⊢ t ∼ne u →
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

Lemma annirr_spine_cmp Γ l s s' T :
  spine s →
  Γ ⊢< l > s ≈ s' : T →
  Γ ⊢ s ∼ne s'.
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

(** Symmetry, transitivity and soundness of componentwise conversion, used for the
  canonical types in Lemma 3.11(2) and (3). *)

Lemma canonical_conv_sym Γ C C' :
  canonical_conv Γ C C' →
  canonical_conv Γ C' C.
Proof.
  intros h. destruct h. all: constructor.
  all: try (apply conv_sym ; assumption).
  all: eapply conv_conv_ext ; [ | eassumption ] ; apply conv_sym ; assumption.
Qed.

Lemma canonical_conv_trans Γ C C' C'' :
  canonical_conv Γ C C' →
  canonical_conv Γ C' C'' →
  canonical_conv Γ C C''.
Proof.
  intros h h'. destruct h. all: inversion h'. all: subst. all: constructor.
  all: try (eapply conv_trans ; eassumption).
  all: eapply conv_trans ; [ eassumption | ].
  all: eapply conv_conv_ext ; [ eassumption | apply conv_sym ; assumption ].
Qed.

Lemma canonical_conv_sound Γ l C C' T :
  Γ ⊢< l > C : T →
  canonical_conv Γ C C' →
  Γ ⊢< l > C ≡ C' : T.
Proof.
  intros ht h. destruct h.
  all: try solve [ apply conv_refl ; assumption ].
  all: apply type_inv in ht. all: inversion ht. all: subst.
  all: eapply conv_conv ; [ | apply conv_sym ; eassumption ].
  all: econstructor. all: eauto.
Qed.

(** Lemma 3.11(1) *)

Lemma head_cmp_spine Γ t u :
  Γ ⊢ t ∼ u →
  spine t ↔ spine u.
Proof.
  intros h. destruct h as [ | | | | | C C' h | t u h].
  7: (pose proof (spine_cmp_spine _ _ _ h) ; intuition).
  6: destruct h.
  all: split. all: intros hs. all: inversion hs.
Qed.

Lemma head_cmp_spine_cmp Γ t u :
  spine t →
  Γ ⊢ t ∼ u →
  Γ ⊢ t ∼ne u.
Proof.
  intros hs h. destruct h as [ | | | | | C C' h | ]. 7: assumption.
  6: destruct h. all: inversion hs.
Qed.

Lemma head_cmp_whnf Γ t u :
  Γ ⊢ t ∼ u →
  whnf t ∧ whnf u.
Proof.
  intros h. destruct h as [ | | | | | C C' h | t u h].
  7: (pose proof (spine_cmp_spine _ _ _ h) as [h1 h2] ; split ; apply whnf_ne ; assumption).
  6: (destruct h ; split ; apply whnf_can ; constructor).
  all: split. all: first [ apply whnf_lam | apply whnf_pair | apply whnf_star | apply whnf_zero | apply whnf_succ ].
Qed.

(** Lemma 3.11(2) *)
Lemma head_cmp_sym Γ t u :
  Γ ⊢ t ∼ u →
  Γ ⊢ u ∼ t.
Proof.
  intros h. destruct h.
  all: try solve [ constructor ].
  all: try solve [ apply hc_ne ; apply spine_cmp_sym ; assumption ].
  all: try (apply hc_can ; apply canonical_conv_sym ; assumption).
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
  intros h h'. destruct h. all: inversion h'. all: subst.
  all: try solve [ constructor ].
  all: try solve [ match goal with h : _ ⊢ _ ∼ne _ |- _ => inversion h end ].
  all: try solve [ match goal with h : canonical_conv _ _ _ |- _ => inversion h end ].
  all: try solve [ apply hc_ne ; eapply spine_cmp_trans ; eassumption ].
  all: try (apply hc_can ; eapply canonical_conv_trans ; eassumption).
  all: try solve [ match goal with h : canonical_conv _ _ _, h' : _ ⊢ _ ∼ne _ |- _ =>
    inversion h ; subst ; inversion h' end ].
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
  intros ht h. destruct h.
  7: (eapply spine_cmp_sound ; eassumption).
  6: (eapply canonical_conv_sound ; eassumption).
  all: try solve [ apply conv_refl ; assumption ].
  all: apply type_inv in ht. all: inversion ht. all: subst.
  all: eapply conv_conv ; [ | apply conv_sym ; eassumption ].
  all: econstructor. all: eauto.
Qed.

(** Lemma 3.11(4): annotation irrelevance implies head comparison. *)
Lemma annirr_head_cmp Γ l s s' T :
  whnf s →
  Γ ⊢< l > s ≈ s' : T →
  Γ ⊢ s ∼ s'.
Proof.
  intros hs h. destruct hs as [C hC | | | | | | ].
  - apply hc_can. destruct hC.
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
  - apply hc_ne. eapply annirr_spine_cmp. all: eassumption.
Qed.

End Make.
