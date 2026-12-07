(** * Weak head reduction (Section 3.1) and head comparison (Section 4.1) *)

From Stdlib Require Import Utf8 List Arith Lia Relation_Definitions Relation_Operators
  Operators_Properties.
From DTT Require Import core unscoped Util RAsimpl Levels.
From DTT Require Erasure.

Module Make (Import L : Levels).

Module Export ErasureL := Erasure.Make L.


Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

(** ** Weak head normal forms

  Weak head normal forms, defined syntactically: canonical types, introductions and
  spines. They have no weak head reduction step ([wnf_whnf]). *)

Inductive whnf : term → Prop :=
| whnf_can C : canonical C → whnf C
| whnf_lam i j A B t : whnf (lam i j A B t)
| whnf_pair i j A B a b : whnf (pair i j A B a b)
| whnf_star l : whnf (star l)
| whnf_zero : whnf zero
| whnf_succ t : whnf (succ t)
| whnf_ne t : spine t → whnf t.

#[export] Hint Constructors whnf : core.

(** ** Weak head reduction (Definition 3.1) *)

Reserved Notation "t →w u" (at level 70).

Inductive red_w : term → term → Prop :=
| w_beta_app i j A B i' j' A' B' t u :
    app i j A B (lam i' j' A' B' t) u →w t <[ u .. ]
| w_beta_pi1 i j A B i' j' A' B' t1 t2 :
    pi1 i j A B (pair i' j' A' B' t1 t2) →w t1
| w_beta_pi2 i j A B i' j' A' B' t1 t2 :
    pi2 i j A B (pair i' j' A' B' t1 t2) →w t2
| w_beta_rec_zero l P a b :
    rec l P zero a b →w a
| w_beta_rec_succ l P t a b :
    rec l P (succ t) a b →w b <[ (rec l P t a b) .: t .. ]
| w_app i j A B t t' u :
    t →w t' →
    app i j A B t u →w app i j A B t' u
| w_pi1 i j A B t t' :
    t →w t' →
    pi1 i j A B t →w pi1 i j A B t'
| w_pi2 i j A B t t' :
    t →w t' →
    pi2 i j A B t →w pi2 i j A B t'
| w_rec l P t t' a b :
    t →w t' →
    rec l P t a b →w rec l P t' a b

where "t →w u" := (red_w t u).

Notation "t →w* u" := (clos_refl_trans term red_w t u) (at level 70).

Lemma red_w_star_ctx (f : term → term) t t' :
  (∀ t t', t →w t' → f t →w f t') →
  t →w* t' →
  f t →w* f t'.
Proof.
  intros hf h. induction h.
  - apply rt_step. auto.
  - apply rt_refl.
  - eapply rt_trans. all: eassumption.
Qed.

(** ** Weak head normalisation (Section 3.1)

  Weak head normal forms have no [→w]-step, and weak head reduction is deterministic.
  Weak head normalisation [t ↘w u] is [t →w* u] where [u] is a weak head normal form, so
  the weak head normal form of a term is unique. *)
Definition wnf (t : term) : Prop :=
  ∀ c, ¬ t →w c.

Definition red_w_nf (t u : term) : Prop :=
  t →w* u ∧ whnf u.

Notation "t ↘w u" := (red_w_nf t u) (at level 70).

Lemma red_w_det t a b :
  t →w a →
  t →w b →
  a = b.
Proof.
  intros h1. induction h1 in b |- *. all: intros h2. all: inversion h2. all: subst.
  all: try reflexivity.
  all: try solve [ match goal with h : _ →w _ |- _ => solve [ inversion h ] end ].
  all: f_equal. all: auto.
Qed.

Lemma whnf_refl C C' :
  (∀ C'', ¬ C →w C'') →
  C →w* C' →
  C' = C.
Proof.
  intros hC h. apply clos_rt_rt1n_iff in h. destruct h as [| y z h1 _].
  - reflexivity.
  - exfalso. eapply hC. eassumption.
Qed.

Lemma whnf_unique t a b :
  t →w* a →
  t →w* b →
  (∀ c, ¬ a →w c) →
  (∀ c, ¬ b →w c) →
  a = b.
Proof.
  intros ha. apply clos_rt_rt1n_iff in ha.
  induction ha as [t | t t1 a h1 h ih] in b |- *. all: intros hb na nb.
  - symmetry. eapply whnf_refl. all: eassumption.
  - apply clos_rt_rt1n_iff in hb. destruct hb as [| t2 b h2 hb].
    + exfalso. eapply nb. eassumption.
    + pose proof (red_w_det _ _ _ h1 h2). subst.
      apply ih. 2,3: assumption. apply clos_rt_rt1n_iff. assumption.
Qed.

Lemma spine_red_w C C' :
  spine C →
  ¬ C →w C'.
Proof.
  intros h. induction h in C' |- *. all: intros hw. all: inversion hw. all: subst.
  all: try solve [ inversion h ].
  all: eapply IHh ; eassumption.
Qed.

Lemma wnf_spine t :
  spine t →
  wnf t.
Proof.
  intros h c. apply spine_red_w. assumption.
Qed.

Lemma wnf_whnf t :
  whnf t →
  wnf t.
Proof.
  intros h. destruct h as [C hC | | | | | | t hs].
  - intros c hc. destruct hC. all: inversion hc.
  - intros c hc. inversion hc.
  - intros c hc. inversion hc.
  - intros c hc. inversion hc.
  - intros c hc. inversion hc.
  - intros c hc. inversion hc.
  - apply wnf_spine. assumption.
Qed.

Lemma red_w_nf_det t a b :
  t ↘w a →
  t ↘w b →
  a = b.
Proof.
  intros [ha na] [hb nb]. eapply whnf_unique. 1,2: eassumption.
  all: apply wnf_whnf. all: assumption.
Qed.


(** ** Spine comparison and head comparison (Definition 4.1)

  Spine comparison relates spines: their principal arguments are compared by spine
  comparison, and their other immediate subterms by conversion, at the premises of the
  typing rule. Head comparison relates weak head normal forms: spines are compared by
  spine comparison, canonical types by componentwise conversion (Definition 2.8), and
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

(** ** Basic properties (Lemma 4.2) *)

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

(** Symmetry and transitivity of componentwise conversion, used for the canonical
  types in Lemma 4.2(2). *)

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

(** Lemma 4.2(1) *)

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

(** Lemma 4.2(2) *)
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

(** Spine comparison and head comparison are reflexive on well-typed terms. *)
Lemma spine_cmp_refl Γ l t T :
  spine t →
  Γ ⊢< l > t : T →
  Γ ⊢ t ∼ne t.
Proof.
  intros hs. induction hs in l, T |- *. all: intros ht.
  all: apply type_inv in ht. all: inversion ht. all: subst.
  all: try solve [ match goal with h : spine _ |- _ => inversion h end ].
  all: constructor. all: eauto using conv_refl.
Qed.

Lemma head_cmp_refl Γ l t T :
  whnf t →
  Γ ⊢< l > t : T →
  Γ ⊢ t ∼ t.
Proof.
  intros hw. destruct hw as [C hC | | | | | | t hs].
  7:{ intros ht. apply hc_ne. eapply spine_cmp_refl. all: eassumption. }
  1: (destruct hC ; intros ht ; apply type_inv in ht ; inversion ht ; subst ; apply hc_can).
  all: try (intros ht ; apply type_inv in ht ; inversion ht ; subst).
  all: constructor. all: eauto using conv_refl.
Qed.


End Make.
