(** * Head comparison (Section 3.4) *)

From Stdlib Require Import Utf8 List Arith Lia Relation_Definitions Relation_Operators
  Operators_Properties RelationClasses.
From DTT Require Import core unscoped Util RAsimpl Levels UnitTypes.
From DTT Require Erasure.

Module Make (Import L : Levels) (Import U : UnitTypes).

Module Export ErasureL := Erasure.Make L U.


Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

(** ** Whne comparison and head comparison (Definition 3.6)

  Whne comparison relates whnes: their principal arguments are compared by whne
  comparison, and their other immediate subterms by conversion, at the premises of the
  typing rule. Head comparison relates whnfs: whnes are compared by
  whne comparison, canonical types by componentwise conversion (Definition 2.8), and
  introductions by converting their immediate subterms, at the premises of the typing
  rule. *)

Inductive whne_cmp (Γ : ctx) : term → term → Prop :=

| sc_var x :
    whne_cmp Γ (var x) (var x)

| sc_app i j A B t u A' B' t' u' :
    Γ ⊢< lsucc i > A ≡ A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
    whne_cmp Γ t t' →
    Γ ⊢< i > u ≡ u' : A →
    whne_cmp Γ (app i j A B t u) (app i j A' B' t' u')

| sc_pi1 i j A B t A' B' t' :
    Γ ⊢< lsucc i > A ≡ A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
    whne_cmp Γ t t' →
    whne_cmp Γ (pi1 i j A B t) (pi1 i j A' B' t')

| sc_pi2 i j A B t A' B' t' :
    Γ ⊢< lsucc i > A ≡ A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
    whne_cmp Γ t t' →
    whne_cmp Γ (pi2 i j A B t) (pi2 i j A' B' t')

| sc_rec l P t a b P' t' a' b' :
    Γ ,, (lzero , Nat) ⊢< lsucc l > P ≡ P' : Sort l →
    whne_cmp Γ t t' →
    Γ ⊢< l > a ≡ a' : P <[ zero .. ] →
    Γ ,, (lzero , Nat) ,, (l , P) ⊢< l > b ≡ b' : P <[ psucc ] →
    whne_cmp Γ (rec l P t a b) (rec l P' t' a' b').

Notation "Γ ⊢ t ∼ne u" := (whne_cmp Γ t u) (at level 50, t, u at next level).

Lemma whne_cmp_whne_r Γ t u :
  Γ ⊢ t ∼ne u →
  whne u.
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
  - pose proof (whne_cmp_whne_r _ _ _ h) as hs. destruct hC. all: inversion hs.
Qed.

(** ** Basic properties (Lemma 3.7) *)

Lemma conv_zero_subst Γ l P P' :
  Γ ,, (lzero , Nat) ⊢< lsucc l > P ≡ P' : Sort l →
  Γ ⊢< lsucc l > P <[ zero .. ] ≡ P' <[ zero .. ] : Sort l.
Proof.
  intros h. eapply conv_subst1. 1: exact h.
  assert (hc : ⊢ Γ ,, (lzero , Nat)) by (eapply validity_conv_ctx ; eassumption).
  inversion hc. subst.
  apply conv_refl. constructor. assumption.
Qed.

Lemma whne_cmp_whne Γ t u :
  Γ ⊢ t ∼ne u →
  whne t ∧ whne u.
Proof.
  intros h. induction h. all: split. all: constructor. all: apply IHh.
Qed.

(** Lemma 3.7(2), for whne comparison: it is a partial equivalence relation, that is,
  symmetric and transitive. *)
#[export] Instance whne_cmp_per Γ : PER (whne_cmp Γ).
Proof.
  split.
  - intros t u h.
    induction h.
    + constructor.
    + constructor. 3: assumption.
      * apply conv_sym. assumption.
      * eapply conv_conv_ext. 2: eassumption. apply conv_sym. assumption.
      * eapply conv_conv. 2: eassumption. apply conv_sym. assumption.
    + constructor. 3: assumption.
      * apply conv_sym. assumption.
      * eapply conv_conv_ext. 2: eassumption. apply conv_sym. assumption.
    + constructor. 3: assumption.
      * apply conv_sym. assumption.
      * eapply conv_conv_ext. 2: eassumption. apply conv_sym. assumption.
    + constructor. 2: assumption.
      * apply conv_sym. assumption.
      * eapply conv_conv. 1: (apply conv_sym ; eassumption). apply conv_zero_subst. assumption.
      * eapply conv_in_ctx_conv. 1: (apply ctx_conv_rec ; eassumption).
        eapply conv_conv. 1: (apply conv_sym ; eassumption). apply conv_psucc. assumption.
  - intros t u v h.
    induction h in v |- *. all: intros h'. all: inversion h'. all: subst.
    + constructor.
    + constructor. 3: auto.
      * eapply conv_trans. all: eassumption.
      * eapply conv_trans. 1: eassumption.
        eapply conv_conv_ext. 1: eassumption. apply conv_sym. assumption.
      * eapply conv_trans. 1: eassumption.
        eapply conv_conv. 1: eassumption. apply conv_sym. assumption.
    + constructor. 3: auto.
      * eapply conv_trans. all: eassumption.
      * eapply conv_trans. 1: eassumption.
        eapply conv_conv_ext. 1: eassumption. apply conv_sym. assumption.
    + constructor. 3: auto.
      * eapply conv_trans. all: eassumption.
      * eapply conv_trans. 1: eassumption.
        eapply conv_conv_ext. 1: eassumption. apply conv_sym. assumption.
    + constructor. 2: auto.
      * eapply conv_trans. all: eassumption.
      * eapply conv_trans. 1: eassumption.
        eapply conv_conv. 1: eassumption. apply conv_zero_subst. apply conv_sym. assumption.
      * eapply conv_trans. 1: eassumption.
        eapply conv_in_ctx_conv. 1: (apply ctx_conv_rec ; apply conv_sym ; eassumption).
        eapply conv_conv. 1: eassumption. apply conv_psucc. apply conv_sym. assumption.
Qed.

Lemma whne_cmp_sound Γ l t u T :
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

(** Lemma 3.7(3), with Lemma 3.7(2): a whne compared to a well-typed whne has its types. *)
Lemma whne_cmp_typing Γ l t u T :
  Γ ⊢< l > u : T →
  Γ ⊢ t ∼ne u →
  Γ ⊢< l > t : T.
Proof.
  intros hu h. eapply validity_conv_right. eapply whne_cmp_sound. 1: exact hu. symmetry. exact h.
Qed.

(** Symmetry and transitivity of componentwise conversion, used for the canonical
  types in Lemma 3.7(2). *)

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

(** Lemma 3.7(1) *)

Lemma head_cmp_whne Γ t u :
  Γ ⊢ t ∼ u →
  whne t ↔ whne u.
Proof.
  intros h. destruct h as [ | | | | | C C' h | t u h].
  7: (pose proof (whne_cmp_whne _ _ _ h) ; intuition).
  6: destruct h.
  all: split. all: intros hs. all: inversion hs.
Qed.

Lemma head_cmp_whne_cmp Γ t u :
  whne t →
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
  7: (pose proof (whne_cmp_whne _ _ _ h) as [h1 h2] ; split ; apply whnf_ne ; assumption).
  6: (destruct h ; split ; apply whnf_can ; constructor).
  all: split. all: first [ apply whnf_lam | apply whnf_pair | apply whnf_star | apply whnf_zero | apply whnf_succ ].
Qed.

(** Lemma 3.7(2), for head comparison: it is a partial equivalence relation. *)
#[export] Instance head_cmp_per Γ : PER (head_cmp Γ).
Proof.
  split.
  - intros t u h.
    destruct h.
    all: try solve [ constructor ].
    all: try solve [ apply hc_ne ; symmetry ; assumption ].
    all: try (apply hc_can ; apply canonical_conv_sym ; assumption).
    + constructor.
      * apply conv_sym. assumption.
      * eapply conv_conv_ext. 2: eassumption. apply conv_sym. assumption.
      * eapply conv_conv_ext. 2: eassumption.
        eapply conv_conv. 2: eassumption. apply conv_sym. assumption.
    + constructor.
      * apply conv_sym. assumption.
      * eapply conv_conv_ext. 2: eassumption. apply conv_sym. assumption.
      * eapply conv_conv. 2: eassumption. apply conv_sym. assumption.
      * eapply conv_conv. 1: (apply conv_sym ; eassumption).
        eapply conv_subst1. all: eassumption.
    + constructor. apply conv_sym. assumption.
  - intros t u v h.
    intros h'. destruct h. all: inversion h'. all: subst.
    all: try solve [ constructor ].
    all: try solve [ match goal with h : _ ⊢ _ ∼ne _ |- _ => inversion h end ].
    all: try solve [ match goal with h : canonical_conv _ _ _ |- _ => inversion h end ].
    all: try solve [ apply hc_ne ; etransitivity ; eassumption ].
    all: try (apply hc_can ; eapply canonical_conv_trans ; eassumption).
    all: try solve [ match goal with h : canonical_conv _ _ _, h' : _ ⊢ _ ∼ne _ |- _ =>
      inversion h ; subst ; inversion h' end ].
    + constructor.
      * eapply conv_trans. all: eassumption.
      * eapply conv_trans. 1: eassumption.
        eapply conv_conv_ext. 1: eassumption. apply conv_sym. assumption.
      * eapply conv_trans. 1: eassumption.
        eapply conv_conv_ext. 2: (apply conv_sym ; eassumption).
        eapply conv_conv. 1: eassumption.
        eapply conv_conv_ext. 2: eassumption. apply conv_sym. assumption.
    + constructor.
      * eapply conv_trans. all: eassumption.
      * eapply conv_trans. 1: eassumption.
        eapply conv_conv_ext. 1: eassumption. apply conv_sym. assumption.
      * eapply conv_trans. 1: eassumption.
        eapply conv_conv. 1: eassumption. apply conv_sym. assumption.
      * eapply conv_trans. 1: eassumption.
        eapply conv_conv. 1: eassumption. apply conv_sym.
        eapply conv_subst1. all: eassumption.
    + constructor. eapply conv_trans. all: eassumption.
Qed.

(** Whne comparison and head comparison are reflexive on well-typed terms. *)
Lemma whne_cmp_refl Γ l t T :
  whne t →
  Γ ⊢< l > t : T →
  Γ ⊢ t ∼ne t.
Proof.
  intros hs. induction hs in l, T |- *. all: intros ht.
  all: apply type_inv in ht. all: inversion ht. all: subst.
  all: try solve [ match goal with h : whne _ |- _ => inversion h end ].
  all: constructor. all: eauto using conv_refl.
Qed.

Lemma head_cmp_refl Γ l t T :
  whnf t →
  Γ ⊢< l > t : T →
  Γ ⊢ t ∼ t.
Proof.
  intros hw. destruct hw as [C hC | | | | | | t hs].
  7:{ intros ht. apply hc_ne. eapply whne_cmp_refl. all: eassumption. }
  1: (destruct hC ; intros ht ; apply type_inv in ht ; inversion ht ; subst ; apply hc_can).
  all: try (intros ht ; apply type_inv in ht ; inversion ht ; subst).
  all: constructor. all: eauto using conv_refl.
Qed.


End Make.
