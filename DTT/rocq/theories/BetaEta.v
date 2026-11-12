(** * βη-reduction and conversion (Section 4.5: Definition 4.11 and Lemma 4.12) *)

From Stdlib Require Import Utf8 List Arith Lia Relation_Definitions Relation_Operators
  Operators_Properties.
From DTT Require Import core unscoped Util RAsimpl Levels.
From DTT Require Reduction.

Module Make (Import L : Levels).

Include Reduction.Make L.


Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

Definition trel := ctx → level → term → term → term → Prop.

(** The reflexive-transitive closure of a typed relation, at fixed context, level and
  type. *)
Definition rtc (R : trel) Γ l T : relation term :=
  clos_refl_trans term (λ t u, R Γ l t u T).

(** The reflexive-symmetric-transitive closure of a typed relation, at fixed context,
  level and type. *)
Definition rstc (R : trel) Γ l T : relation term :=
  clos_refl_sym_trans term (λ t u, R Γ l t u T).

(** ** βη-reduction (Definition 4.11)

  A β-step is a parallel β-reduction between convertible terms of type [T], and an
  η-step is a parallel η-expansion. *)

Definition tpbeta Γ l t u T : Prop :=
  Γ ⊢< l > t ≡ u : T ∧ t ⇛β u.

Notation "Γ ⊢< l > t ⇛β u : T" := (tpbeta Γ l t u T)
  (at level 50, l, t, u, T at next level).

Definition pred_be : trel :=
  λ Γ l t u T, Γ ⊢< l > t ⇛β u : T ∨ Γ ⊢< l > t ⇛η u : T.

Notation "Γ ⊢< l > t ⇛βη u : T" := (pred_be Γ l t u T)
  (at level 50, l, t, u, T at next level).

Notation "Γ ⊢< l > t ⇛βη* u : T" := (rtc pred_be Γ l T t u)
  (at level 50, l, t, u, T at next level).

(** The reflexive-symmetric-transitive closure, at fixed context, level and type. *)
Definition convr Γ l T : relation term := rstc pred_be Γ l T.

(** Basic properties of [⇛βη] *)

Lemma pred_be_sound Γ l t u T :
  Γ ⊢< l > t ⇛βη u : T →
  Γ ⊢< l > t ≡ u : T.
Proof.
  intros [[h _] | h].
  - assumption.
  - apply peta_conv_sound. assumption.
Qed.

Lemma pred_be_conv Γ l t u A B :
  Γ ⊢< l > t ⇛βη u : A →
  Γ ⊢< lsucc l > A ≡ B : Sort l →
  Γ ⊢< l > t ⇛βη u : B.
Proof.
  intros [[ht h] | h] hAB.
  - left. split. 2: assumption. eapply conv_conv. all: eassumption.
  - right. eapply peta_conv. all: eassumption.
Qed.

(** A step of [⇛βη] on one immediate subterm is a step on the whole term, by the
  congruence rules of the parallel reductions, with reflexivity for the other
  immediate subterms, whose typing premises are in the context. *)
Ltac pb_cong :=
  match goal with
  | h : pred_be _ _ _ _ _ |- pred_be _ _ _ _ _ =>
    destruct h as [[? ?] | ?] ; [
      left ; split ; [ econstructor ; eauto using conv_refl, validity_conv_left | constructor ; first [ assumption | apply pred_beta_refl ] ]
    | right ; econstructor ; first [ eassumption | apply peta_refl ; eassumption ] ]
  end.

Lemma rtc_be_sound Γ l T t u :
  Γ ⊢< l > t : T →
  Γ ⊢< l > t ⇛βη* u : T →
  Γ ⊢< l > t ≡ u : T.
Proof.
  intros ht h. apply clos_rt_rt1n_iff in h.
  induction h as [| t t1 u h1 h ih].
  - apply conv_refl. assumption.
  - eapply conv_trans. 1: (eapply pred_be_sound ; eassumption).
    apply ih. eapply validity_conv_right. eapply pred_be_sound. eassumption.
Qed.

(** ** Congruence of the equivalence closure of [⇛βη]

  The congruence rules reducing all the immediate subterms, by reducing them one
  after the other. *)

Lemma rstc_sound_gen Γ l T t0 t u :
  Γ ⊢< l > t0 ≡ t : T →
  rstc pred_be Γ l T t u →
  Γ ⊢< l > t0 ≡ u : T.
Proof.
  intros h0 h. apply clos_rst_rst1n_iff in h.
  induction h as [| t t1 u [h1 | h1] h ih] in h0 |- *.
  - assumption.
  - apply ih. eapply conv_trans. 1: eassumption. eapply pred_be_sound. eassumption.
  - apply ih. eapply conv_trans. 1: eassumption. apply conv_sym. eapply pred_be_sound. eassumption.
Qed.

Lemma rstc_sound Γ l T t u :
  Γ ⊢< l > t : T →
  rstc pred_be Γ l T t u →
  Γ ⊢< l > t ≡ u : T.
Proof.
  intros ht h. eapply rstc_sound_gen. 2: eassumption. apply conv_refl. assumption.
Qed.

Lemma rstc_typing Γ l T t u :
  Γ ⊢< l > t : T →
  rstc pred_be Γ l T t u →
  Γ ⊢< l > u : T.
Proof.
  intros. eapply validity_conv_right. eapply rstc_sound. all: eassumption.
Qed.

Lemma rstc_conv Γ l A B t u :
  rstc pred_be Γ l A t u →
  Γ ⊢< lsucc l > A ≡ B : Sort l →
  rstc pred_be Γ l B t u.
Proof.
  intros h hAB. induction h.
  - apply rst_step. eapply pred_be_conv. all: eassumption.
  - apply rst_refl.
  - apply rst_sym. assumption.
  - eapply rst_trans. all: eassumption.
Qed.

(** Lifting a sequence of steps of an immediate subterm: a backward step is lifted
  like a forward one, since its source is convertible to the original subterm. *)
Lemma rstc_lift (f : term → term) Γ' l' S Γ l T s0 s1 :
  Γ' ⊢< l' > s0 : S →
  (∀ s s', Γ' ⊢< l' > s0 ≡ s : S → pred_be Γ' l' s s' S → pred_be Γ l (f s) (f s') T) →
  rstc pred_be Γ' l' S s0 s1 →
  rstc pred_be Γ l T (f s0) (f s1).
Proof.
  intros hs0 hf h.
  enough (gen : ∀ s, clos_refl_sym_trans_1n term (λ t u, pred_be Γ' l' t u S) s s1 →
    Γ' ⊢< l' > s0 ≡ s : S → rstc pred_be Γ l T (f s) (f s1)).
  { apply gen. 2: (apply conv_refl ; assumption).
    apply clos_rst_rst1n_iff. assumption. }
  clear h. intros s hs. induction hs as [| s s1 s2 [h1 | h1] h ih]. all: intros h0.
  - apply rst_refl.
  - eapply rst_trans.
    + apply rst_step. apply hf. all: eassumption.
    + apply ih. eapply conv_trans. 1: eassumption. eapply pred_be_sound. eassumption.
  - assert (h0' : Γ' ⊢< l' > s0 ≡ s1 : S).
    { eapply conv_trans. 1: eassumption. apply conv_sym. eapply pred_be_sound. eassumption. }
    eapply rst_trans.
    + apply rst_sym. apply rst_step. apply hf. all: eassumption.
    + apply ih. assumption.
Qed.

Ltac lift f :=
  eapply rst_trans ; [ eapply (rstc_lift f) ; [ eassumption | intros ?s ?s' ?hs ?hss' | eassumption ] | ].

Lemma rstc_succ Γ t t' :
  rstc pred_be Γ lzero Nat t t' →
  rstc pred_be Γ lzero Nat (succ t) (succ t').
Proof.
  intros h. induction h.
  - apply rst_step. pb_cong.
  - apply rst_refl.
  - apply rst_sym. assumption.
  - eapply rst_trans. all: eassumption.
Qed.

Lemma rstc_Pi Γ i j A B A' B' :
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  rstc pred_be Γ (lsucc i) (Sort i) A A' →
  rstc pred_be (Γ ,, (i , A)) (lsucc j) (Sort j) B B' →
  rstc pred_be Γ (lsucc (lmax i j)) (Sort (lmax i j)) (Pi i j A B) (Pi i j A' B').
Proof.
  intros hA hB hAA hBB.
  assert (hB' : Γ ,, (i , A) ⊢< lsucc j > B' : Sort j) by eauto using rstc_typing.
  lift (λ x, Pi i j A x).
  { pb_cong. }
  eapply (rstc_lift (λ x, Pi i j x B')). 1,3: eassumption.
  intros s s' hs hss'.
  assert (Γ ,, (i , s) ⊢< lsucc j > B' : Sort j) by (eapply ty_conv_ext ; eassumption).
  pb_cong.
Qed.

Lemma rstc_Sigma Γ i j A B A' B' :
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  rstc pred_be Γ (lsucc i) (Sort i) A A' →
  rstc pred_be (Γ ,, (i , A)) (lsucc j) (Sort j) B B' →
  rstc pred_be Γ (lsucc (lmax i j)) (Sort (lmax i j)) (Sigma i j A B) (Sigma i j A' B').
Proof.
  intros hA hB hAA hBB.
  assert (hB' : Γ ,, (i , A) ⊢< lsucc j > B' : Sort j) by eauto using rstc_typing.
  lift (λ x, Sigma i j A x).
  { pb_cong. }
  eapply (rstc_lift (λ x, Sigma i j x B')). 1,3: eassumption.
  intros s s' hs hss'.
  assert (Γ ,, (i , s) ⊢< lsucc j > B' : Sort j) by (eapply ty_conv_ext ; eassumption).
  pb_cong.
Qed.

Lemma rstc_lam Γ i j A B t A' B' t' :
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  Γ ,, (i , A) ⊢< j > t : B →
  rstc pred_be Γ (lsucc i) (Sort i) A A' →
  rstc pred_be (Γ ,, (i , A)) (lsucc j) (Sort j) B B' →
  rstc pred_be (Γ ,, (i , A)) j B t t' →
  rstc pred_be Γ (lmax i j) (Pi i j A B) (lam i j A B t) (lam i j A' B' t').
Proof.
  intros hA hB ht hAA hBB htt.
  assert (hB' : Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j) by eauto using rstc_sound.
  assert (ht' : Γ ,, (i , A) ⊢< j > t' : B) by eauto using rstc_typing.
  lift (λ x, lam i j A B x).
  { pb_cong. }
  lift (λ x, lam i j A x t').
  { eapply pred_be_conv.
    - assert (Γ ,, (i , A) ⊢< j > t' : s).
      { eapply type_conv. 1: eassumption. eauto using conv_trans. }
      pb_cong.
    - apply conv_pi'. 1: apply conv_refl ; assumption.
      apply conv_sym. assumption. }
  eapply (rstc_lift (λ x, lam i j x B' t')). 1,3: eassumption.
  intros s s' hs hss'. eapply pred_be_conv.
  - assert (Γ ,, (i , s) ⊢< lsucc j > B' : Sort j).
    { eapply ty_conv_ext. 2: eassumption. eauto using validity_conv_right. }
    assert (Γ ,, (i , s) ⊢< j > t' : B').
    { eapply ty_conv_ext. 2: eassumption. eapply type_conv. all: eassumption. }
    pb_cong.
  - apply conv_sym. apply conv_pi'. all: assumption.
Qed.

Lemma rstc_app Γ i j A B t u A' B' t' u' :
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  Γ ⊢< lmax i j > t : Pi i j A B →
  Γ ⊢< i > u : A →
  rstc pred_be Γ (lsucc i) (Sort i) A A' →
  rstc pred_be (Γ ,, (i , A)) (lsucc j) (Sort j) B B' →
  rstc pred_be Γ (lmax i j) (Pi i j A B) t t' →
  rstc pred_be Γ i A u u' →
  rstc pred_be Γ j (B <[ u .. ]) (app i j A B t u) (app i j A' B' t' u').
Proof.
  intros hA hB ht hu hAA hBB htt huu.
  assert (hB' : Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j) by eauto using rstc_sound.
  assert (ht' : Γ ⊢< lmax i j > t' : Pi i j A B) by eauto using rstc_typing.
  assert (hu' : Γ ⊢< i > u ≡ u' : A) by eauto using rstc_sound.
  lift (λ x, app i j A B x u).
  { pb_cong. }
  lift (λ x, app i j A B t' x).
  { eapply pred_be_conv.
    - pb_cong.
    - eapply conv_sort_refl_subst1. 1: eassumption.
      apply conv_sym. assumption. }
  lift (λ x, app i j A x t' u').
  { eapply pred_be_conv.
    - assert (Γ ⊢< lmax i j > t' : Pi i j A s).
      { eapply type_conv. 1: eassumption. apply conv_pi'. 1: apply conv_refl ; assumption.
        assumption. }
      assert (Γ ⊢< i > u' : A) by (eapply validity_conv_right ; eassumption).
      pb_cong.
    - eapply conv_subst1. 1: (apply conv_sym ; eassumption).
      apply conv_sym. assumption. }
  eapply (rstc_lift (λ x, app i j x B' t' u')). 1,3: eassumption.
  intros s s' hs hss'.
  assert (hBB' : Γ ⊢< lsucc (lmax i j) > Pi i j A B ≡ Pi i j s B' : Sort (lmax i j)).
  { apply conv_pi'. all: assumption. }
  eapply pred_be_conv.
  - assert (Γ ,, (i , s) ⊢< lsucc j > B' : Sort j).
    { eapply ty_conv_ext. 2: eassumption. eauto using validity_conv_right. }
    assert (Γ ⊢< lmax i j > t' : Pi i j s B') by (eapply type_conv ; eassumption).
    assert (Γ ⊢< i > u' : s).
    { eapply type_conv. 1: eapply validity_conv_right ; eassumption. assumption. }
    pb_cong.
  - eapply conv_subst1. 1: (apply conv_sym ; eassumption).
    apply conv_sym. assumption.
Qed.

Lemma rstc_pair Γ i j A B a b A' B' a' b' :
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  Γ ⊢< i > a : A →
  Γ ⊢< j > b : B <[ a .. ] →
  rstc pred_be Γ (lsucc i) (Sort i) A A' →
  rstc pred_be (Γ ,, (i , A)) (lsucc j) (Sort j) B B' →
  rstc pred_be Γ i A a a' →
  rstc pred_be Γ j (B <[ a .. ]) b b' →
  rstc pred_be Γ (lmax i j) (Sigma i j A B) (pair i j A B a b) (pair i j A' B' a' b').
Proof.
  intros hA hB ha hb hAA hBB haa hbb.
  assert (hB' : Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j) by eauto using rstc_sound.
  assert (ha' : Γ ⊢< i > a ≡ a' : A) by eauto using rstc_sound.
  assert (hb' : Γ ⊢< j > b' : B <[ a .. ]) by eauto using rstc_typing.
  lift (λ x, pair i j A B a x).
  { pb_cong. }
  lift (λ x, pair i j A B x b').
  { assert (Γ ⊢< j > b' : B <[ s .. ]).
    { eapply type_conv. 1: eassumption.
      eapply conv_sort_refl_subst1. all: eassumption. }
    pb_cong. }
  lift (λ x, pair i j A x a' b').
  { eapply pred_be_conv.
    - assert (Γ ⊢< i > a' : A) by (eapply validity_conv_right ; eassumption).
      assert (Γ ⊢< j > b' : s <[ a' .. ]).
      { eapply type_conv. 1: eassumption.
        eapply conv_subst1. all: eassumption. }
      pb_cong.
    - apply conv_sigma'. 1: apply conv_refl ; assumption.
      apply conv_sym. assumption. }
  eapply (rstc_lift (λ x, pair i j x B' a' b')). 1,3: eassumption.
  intros s s' hs hss'.
  eapply pred_be_conv.
  - assert (Γ ,, (i , s) ⊢< lsucc j > B' : Sort j).
    { eapply ty_conv_ext. 2: eassumption. eauto using validity_conv_right. }
    assert (Γ ⊢< i > a' : s).
    { eapply type_conv. 1: eapply validity_conv_right ; eassumption. assumption. }
    assert (Γ ⊢< j > b' : B' <[ a' .. ]).
    { eapply type_conv. 1: eassumption.
      eapply conv_subst1. 2: eassumption. assumption. }
    pb_cong.
  - apply conv_sym. apply conv_sigma'. 1: assumption. assumption.
Qed.

Lemma rstc_pi1 Γ i j A B t A' B' t' :
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  Γ ⊢< lmax i j > t : Sigma i j A B →
  rstc pred_be Γ (lsucc i) (Sort i) A A' →
  rstc pred_be (Γ ,, (i , A)) (lsucc j) (Sort j) B B' →
  rstc pred_be Γ (lmax i j) (Sigma i j A B) t t' →
  rstc pred_be Γ i A (pi1 i j A B t) (pi1 i j A' B' t').
Proof.
  intros hA hB ht hAA hBB htt.
  assert (hB' : Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j) by eauto using rstc_sound.
  assert (ht' : Γ ⊢< lmax i j > t' : Sigma i j A B) by eauto using rstc_typing.
  lift (λ x, pi1 i j A B x).
  { pb_cong. }
  lift (λ x, pi1 i j A x t').
  { assert (Γ ⊢< lmax i j > t' : Sigma i j A s).
    { eapply type_conv. 1: eassumption. apply conv_sigma'. 1: apply conv_refl ; assumption.
      assumption. }
    pb_cong. }
  eapply (rstc_lift (λ x, pi1 i j x B' t')). 1,3: eassumption.
  intros s s' hs hss'.
  eapply pred_be_conv.
  - assert (Γ ,, (i , s) ⊢< lsucc j > B' : Sort j).
    { eapply ty_conv_ext. 2: eassumption. eauto using validity_conv_right. }
    assert (Γ ⊢< lmax i j > t' : Sigma i j s B').
    { eapply type_conv. 1: eassumption. apply conv_sigma'. all: assumption. }
    pb_cong.
  - apply conv_sym. assumption.
Qed.

Lemma rstc_pi2 Γ i j A B t A' B' t' :
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  Γ ⊢< lmax i j > t : Sigma i j A B →
  rstc pred_be Γ (lsucc i) (Sort i) A A' →
  rstc pred_be (Γ ,, (i , A)) (lsucc j) (Sort j) B B' →
  rstc pred_be Γ (lmax i j) (Sigma i j A B) t t' →
  rstc pred_be Γ j (B <[ (pi1 i j A B t) .. ]) (pi2 i j A B t) (pi2 i j A' B' t').
Proof.
  intros hA hB ht hAA hBB htt.
  assert (hB' : Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j) by eauto using rstc_sound.
  assert (ht' : Γ ⊢< lmax i j > t ≡ t' : Sigma i j A B) by eauto using rstc_sound.
  assert (hp : Γ ⊢< i > pi1 i j A B t ≡ pi1 i j A B t' : A).
  { econstructor. all: eauto using conv_refl. }
  lift (λ x, pi2 i j A B x).
  { eapply pred_be_conv.
    - pb_cong.
    - eapply conv_sort_refl_subst1. 1: eassumption.
      eapply conv_sym. econstructor. all: eauto using conv_refl. }
  lift (λ x, pi2 i j A x t').
  { eapply pred_be_conv.
    - assert (Γ ⊢< lmax i j > t' : Sigma i j A s).
      { eapply type_conv. 1: eapply validity_conv_right ; eassumption.
        apply conv_sigma'. 1: apply conv_refl ; assumption. assumption. }
      pb_cong.
    - assert (hp' : Γ ⊢< i > pi1 i j A s t' ≡ pi1 i j A B t : A).
      { eapply conv_sym. econstructor. 1: assumption. 1: apply conv_refl ; assumption.
        all: assumption. }
      eapply conv_subst1. 2: eassumption. apply conv_sym. assumption. }
  eapply (rstc_lift (λ x, pi2 i j x B' t')). 1,3: eassumption.
  intros s s' hs hss'.
  assert (hS : Γ ⊢< lsucc (lmax i j) > Sigma i j A B ≡ Sigma i j s B' : Sort (lmax i j)).
  { apply conv_sigma'. all: assumption. }
  eapply pred_be_conv.
  - assert (Γ ,, (i , s) ⊢< lsucc j > B' : Sort j).
    { eapply ty_conv_ext. 2: eassumption. eauto using validity_conv_right. }
    assert (Γ ⊢< lmax i j > t' : Sigma i j s B').
    { eapply type_conv. 2: eassumption. eapply validity_conv_right. eassumption. }
    pb_cong.
  - assert (hp' : Γ ⊢< i > pi1 i j s B' t' ≡ pi1 i j A B t : A).
    { eapply conv_sym. econstructor. all: assumption. }
    eapply conv_subst1. 2: exact hp'.
    apply conv_sym. assumption.
Qed.

Lemma rstc_rec Γ l P t a b P' t' a' b' :
  Γ ,, (lzero , Nat) ⊢< lsucc l > P : Sort l →
  Γ ⊢< lzero > t : Nat →
  Γ ⊢< l > a : P <[ zero .. ] →
  Γ ,, (lzero , Nat) ,, (l , P) ⊢< l > b : P <[ psucc ] →
  rstc pred_be (Γ ,, (lzero , Nat)) (lsucc l) (Sort l) P P' →
  rstc pred_be Γ lzero Nat t t' →
  rstc pred_be Γ l (P <[ zero .. ]) a a' →
  rstc pred_be (Γ ,, (lzero , Nat) ,, (l , P)) l (P <[ psucc ]) b b' →
  rstc pred_be Γ l (P <[ t .. ]) (rec l P t a b) (rec l P' t' a' b').
Proof.
  intros hP ht ha hb hPP htt haa hbb.
  assert (ht' : Γ ⊢< lzero > t ≡ t' : Nat) by eauto using rstc_sound.
  assert (ha' : Γ ⊢< l > a' : P <[ zero .. ]) by eauto using rstc_typing.
  assert (hb' : Γ ,, (lzero , Nat) ,, (l , P) ⊢< l > b' : P <[ psucc ]) by eauto using rstc_typing.
  lift (λ x, rec l P x a b).
  { eapply pred_be_conv.
    - pb_cong.
    - eapply conv_sort_refl_subst1. 1: eassumption. apply conv_sym. assumption. }
  lift (λ x, rec l P t' x b).
  { eapply pred_be_conv.
    - assert (Γ ⊢< lzero > t' : Nat) by (eapply validity_conv_right ; eassumption).
      pb_cong.
    - eapply conv_sort_refl_subst1. 1: eassumption. apply conv_sym. assumption. }
  lift (λ x, rec l P t' a' x).
  { eapply pred_be_conv.
    - assert (Γ ⊢< lzero > t' : Nat) by (eapply validity_conv_right ; eassumption).
      pb_cong.
    - eapply conv_sort_refl_subst1. 1: eassumption. apply conv_sym. assumption. }
  eapply (rstc_lift (λ x, rec l x t' a' b')). 1,3: eassumption.
  intros s s' hs hss'.
  eapply pred_be_conv.
  - assert (Γ ⊢< lzero > t' : Nat) by (eapply validity_conv_right ; eassumption).
    assert (Γ ⊢< l > a' : s <[ zero .. ]).
    { eapply type_conv. 1: eassumption.
      eapply conv_subst1. 1: eassumption.
      apply conv_refl. constructor. eauto using validity_ty_ctx. }
    assert (Γ ,, (lzero , Nat) ,, (l , s) ⊢< l > b' : s <[ psucc ]).
    { eapply ty_conv_ext. 2: eassumption.
      eapply type_conv. 1: eassumption. apply conv_psucc. assumption. }
    pb_cong.
  - apply conv_sym. eapply conv_subst1. 1: eassumption. assumption.
Qed.

(** ** Conversion is the equivalence closure of βη-reduction (Lemma 4.12)

  By induction on conversion, using the congruence rules of the
  equivalence closure of [⇛βη]. *)

Lemma conv_convr_gen :
  (∀ Γ l t A, Γ ⊢< l > t : A → True) ∧
  (∀ Γ l t u A, Γ ⊢< l > t ≡ u : A → convr Γ l A t u).
Proof.
  apply typing_mutind. all: try solve [ intros ; exact I ].
  - (* Π *)
    intros. eapply rstc_Pi. all: eauto using validity_conv_left.
  - (* λ *)
    intros. eapply rstc_lam. all: eauto using validity_conv_left.
  - (* application *)
    intros. eapply rstc_app. all: eauto using validity_conv_left.
  - (* Σ *)
    intros. eapply rstc_Sigma. all: eauto using validity_conv_left.
  - (* pair *)
    intros. eapply rstc_pair. all: eauto using validity_conv_left.
  - (* first projection *)
    intros. eapply rstc_pi1. all: eauto using validity_conv_left.
  - (* second projection *)
    intros. eapply rstc_pi2. all: eauto using validity_conv_left.
  - (* successor *)
    intros. eapply rstc_succ. assumption.
  - (* recursor *)
    intros. eapply rstc_rec. all: eauto using validity_conv_left.
  - (* functional β *)
    intros. apply rst_step. left. split. 2: (constructor ; apply pred_beta_refl).
    eapply conv_beta. all: eassumption.
  - (* first projection β *)
    intros. apply rst_step. left. split. 2: (constructor ; apply pred_beta_refl).
    eapply conv_pi1pair. all: eassumption.
  - (* second projection β *)
    intros. apply rst_step. left. split. 2: (constructor ; apply pred_beta_refl).
    eapply conv_pi2pair. all: eassumption.
  - (* first recursor β *)
    intros. apply rst_step. left. split. 2: (constructor ; apply pred_beta_refl).
    eapply conv_rec_zero. all: eassumption.
  - (* second recursor β *)
    intros. apply rst_step. left. split. 2: (constructor ; apply pred_beta_refl).
    eapply conv_rec_succ. all: eassumption.
  - (* η for Π *)
    intros Γ i j A B t hA _ hB _ ht _. apply rst_step. right.
    eapply (peta_expand _ _ _ _ _ (Pi i j A B)). 1: (apply peta_refl ; assumption).
    split. 1: constructor. apply conv_refl. constructor. all: assumption.
  - (* η for Σ *)
    intros Γ i j A B t hA _ hB _ ht _. apply rst_step. right.
    eapply (peta_expand _ _ _ _ _ (Sigma i j A B)). 1: (apply peta_refl ; assumption).
    split. 1: constructor. apply conv_refl. constructor. all: assumption.
  - (* η for the unit type *)
    intros Γ l t ht _. apply rst_step. right.
    eapply (peta_expand _ _ _ _ _ (Unit l)). 1: (apply peta_refl ; assumption).
    split. 1: constructor. apply conv_refl. constructor. eauto using validity_ty_ctx.
  - (* reflexivity *)
    intros. apply rst_refl.
  - (* symmetry *)
    intros. apply rst_sym. assumption.
  - (* transitivity *)
    intros. eapply rst_trans. all: eassumption.
  - (* conversion *)
    intros. eapply rstc_conv. all: eassumption.
Qed.

(** Lemma 4.12 *)
Lemma conv_convr Γ l t u T :
  Γ ⊢< l > t ≡ u : T ↔ Γ ⊢< l > t : T ∧ convr Γ l T t u.
Proof.
  split.
  - intros h. split. 1: eauto using validity_conv_left.
    apply conv_convr_gen. assumption.
  - intros [ht h]. eapply rstc_sound. all: eassumption.
Qed.

End Make.
