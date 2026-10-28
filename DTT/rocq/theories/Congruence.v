(** * Congruence of reflexive-transitive closures of typed relations

  Let [R] be a typed relation, sound with respect to conversion, closed under
  conversion of types and context conversion, and with the congruence rules of the
  η-expansion relation (Definition 4.9), which reduce one immediate subterm and keep
  the typing premises of the source for the other subterms. Then its
  reflexive-transitive closure, for fixed context, level and type, has the
  congruence rules reducing all immediate subterms, by reducing them one after the
  other. This is the argument of the proofs of Lemma 6.2(5) and Corollary 9.7. *)

From Stdlib Require Import Utf8 List Arith Lia Relation_Definitions Relation_Operators.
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

Section Congruence.

(** All the lemmas of the section are abstracted over all its hypotheses, in the same
  order. *)
#[local] Set Default Proof Using "All".

Variable R : trel.

Hypothesis R_sound : ∀ Γ l t u T, R Γ l t u T → Γ ⊢< l > t ≡ u : T.
Hypothesis R_conv : ∀ Γ l t u A B, R Γ l t u A → Γ ⊢< lsucc l > A ≡ B : Sort l → R Γ l t u B.
Hypothesis R_ctx : ∀ Γ Δ l t u T, R Γ l t u T → ⊢ Γ ≡ Δ → R Δ l t u T.

Hypothesis R_Pi_1 : ∀ Γ i j A B A',
  R Γ (lsucc i) A A' (Sort i) →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  R Γ (lsucc (lmax i j)) (Pi i j A B) (Pi i j A' B) (Sort (lmax i j)).
Hypothesis R_Pi_2 : ∀ Γ i j A B B',
  Γ ⊢< lsucc i > A : Sort i →
  R (Γ ,, (i , A)) (lsucc j) B B' (Sort j) →
  R Γ (lsucc (lmax i j)) (Pi i j A B) (Pi i j A B') (Sort (lmax i j)).

Hypothesis R_lam_1 : ∀ Γ i j A B t A',
  R Γ (lsucc i) A A' (Sort i) →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  Γ ,, (i , A) ⊢< j > t : B →
  R Γ (lmax i j) (lam i j A B t) (lam i j A' B t) (Pi i j A B).
Hypothesis R_lam_2 : ∀ Γ i j A B t B',
  Γ ⊢< lsucc i > A : Sort i →
  R (Γ ,, (i , A)) (lsucc j) B B' (Sort j) →
  Γ ,, (i , A) ⊢< j > t : B →
  R Γ (lmax i j) (lam i j A B t) (lam i j A B' t) (Pi i j A B).
Hypothesis R_lam_3 : ∀ Γ i j A B t t',
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  R (Γ ,, (i , A)) j t t' B →
  R Γ (lmax i j) (lam i j A B t) (lam i j A B t') (Pi i j A B).

Hypothesis R_app_1 : ∀ Γ i j A B t u A',
  R Γ (lsucc i) A A' (Sort i) →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  Γ ⊢< lmax i j > t : Pi i j A B →
  Γ ⊢< i > u : A →
  R Γ j (app i j A B t u) (app i j A' B t u) (B <[ u .. ]).
Hypothesis R_app_2 : ∀ Γ i j A B t u B',
  Γ ⊢< lsucc i > A : Sort i →
  R (Γ ,, (i , A)) (lsucc j) B B' (Sort j) →
  Γ ⊢< lmax i j > t : Pi i j A B →
  Γ ⊢< i > u : A →
  R Γ j (app i j A B t u) (app i j A B' t u) (B <[ u .. ]).
Hypothesis R_app_3 : ∀ Γ i j A B t u t',
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  R Γ (lmax i j) t t' (Pi i j A B) →
  Γ ⊢< i > u : A →
  R Γ j (app i j A B t u) (app i j A B t' u) (B <[ u .. ]).
Hypothesis R_app_4 : ∀ Γ i j A B t u u',
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  Γ ⊢< lmax i j > t : Pi i j A B →
  R Γ i u u' A →
  R Γ j (app i j A B t u) (app i j A B t u') (B <[ u .. ]).

Hypothesis R_Sigma_1 : ∀ Γ i j A B A',
  R Γ (lsucc i) A A' (Sort i) →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  R Γ (lsucc (lmax i j)) (Sigma i j A B) (Sigma i j A' B) (Sort (lmax i j)).
Hypothesis R_Sigma_2 : ∀ Γ i j A B B',
  Γ ⊢< lsucc i > A : Sort i →
  R (Γ ,, (i , A)) (lsucc j) B B' (Sort j) →
  R Γ (lsucc (lmax i j)) (Sigma i j A B) (Sigma i j A B') (Sort (lmax i j)).

Hypothesis R_pair_1 : ∀ Γ i j A B a b A',
  R Γ (lsucc i) A A' (Sort i) →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  Γ ⊢< i > a : A →
  Γ ⊢< j > b : B <[ a .. ] →
  R Γ (lmax i j) (pair i j A B a b) (pair i j A' B a b) (Sigma i j A B).
Hypothesis R_pair_2 : ∀ Γ i j A B a b B',
  Γ ⊢< lsucc i > A : Sort i →
  R (Γ ,, (i , A)) (lsucc j) B B' (Sort j) →
  Γ ⊢< i > a : A →
  Γ ⊢< j > b : B <[ a .. ] →
  R Γ (lmax i j) (pair i j A B a b) (pair i j A B' a b) (Sigma i j A B).
Hypothesis R_pair_3 : ∀ Γ i j A B a b a',
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  R Γ i a a' A →
  Γ ⊢< j > b : B <[ a .. ] →
  R Γ (lmax i j) (pair i j A B a b) (pair i j A B a' b) (Sigma i j A B).
Hypothesis R_pair_4 : ∀ Γ i j A B a b b',
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  Γ ⊢< i > a : A →
  R Γ j b b' (B <[ a .. ]) →
  R Γ (lmax i j) (pair i j A B a b) (pair i j A B a b') (Sigma i j A B).

Hypothesis R_pi1_1 : ∀ Γ i j A B t A',
  R Γ (lsucc i) A A' (Sort i) →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  Γ ⊢< lmax i j > t : Sigma i j A B →
  R Γ i (pi1 i j A B t) (pi1 i j A' B t) A.
Hypothesis R_pi1_2 : ∀ Γ i j A B t B',
  Γ ⊢< lsucc i > A : Sort i →
  R (Γ ,, (i , A)) (lsucc j) B B' (Sort j) →
  Γ ⊢< lmax i j > t : Sigma i j A B →
  R Γ i (pi1 i j A B t) (pi1 i j A B' t) A.
Hypothesis R_pi1_3 : ∀ Γ i j A B t t',
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  R Γ (lmax i j) t t' (Sigma i j A B) →
  R Γ i (pi1 i j A B t) (pi1 i j A B t') A.

Hypothesis R_pi2_1 : ∀ Γ i j A B t A',
  R Γ (lsucc i) A A' (Sort i) →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  Γ ⊢< lmax i j > t : Sigma i j A B →
  R Γ j (pi2 i j A B t) (pi2 i j A' B t) (B <[ (pi1 i j A B t) .. ]).
Hypothesis R_pi2_2 : ∀ Γ i j A B t B',
  Γ ⊢< lsucc i > A : Sort i →
  R (Γ ,, (i , A)) (lsucc j) B B' (Sort j) →
  Γ ⊢< lmax i j > t : Sigma i j A B →
  R Γ j (pi2 i j A B t) (pi2 i j A B' t) (B <[ (pi1 i j A B t) .. ]).
Hypothesis R_pi2_3 : ∀ Γ i j A B t t',
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  R Γ (lmax i j) t t' (Sigma i j A B) →
  R Γ j (pi2 i j A B t) (pi2 i j A B t') (B <[ (pi1 i j A B t) .. ]).

Hypothesis R_succ : ∀ Γ t t',
  R Γ lzero t t' Nat →
  R Γ lzero (succ t) (succ t') Nat.

Hypothesis R_rec_1 : ∀ Γ l P t a b P',
  R (Γ ,, (lzero , Nat)) (lsucc l) P P' (Sort l) →
  Γ ⊢< lzero > t : Nat →
  Γ ⊢< l > a : P <[ zero .. ] →
  Γ ,, (lzero , Nat) ,, (l , P) ⊢< l > b : P <[ psucc ] →
  R Γ l (rec l P t a b) (rec l P' t a b) (P <[ t .. ]).
Hypothesis R_rec_2 : ∀ Γ l P t a b t',
  Γ ,, (lzero , Nat) ⊢< lsucc l > P : Sort l →
  R Γ lzero t t' Nat →
  Γ ⊢< l > a : P <[ zero .. ] →
  Γ ,, (lzero , Nat) ,, (l , P) ⊢< l > b : P <[ psucc ] →
  R Γ l (rec l P t a b) (rec l P t' a b) (P <[ t .. ]).
Hypothesis R_rec_3 : ∀ Γ l P t a b a',
  Γ ,, (lzero , Nat) ⊢< lsucc l > P : Sort l →
  Γ ⊢< lzero > t : Nat →
  R Γ l a a' (P <[ zero .. ]) →
  Γ ,, (lzero , Nat) ,, (l , P) ⊢< l > b : P <[ psucc ] →
  R Γ l (rec l P t a b) (rec l P t a' b) (P <[ t .. ]).
Hypothesis R_rec_4 : ∀ Γ l P t a b b',
  Γ ,, (lzero , Nat) ⊢< lsucc l > P : Sort l →
  Γ ⊢< lzero > t : Nat →
  Γ ⊢< l > a : P <[ zero .. ] →
  R (Γ ,, (lzero , Nat) ,, (l , P)) l b b' (P <[ psucc ]) →
  R Γ l (rec l P t a b) (rec l P t a b') (P <[ t .. ]).

(** Sequences are sound, and closed under conversion of types and contexts. *)

Lemma rtc_sound Γ l T t u :
  Γ ⊢< l > t : T →
  rtc R Γ l T t u →
  Γ ⊢< l > t ≡ u : T.
Proof.
  intros ht h. apply Operators_Properties.clos_rt_rt1n_iff in h.
  induction h as [| t t1 u h1 h ih].
  - apply conv_refl. assumption.
  - eapply conv_trans. 1: eauto.
    apply ih. eapply validity_conv_right. eauto.
Qed.

Lemma rtc_conv Γ l A B t u :
  rtc R Γ l A t u →
  Γ ⊢< lsucc l > A ≡ B : Sort l →
  rtc R Γ l B t u.
Proof.
  intros h hAB. induction h.
  - apply rt_step. eauto.
  - apply rt_refl.
  - eapply rt_trans. all: eassumption.
Qed.

Lemma rtc_ctx Γ Δ l T t u :
  rtc R Γ l T t u →
  ⊢ Γ ≡ Δ →
  rtc R Δ l T t u.
Proof.
  intros h hc. induction h.
  - apply rt_step. eauto.
  - apply rt_refl.
  - eapply rt_trans. all: eassumption.
Qed.

(** Lifting a sequence of steps of an immediate subterm. *)
Lemma rtc_lift (f : term → term) Γ' l' S Γ l T s0 s1 :
  Γ' ⊢< l' > s0 : S →
  (∀ s s', Γ' ⊢< l' > s0 ≡ s : S → R Γ' l' s s' S → R Γ l (f s) (f s') T) →
  rtc R Γ' l' S s0 s1 →
  rtc R Γ l T (f s0) (f s1).
Proof.
  intros hs0 hf h. apply Operators_Properties.clos_rt_rt1n_iff in h.
  induction h as [| s s1 s2 h1 h ih].
  - apply rt_refl.
  - eapply rt_trans.
    + apply rt_step. apply hf. 2: eassumption. apply conv_refl. assumption.
    + apply ih.
      * eapply validity_conv_right. eauto.
      * intros r r' hr hrr'. apply hf. 2: assumption.
        eapply conv_trans. 2: eassumption. eauto.
Qed.

Ltac lift f :=
  eapply rt_trans ; [ eapply (rtc_lift f) ; [ eassumption | intros ?s ?s' ?hs ?hss' | eassumption ] | ].

Lemma rtc_typing Γ l T t u :
  Γ ⊢< l > t : T →
  rtc R Γ l T t u →
  Γ ⊢< l > u : T.
Proof.
  intros. eapply validity_conv_right. eapply rtc_sound. all: eassumption.
Qed.

(** Congruence rules *)

Lemma rtc_Pi Γ i j A B A' B' :
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  rtc R Γ (lsucc i) (Sort i) A A' →
  rtc R (Γ ,, (i , A)) (lsucc j) (Sort j) B B' →
  rtc R Γ (lsucc (lmax i j)) (Sort (lmax i j)) (Pi i j A B) (Pi i j A' B').
Proof.
  intros hA hB hAA hBB.
  assert (hB' : Γ ,, (i , A) ⊢< lsucc j > B' : Sort j) by eauto using rtc_typing.
  lift (λ x, Pi i j A x).
  { apply R_Pi_2. all: assumption. }
  eapply (rtc_lift (λ x, Pi i j x B')). 1,3: eassumption.
  intros s s' hs hss'. apply R_Pi_1. 1: assumption.
  eapply ty_conv_ext. all: eassumption.
Qed.

Lemma rtc_Sigma Γ i j A B A' B' :
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  rtc R Γ (lsucc i) (Sort i) A A' →
  rtc R (Γ ,, (i , A)) (lsucc j) (Sort j) B B' →
  rtc R Γ (lsucc (lmax i j)) (Sort (lmax i j)) (Sigma i j A B) (Sigma i j A' B').
Proof.
  intros hA hB hAA hBB.
  assert (hB' : Γ ,, (i , A) ⊢< lsucc j > B' : Sort j) by eauto using rtc_typing.
  lift (λ x, Sigma i j A x).
  { apply R_Sigma_2. all: assumption. }
  eapply (rtc_lift (λ x, Sigma i j x B')). 1,3: eassumption.
  intros s s' hs hss'. apply R_Sigma_1. 1: assumption.
  eapply ty_conv_ext. all: eassumption.
Qed.

Lemma rtc_lam Γ i j A B t A' B' t' :
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  Γ ,, (i , A) ⊢< j > t : B →
  rtc R Γ (lsucc i) (Sort i) A A' →
  rtc R (Γ ,, (i , A)) (lsucc j) (Sort j) B B' →
  rtc R (Γ ,, (i , A)) j B t t' →
  rtc R Γ (lmax i j) (Pi i j A B) (lam i j A B t) (lam i j A' B' t').
Proof.
  intros hA hB ht hAA hBB htt.
  assert (hB' : Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j) by eauto using rtc_sound.
  assert (ht' : Γ ,, (i , A) ⊢< j > t' : B) by eauto using rtc_typing.
  lift (λ x, lam i j A B x).
  { apply R_lam_3. all: assumption. }
  lift (λ x, lam i j A x t').
  { eapply R_conv.
    - apply R_lam_2. all: try eassumption.
      eapply type_conv. 1: eassumption. eauto using conv_trans.
    - apply conv_pi'. 1: apply conv_refl ; assumption.
      apply conv_sym. assumption. }
  eapply (rtc_lift (λ x, lam i j x B' t')). 1,3: eassumption.
  intros s s' hs hss'. eapply R_conv.
  - apply R_lam_1. 1: assumption.
    + eapply ty_conv_ext. 2: eassumption. eauto using validity_conv_right.
    + eapply ty_conv_ext. 2: eassumption. eapply type_conv. all: eassumption.
  - apply conv_sym. apply conv_pi'. all: assumption.
Qed.

Lemma rtc_app Γ i j A B t u A' B' t' u' :
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  Γ ⊢< lmax i j > t : Pi i j A B →
  Γ ⊢< i > u : A →
  rtc R Γ (lsucc i) (Sort i) A A' →
  rtc R (Γ ,, (i , A)) (lsucc j) (Sort j) B B' →
  rtc R Γ (lmax i j) (Pi i j A B) t t' →
  rtc R Γ i A u u' →
  rtc R Γ j (B <[ u .. ]) (app i j A B t u) (app i j A' B' t' u').
Proof.
  intros hA hB ht hu hAA hBB htt huu.
  assert (hB' : Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j) by eauto using rtc_sound.
  assert (ht' : Γ ⊢< lmax i j > t' : Pi i j A B) by eauto using rtc_typing.
  assert (hu' : Γ ⊢< i > u ≡ u' : A) by eauto using rtc_sound.
  lift (λ x, app i j A B x u).
  { apply R_app_3. all: assumption. }
  lift (λ x, app i j A B t' x).
  { eapply R_conv.
    - apply R_app_4. all: assumption.
    - eapply conv_sort_refl_subst1. 1: eassumption.
      apply conv_sym. assumption. }
  lift (λ x, app i j A x t' u').
  { eapply R_conv.
    - apply R_app_2. all: try eassumption.
      + eapply type_conv. 1: eassumption. apply conv_pi'. 1: apply conv_refl ; assumption.
        assumption.
      + eapply validity_conv_right. eassumption.
    - eapply conv_subst1. 1: (apply conv_sym ; eassumption).
      apply conv_sym. assumption. }
  eapply (rtc_lift (λ x, app i j x B' t' u')). 1,3: eassumption.
  intros s s' hs hss'.
  assert (hBB' : Γ ⊢< lsucc (lmax i j) > Pi i j A B ≡ Pi i j s B' : Sort (lmax i j)).
  { apply conv_pi'. all: assumption. }
  eapply R_conv.
  - apply R_app_1. 1: assumption.
    + eapply ty_conv_ext. 2: eassumption. eauto using validity_conv_right.
    + eapply type_conv. all: eassumption.
    + eapply type_conv. 1: eapply validity_conv_right ; eassumption. assumption.
  - eapply conv_subst1. 1: (apply conv_sym ; eassumption).
    apply conv_sym. assumption.
Qed.

Lemma rtc_pair Γ i j A B a b A' B' a' b' :
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  Γ ⊢< i > a : A →
  Γ ⊢< j > b : B <[ a .. ] →
  rtc R Γ (lsucc i) (Sort i) A A' →
  rtc R (Γ ,, (i , A)) (lsucc j) (Sort j) B B' →
  rtc R Γ i A a a' →
  rtc R Γ j (B <[ a .. ]) b b' →
  rtc R Γ (lmax i j) (Sigma i j A B) (pair i j A B a b) (pair i j A' B' a' b').
Proof.
  intros hA hB ha hb hAA hBB haa hbb.
  assert (hB' : Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j) by eauto using rtc_sound.
  assert (ha' : Γ ⊢< i > a ≡ a' : A) by eauto using rtc_sound.
  assert (hb' : Γ ⊢< j > b' : B <[ a .. ]) by eauto using rtc_typing.
  lift (λ x, pair i j A B a x).
  { apply R_pair_4. all: assumption. }
  lift (λ x, pair i j A B x b').
  { apply R_pair_3. 1-3: assumption.
    eapply type_conv. 1: eassumption.
    eapply conv_sort_refl_subst1. all: eassumption. }
  lift (λ x, pair i j A x a' b').
  { eapply R_conv.
    - apply R_pair_2. all: try eassumption.
      + eapply validity_conv_right. eassumption.
      + eapply type_conv. 1: eassumption.
        eapply conv_subst1. all: eassumption.
    - apply conv_sigma'. 1: apply conv_refl ; assumption.
      apply conv_sym. assumption. }
  eapply (rtc_lift (λ x, pair i j x B' a' b')). 1,3: eassumption.
  intros s s' hs hss'.
  eapply R_conv.
  - apply R_pair_1. 1: assumption.
    + eapply ty_conv_ext. 2: eassumption. eauto using validity_conv_right.
    + eapply type_conv. 1: eapply validity_conv_right ; eassumption. assumption.
    + eapply type_conv. 1: eassumption.
      eapply conv_subst1. 2: eassumption. assumption.
  - apply conv_sym. apply conv_sigma'. 1: assumption. assumption.
Qed.

Lemma rtc_pi1 Γ i j A B t A' B' t' :
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  Γ ⊢< lmax i j > t : Sigma i j A B →
  rtc R Γ (lsucc i) (Sort i) A A' →
  rtc R (Γ ,, (i , A)) (lsucc j) (Sort j) B B' →
  rtc R Γ (lmax i j) (Sigma i j A B) t t' →
  rtc R Γ i A (pi1 i j A B t) (pi1 i j A' B' t').
Proof.
  intros hA hB ht hAA hBB htt.
  assert (hB' : Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j) by eauto using rtc_sound.
  assert (ht' : Γ ⊢< lmax i j > t' : Sigma i j A B) by eauto using rtc_typing.
  lift (λ x, pi1 i j A B x).
  { apply R_pi1_3. all: assumption. }
  lift (λ x, pi1 i j A x t').
  { apply R_pi1_2. 1,2: assumption.
    eapply type_conv. 1: eassumption. apply conv_sigma'. 1: apply conv_refl ; assumption.
    assumption. }
  eapply (rtc_lift (λ x, pi1 i j x B' t')). 1,3: eassumption.
  intros s s' hs hss'.
  eapply R_conv.
  - apply R_pi1_1. 1: assumption.
    + eapply ty_conv_ext. 2: eassumption. eauto using validity_conv_right.
    + eapply type_conv. 1: eassumption. apply conv_sigma'. all: assumption.
  - apply conv_sym. assumption.
Qed.

Lemma rtc_pi2 Γ i j A B t A' B' t' :
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
  Γ ⊢< lmax i j > t : Sigma i j A B →
  rtc R Γ (lsucc i) (Sort i) A A' →
  rtc R (Γ ,, (i , A)) (lsucc j) (Sort j) B B' →
  rtc R Γ (lmax i j) (Sigma i j A B) t t' →
  rtc R Γ j (B <[ (pi1 i j A B t) .. ]) (pi2 i j A B t) (pi2 i j A' B' t').
Proof.
  intros hA hB ht hAA hBB htt.
  assert (hB' : Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j) by eauto using rtc_sound.
  assert (ht' : Γ ⊢< lmax i j > t ≡ t' : Sigma i j A B) by eauto using rtc_sound.
  assert (hp : Γ ⊢< i > pi1 i j A B t ≡ pi1 i j A B t' : A).
  { econstructor. all: eauto using conv_refl. }
  lift (λ x, pi2 i j A B x).
  { eapply R_conv.
    - apply R_pi2_3. all: assumption.
    - eapply conv_sort_refl_subst1. 1: eassumption.
      eapply conv_sym. econstructor. all: eauto using conv_refl. }
  lift (λ x, pi2 i j A x t').
  { eapply R_conv.
    - apply R_pi2_2. 1,2: assumption.
      eapply type_conv. 1: eapply validity_conv_right ; eassumption.
      apply conv_sigma'. 1: apply conv_refl ; assumption. assumption.
    - assert (hp' : Γ ⊢< i > pi1 i j A s t' ≡ pi1 i j A B t : A).
      { eapply conv_sym. econstructor. 1: assumption. 1: apply conv_refl ; assumption.
        all: assumption. }
      eapply conv_subst1. 2: eassumption. apply conv_sym. assumption. }
  eapply (rtc_lift (λ x, pi2 i j x B' t')). 1,3: eassumption.
  intros s s' hs hss'.
  assert (hS : Γ ⊢< lsucc (lmax i j) > Sigma i j A B ≡ Sigma i j s B' : Sort (lmax i j)).
  { apply conv_sigma'. all: assumption. }
  eapply R_conv.
  - apply R_pi2_1. 1: assumption.
    + eapply ty_conv_ext. 2: eassumption. eauto using validity_conv_right.
    + eapply type_conv. 2: eassumption. eapply validity_conv_right. eassumption.
  - assert (hp' : Γ ⊢< i > pi1 i j s B' t' ≡ pi1 i j A B t : A).
    { eapply conv_sym. econstructor. all: assumption. }
    eapply conv_subst1. 2: exact hp'.
    apply conv_sym. assumption.
Qed.

Lemma rtc_succ Γ t t' :
  rtc R Γ lzero Nat t t' →
  rtc R Γ lzero Nat (succ t) (succ t').
Proof.
  intros h. induction h.
  - apply rt_step. eauto.
  - apply rt_refl.
  - eapply rt_trans. all: eassumption.
Qed.

Lemma rtc_rec Γ l P t a b P' t' a' b' :
  Γ ,, (lzero , Nat) ⊢< lsucc l > P : Sort l →
  Γ ⊢< lzero > t : Nat →
  Γ ⊢< l > a : P <[ zero .. ] →
  Γ ,, (lzero , Nat) ,, (l , P) ⊢< l > b : P <[ psucc ] →
  rtc R (Γ ,, (lzero , Nat)) (lsucc l) (Sort l) P P' →
  rtc R Γ lzero Nat t t' →
  rtc R Γ l (P <[ zero .. ]) a a' →
  rtc R (Γ ,, (lzero , Nat) ,, (l , P)) l (P <[ psucc ]) b b' →
  rtc R Γ l (P <[ t .. ]) (rec l P t a b) (rec l P' t' a' b').
Proof.
  intros hP ht ha hb hPP htt haa hbb.
  assert (ht' : Γ ⊢< lzero > t ≡ t' : Nat) by eauto using rtc_sound.
  assert (ha' : Γ ⊢< l > a' : P <[ zero .. ]) by eauto using rtc_typing.
  assert (hb' : Γ ,, (lzero , Nat) ,, (l , P) ⊢< l > b' : P <[ psucc ]) by eauto using rtc_typing.
  lift (λ x, rec l P x a b).
  { eapply R_conv.
    - apply R_rec_2. all: assumption.
    - eapply conv_sort_refl_subst1. 1: eassumption. apply conv_sym. assumption. }
  lift (λ x, rec l P t' x b).
  { eapply R_conv.
    - apply R_rec_3. all: try eassumption. eapply validity_conv_right. eassumption.
    - eapply conv_sort_refl_subst1. 1: eassumption. apply conv_sym. assumption. }
  lift (λ x, rec l P t' a' x).
  { eapply R_conv.
    - apply R_rec_4. all: try eassumption. eapply validity_conv_right. eassumption.
    - eapply conv_sort_refl_subst1. 1: eassumption. apply conv_sym. assumption. }
  eapply (rtc_lift (λ x, rec l x t' a' b')). 1,3: eassumption.
  intros s s' hs hss'.
  eapply R_conv.
  - apply R_rec_1. 1: assumption.
    + eapply validity_conv_right. eassumption.
    + eapply type_conv. 1: eassumption.
      eapply conv_subst1. 1: eassumption.
      apply conv_refl. constructor. eauto using validity_ty_ctx.
    + eapply ty_conv_ext. 2: eassumption.
      eapply type_conv. 1: eassumption. apply conv_psucc. assumption.
  - apply conv_sym. eapply conv_subst1. 1: eassumption. assumption.
Qed.

End Congruence.

End Make.
