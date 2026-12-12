(** * The type-first checker (Section 8.1, Definition 8.1, Figure 4)

  The type-first checker, its soundness (Section 8), and its completeness (Theorem 8.2),
  from the completeness of the algorithm (Theorem 4.7). *)

From Stdlib Require Import Utf8 List Arith Lia Relation_Definitions Relation_Operators
  Operators_Properties.
From DTT Require Import core unscoped Util RAsimpl Levels UnitTypes.
From DTT Require Completeness.

Module Make (Import L : Levels) (Import U : UnitTypes).

Module Export CompletenessL := Completeness.Make L U.

Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

(** ** The checker (Figure 4)

  [Γ ⊢ t ≈ t' : T] means that the checker accepts [t] and [t'] at type [T], and
  [Γ ⊢ S ≈ne S' : U] that it accepts the whnes [S] and [S'], synthesising the type [U]
  from [S]. As in the paper, each rule computes the whnf of the type, and the rules
  for whnes compute the whnf of the synthesised type of their principal argument. In
  the rule for dependent function types, the fresh variable is [var 0], and the terms
  are weakened. *)

Reserved Notation "Γ ⊢ t ≈ u : A" (at level 50, t, u, A at next level).
Reserved Notation "Γ ⊢ t ≈ne u : A" (at level 50, t, u, A at next level).

Inductive tf : ctx → term → term → term → Prop :=
| tf_pi Γ T i j A B t t' :
    T ↘w Pi i j A B →
    Γ ,, (i , A) ⊢ app i j (S ⋅ A) (up_ren S ⋅ B) (S ⋅ t) (var 0)
      ≈ app i j (S ⋅ A) (up_ren S ⋅ B) (S ⋅ t') (var 0) : B →
    Γ ⊢ t ≈ t' : T
| tf_sigma Γ T i j A B t t' :
    T ↘w Sigma i j A B →
    Γ ⊢ pi1 i j A B t ≈ pi1 i j A B t' : A →
    Γ ⊢ pi2 i j A B t ≈ pi2 i j A B t' : B <[ (pi1 i j A B t) .. ] →
    Γ ⊢ t ≈ t' : T
| tf_unit Γ T l t t' :
    unit_on = true →
    T ↘w Unit l →
    Γ ⊢ t ≈ t' : T
| tf_zero Γ T t t' :
    T ↘w Nat →
    t ↘w zero →
    t' ↘w zero →
    Γ ⊢ t ≈ t' : T
| tf_succ Γ T t t' m m' :
    T ↘w Nat →
    t ↘w succ m →
    t' ↘w succ m' →
    Γ ⊢ m ≈ m' : Nat →
    Γ ⊢ t ≈ t' : T
| tf_sort Γ T l t t' k :
    T ↘w Sort l →
    t ↘w Sort k →
    t' ↘w Sort k →
    Γ ⊢ t ≈ t' : T
| tf_unit_ty Γ T l t t' k :
    unit_on = true →
    T ↘w Sort l →
    t ↘w Unit k →
    t' ↘w Unit k →
    Γ ⊢ t ≈ t' : T
| tf_nat Γ T l t t' :
    T ↘w Sort l →
    t ↘w Nat →
    t' ↘w Nat →
    Γ ⊢ t ≈ t' : T
| tf_pi_ty Γ T l t t' i j A B A' B' :
    T ↘w Sort l →
    t ↘w Pi i j A B →
    t' ↘w Pi i j A' B' →
    Γ ⊢ A ≈ A' : Sort i →
    Γ ,, (i , A) ⊢ B ≈ B' : Sort j →
    Γ ⊢ t ≈ t' : T
| tf_sigma_ty Γ T l t t' i j A B A' B' :
    T ↘w Sort l →
    t ↘w Sigma i j A B →
    t' ↘w Sigma i j A' B' →
    Γ ⊢ A ≈ A' : Sort i →
    Γ ,, (i , A) ⊢ B ≈ B' : Sort j →
    Γ ⊢ t ≈ t' : T
| tf_whne Γ T C t t' s s' U :
    T ↘w C →
    pos_or_whne C →
    t ↘w s →
    t' ↘w s' →
    Γ ⊢ s ≈ne s' : U →
    Γ ⊢ t ≈ t' : T

with tf_ne : ctx → term → term → term → Prop :=
| tf_var Γ x l A :
    Γ ∋< l > x : A →
    Γ ⊢ var x ≈ne var x : A
| tf_app Γ i j A B i' j' A' B' i'' j'' A'' B'' m m' q q' U :
    Γ ⊢ m ≈ne m' : U →
    U ↘w Pi i j A B →
    Γ ⊢ q ≈ q' : A →
    Γ ⊢ app i' j' A' B' m q ≈ne app i'' j'' A'' B'' m' q' : B <[ q .. ]
| tf_pi1 Γ i j A B i' j' A' B' i'' j'' A'' B'' m m' U :
    Γ ⊢ m ≈ne m' : U →
    U ↘w Sigma i j A B →
    Γ ⊢ pi1 i' j' A' B' m ≈ne pi1 i'' j'' A'' B'' m' : A
| tf_pi2 Γ i j A B i' j' A' B' i'' j'' A'' B'' m m' U :
    Γ ⊢ m ≈ne m' : U →
    U ↘w Sigma i j A B →
    Γ ⊢ pi2 i' j' A' B' m ≈ne pi2 i'' j'' A'' B'' m' : B <[ (pi1 i j A B m) .. ]
| tf_rec Γ l P P' m m' a a' b b' U :
    Γ ⊢ m ≈ne m' : U →
    U ↘w Nat →
    Γ ,, (lzero , Nat) ⊢ P ≈ P' : Sort l →
    Γ ⊢ a ≈ a' : P <[ zero .. ] →
    Γ ,, (lzero , Nat) ,, (l , P) ⊢ b ≈ b' : P <[ psucc ] →
    Γ ⊢ rec l P m a b ≈ne rec l P' m' a' b' : P <[ m .. ]

where "Γ ⊢ t ≈ u : A" := (tf Γ t u A)
and "Γ ⊢ t ≈ne u : A" := (tf_ne Γ t u A).

Scheme tf_mut := Induction for tf Sort Prop
with tf_ne_mut := Induction for tf_ne Sort Prop.

Combined Scheme tf_mutind from tf_mut, tf_ne_mut.

Section TypeFirst.

Context `{HI : Injectivity}.

(** ** Auxiliary lemmas *)

Lemma red_w_ty_conv Γ l t T C :
  Γ ⊢< l > t : T →
  T ↘w C →
  Γ ⊢< lsucc l > T ≡ C : Sort l.
Proof.
  intros ht hT. eapply red_w_nf_conv. 2: eassumption. eapply validity_ty_ty. eassumption.
Qed.

Lemma lvl_nat Γ l t :
  Γ ⊢< l > t : Nat →
  l = lzero.
Proof.
  intros ht. apply validity_ty_ty, type_inv in ht. inversion ht. apply lsucc_inj. assumption.
Qed.

Lemma lvl_sort Γ l t k :
  Γ ⊢< l > t : Sort k →
  l = lsucc k.
Proof.
  intros ht. apply validity_ty_ty, type_inv in ht. inversion ht. apply lsucc_inj. assumption.
Qed.

Lemma algo_ne_whne :
  (∀ Γ t v T, Γ ⊢ t ↘nf v : T → True) ∧
  (∀ Γ t v C, Γ ⊢ t ↘nfw v : C → True) ∧
  (∀ Γ m n T, Γ ⊢ m ↘ne n : T → whne m) ∧
  (∀ Γ m n C, Γ ⊢ m ↘new n : C → whne m).
Proof.
  apply algo_mutind. all: intros.
  all: first [ exact I | assumption | constructor ; assumption | apply whne_var ].
Qed.

(** η-expansions and whnfs *)

Lemma ebody_whnf_lam Γ i j A B t i' j' A' B' m :
  Γ ⊢< lmax i j > t : Pi i j A B →
  t ↘w lam i' j' A' B' m →
  Γ ,, (i , A) ⊢< j > ebody i j A B t ≡ m : B.
Proof.
  intros ht hw.
  pose proof (ebody_conv _ _ _ _ _ _ _ (red_w_nf_conv _ _ _ _ _ ht hw)) as h.
  eapply conv_trans. 1: exact h.
  eapply red_w_conv. 2: apply ebody_lam.
  eapply validity_conv_right. exact h.
Qed.

Lemma pi1_whnf_pair Γ i j A B t i' j' A' B' m1 m2 :
  Γ ⊢< lmax i j > t : Sigma i j A B →
  t ↘w pair i' j' A' B' m1 m2 →
  Γ ⊢< i > pi1 i j A B t ≡ m1 : A ∧
  Γ ⊢< j > pi2 i j A B t ≡ m2 : B <[ (pi1 i j A B t) .. ].
Proof.
  intros ht hw.
  pose proof (validity_ty_ty _ _ _ _ ht) as hSig.
  destruct (sigma_ty_inv _ _ _ _ _ _ hSig) as (_ & hA & hB).
  pose proof (red_w_nf_conv _ _ _ _ _ ht hw) as htw.
  assert (h1 : Γ ⊢< i > pi1 i j A B t ≡ pi1 i j A B (pair i' j' A' B' m1 m2) : A).
  { econstructor. 1: exact hA. 1,2: apply conv_refl ; assumption. exact htw. }
  assert (h2 : Γ ⊢< j > pi2 i j A B t ≡ pi2 i j A B (pair i' j' A' B' m1 m2) : B <[ (pi1 i j A B t) .. ]).
  { econstructor. 1: exact hA. 1,2: apply conv_refl ; assumption. exact htw. }
  split.
  - eapply conv_trans. 1: exact h1.
    eapply red_w_conv. 2: constructor. eapply validity_conv_right. exact h1.
  - eapply conv_trans. 1: exact h2.
    eapply red_w_conv. 2: constructor. eapply validity_conv_right. exact h2.
Qed.

Lemma eta_pi_ext Γ i j A B t t' :
  Γ ⊢< lmax i j > t : Pi i j A B →
  Γ ⊢< lmax i j > t' : Pi i j A B →
  Γ ,, (i , A) ⊢< j > ebody i j A B t ≡ ebody i j A B t' : B →
  Γ ⊢< lmax i j > t ≡ t' : Pi i j A B.
Proof.
  intros ht ht' h.
  pose proof (validity_ty_ty _ _ _ _ ht) as hPi.
  destruct (pi_ty_inv _ _ _ _ _ _ hPi) as (_ & hA & hB).
  eapply conv_trans. 1: (eapply conv_eta_pi ; eassumption).
  eapply conv_trans. 2: (apply conv_sym ; eapply conv_eta_pi ; eassumption).
  apply conv_lam. 1: assumption.
  - apply conv_refl. assumption.
  - apply conv_refl. assumption.
  - exact h.
Qed.

Lemma eta_sigma_ext Γ i j A B t t' :
  Γ ⊢< lmax i j > t : Sigma i j A B →
  Γ ⊢< lmax i j > t' : Sigma i j A B →
  Γ ⊢< i > pi1 i j A B t ≡ pi1 i j A B t' : A →
  Γ ⊢< j > pi2 i j A B t ≡ pi2 i j A B t' : B <[ (pi1 i j A B t) .. ] →
  Γ ⊢< lmax i j > t ≡ t' : Sigma i j A B.
Proof.
  intros ht ht' h1 h2.
  pose proof (validity_ty_ty _ _ _ _ ht) as hSig.
  destruct (sigma_ty_inv _ _ _ _ _ _ hSig) as (_ & hA & hB).
  eapply conv_trans. 1: (eapply conv_eta_sigma ; eassumption).
  eapply conv_trans. 2: (apply conv_sym ; eapply conv_eta_sigma ; eassumption).
  apply conv_pair. 1: assumption.
  - apply conv_refl. assumption.
  - apply conv_refl. assumption.
  - exact h1.
  - exact h2.
Qed.

Lemma eta_unit_ext Γ l t t' T k :
  Γ ⊢< l > t : T →
  Γ ⊢< l > t' : T →
  Γ ⊢< lsucc l > T ≡ Unit k : Sort l →
  Γ ⊢< l > t ≡ t' : T.
Proof.
  intros ht ht' hT.
  assert (hU : Γ ⊢< lsucc l > Unit k : Sort l) by (eapply validity_conv_right ; eassumption).
  pose proof (unit_on_unit _ _ _ _ hU) as hon.
  apply type_inv in hU. inversion hU. subst. apply lsucc_inj in lvl_eq. subst.
  eapply conv_conv. 2: (apply conv_sym ; eassumption).
  eapply conv_trans.
  - apply conv_eta_unit. 1: assumption. eapply type_conv. all: eassumption.
  - apply conv_sym. apply conv_eta_unit. 1: assumption. eapply type_conv. all: eassumption.
Qed.

(** Typing of introductions: their types reduce to the corresponding canonical types. *)

Lemma lam_type Γ l T i j A B m :
  Γ ⊢< l > lam i j A B m : T →
  l = lmax i j ∧ ∃ A0 B0, T ↘w Pi i j A0 B0.
Proof.
  intros h. apply type_inv in h. inversion h. subst. split. 1: reflexivity.
  destruct (whnf_pi _ _ _ _ _ _ _ conv_ty) as (A0 & B0 & hw & _). eauto.
Qed.

Lemma pair_type Γ l T i j A B m1 m2 :
  Γ ⊢< l > pair i j A B m1 m2 : T →
  l = lmax i j ∧ ∃ A0 B0, T ↘w Sigma i j A0 B0.
Proof.
  intros h. apply type_inv in h. inversion h. subst. split. 1: reflexivity.
  destruct (whnf_sigma _ _ _ _ _ _ _ conv_ty) as (A0 & B0 & hw & _). eauto.
Qed.

Lemma star_type Γ l T k :
  Γ ⊢< l > star k : T →
  Γ ⊢< lsucc l > T ≡ Unit k : Sort l.
Proof.
  intros h. apply type_inv in h. inversion h. subst. assumption.
Qed.

(** The typing of the reduct of a well-typed term *)
Lemma red_w_typing Γ l t s T :
  Γ ⊢< l > t : T →
  t ↘w s →
  Γ ⊢< l > s : T.
Proof.
  intros ht hw. eapply validity_conv_right. eapply red_w_nf_conv. all: eassumption.
Qed.

(** Eliminations with convertible annotations *)

Lemma pi1_conv Γ i j A B A' B' t u :
  Γ ⊢< lsucc i > A ≡ A' : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
  Γ ⊢< lmax i j > t ≡ u : Sigma i j A B →
  Γ ⊢< i > pi1 i j A B t ≡ pi1 i j A' B' u : A.
Proof.
  intros. econstructor. 2-4: eassumption. eapply validity_conv_left. eassumption.
Qed.

Lemma pi2_conv Γ i j A B A' B' t u :
  Γ ⊢< lsucc i > A ≡ A' : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
  Γ ⊢< lmax i j > t ≡ u : Sigma i j A B →
  Γ ⊢< j > pi2 i j A B t ≡ pi2 i j A' B' u : B <[ (pi1 i j A B t) .. ].
Proof.
  intros. econstructor. 2-4: eassumption. eapply validity_conv_left. eassumption.
Qed.

Lemma ebody_conv_annot Γ i j A B A' B' t u :
  Γ ⊢< lsucc i > A ≡ A' : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
  Γ ⊢< lmax i j > t ≡ u : Pi i j A B →
  Γ ,, (i , A) ⊢< j > ebody i j A B t ≡ ebody i j A' B' u : B.
Proof.
  intros hAA hBB h.
  assert (hPP : Γ ⊢< lsucc (lmax i j) > Pi i j A B ≡ Pi i j A' B' : Sort (lmax i j))
    by (apply conv_pi' ; assumption).
  assert (hA : Γ ⊢< lsucc i > A : Sort i) by (eapply validity_conv_left ; eassumption).
  pose proof (conv_weak _ _ _ _ _ i A hPP hA) as hPPw. cbn in hPPw.
  destruct (pi_inj _ _ _ _ _ _ _ _ _ _ hPPw) as (_ & _ & hAAw & hBBw).
  pose proof (conv_weak _ _ _ _ _ i A h hA) as hw. cbn in hw.
  pose proof (validity_conv_left _ _ _ _ _ hAAw) as hAw.
  unfold ebody. eapply meta_conv_conv.
  1: eapply conv_app.
  - exact hAw.
  - exact hAAw.
  - exact hBBw.
  - exact hw.
  - apply conv_refl. econstructor. 1: (eapply validity_ty_ctx ; exact hAw). constructor.
  - apply ren_up_subst_var0.
Qed.

(** The type of the second component of a pair, with the first projection annotated by
  convertible annotations *)
Lemma pi1_annot Γ i j A B A' B' t :
  Γ ⊢< lsucc i > A ≡ A' : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
  Γ ⊢< lmax i j > t : Sigma i j A B →
  Γ ⊢< lsucc j > B <[ (pi1 i j A' B' t) .. ] ≡ B <[ (pi1 i j A B t) .. ] : Sort j.
Proof.
  intros hAA hBB ht. eapply conv_subst1.
  - apply conv_refl. eapply validity_conv_left. exact hBB.
  - apply conv_sym. apply pi1_conv. 1,2: assumption. apply conv_refl. exact ht.
Qed.

(** ** Soundness of the rules shared by the checkers

  Each lemma below is the soundness of a kind of rule, shared by two or three of the
  checkers, with the induction hypotheses on the premises as hypotheses. *)

Lemma sound_whnf_eq Γ l t t' w T :
  Γ ⊢< l > t : T →
  Γ ⊢< l > t' : T →
  t ↘w w →
  t' ↘w w →
  Γ ⊢< l > t ≡ t' : T.
Proof.
  intros ht ht' hw hw'. eapply conv_trans. 1: (eapply red_w_nf_conv ; eassumption).
  apply conv_sym. eapply red_w_nf_conv. all: eassumption.
Qed.

Lemma sound_star Γ l t t' k T :
  Γ ⊢< l > t : T →
  Γ ⊢< l > t' : T →
  t ↘w star k →
  Γ ⊢< l > t ≡ t' : T.
Proof.
  intros ht ht' hw. eapply eta_unit_ext. 1,2: eassumption.
  apply star_type. eapply red_w_typing. 1: exact ht. exact hw.
Qed.

Lemma sound_unit_ty Γ l t t' k T :
  Γ ⊢< l > t : T →
  Γ ⊢< l > t' : T →
  T ↘w Unit k →
  Γ ⊢< l > t ≡ t' : T.
Proof.
  intros ht ht' hT. eapply eta_unit_ext. 1,2: eassumption.
  eapply red_w_ty_conv. all: eassumption.
Qed.

Lemma sound_succ Γ l t t' m m' T :
  Γ ⊢< l > t : T →
  Γ ⊢< l > t' : T →
  t ↘w succ m →
  t' ↘w succ m' →
  (Γ ⊢< lzero > m : Nat → Γ ⊢< lzero > m' : Nat → Γ ⊢< lzero > m ≡ m' : Nat) →
  Γ ⊢< l > t ≡ t' : T.
Proof.
  intros ht ht' hw hw' ih.
  pose proof (red_w_nf_conv _ _ _ _ _ ht hw) as htm.
  pose proof (red_w_nf_conv _ _ _ _ _ ht' hw') as htm'.
  pose proof (validity_conv_right _ _ _ _ _ htm) as hs. apply type_inv in hs. inversion hs. subst.
  pose proof (validity_conv_right _ _ _ _ _ htm') as hs'. apply type_inv in hs'. inversion hs'. subst.
  eapply conv_trans. 1: exact htm.
  eapply conv_trans. 2: (apply conv_sym ; exact htm').
  eapply conv_conv. 2: (apply conv_sym ; eassumption).
  constructor. apply ih. all: assumption.
Qed.

(** Two Π-types or two Σ-types *)
Ltac sound_ty_former conv_former :=
  intros ht ht' hw hw' ihA ihB ;
  pose proof (red_w_nf_conv _ _ _ _ _ ht hw) as htP ;
  pose proof (red_w_nf_conv _ _ _ _ _ ht' hw') as htP' ;
  pose proof (validity_conv_right _ _ _ _ _ htP) as hP ; apply type_inv in hP ;
  inversion hP ; subst ; clear hP ;
  pose proof (validity_conv_right _ _ _ _ _ htP') as hP' ; apply type_inv in hP' ;
  inversion hP' ; subst ; clear hP' ;
  pose proof (ihA ltac:(assumption) ltac:(assumption)) as hAA ;
  eapply conv_trans ; [ exact htP | ] ;
  eapply conv_trans ; [ | apply conv_sym ; exact htP' ] ;
  eapply conv_conv ; [ | apply conv_sym ; eassumption ] ;
  apply conv_former ; [ assumption | ] ;
  apply ihB ; [ assumption .. | ] ;
  eapply ty_conv_ext ; [ eassumption | apply conv_sym ; assumption ].

Lemma sound_pi_ty Γ l t t' i j A B A' B' T :
  Γ ⊢< l > t : T →
  Γ ⊢< l > t' : T →
  t ↘w Pi i j A B →
  t' ↘w Pi i j A' B' →
  (Γ ⊢< lsucc i > A : Sort i → Γ ⊢< lsucc i > A' : Sort i → Γ ⊢< lsucc i > A ≡ A' : Sort i) →
  (Γ ⊢< lsucc i > A : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B : Sort j → Γ ,, (i , A) ⊢< lsucc j > B' : Sort j →
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j) →
  Γ ⊢< l > t ≡ t' : T.
Proof.
  sound_ty_former conv_pi'.
Qed.

Lemma sound_sigma_ty Γ l t t' i j A B A' B' T :
  Γ ⊢< l > t : T →
  Γ ⊢< l > t' : T →
  t ↘w Sigma i j A B →
  t' ↘w Sigma i j A' B' →
  (Γ ⊢< lsucc i > A : Sort i → Γ ⊢< lsucc i > A' : Sort i → Γ ⊢< lsucc i > A ≡ A' : Sort i) →
  (Γ ⊢< lsucc i > A : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B : Sort j → Γ ,, (i , A) ⊢< lsucc j > B' : Sort j →
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j) →
  Γ ⊢< l > t ≡ t' : T.
Proof.
  sound_ty_former conv_sigma'.
Qed.

Lemma sound_whne Γ l t t' s s' T :
  Γ ⊢< l > t : T →
  Γ ⊢< l > t' : T →
  t ↘w s →
  t' ↘w s' →
  (Γ ⊢< l > s : T → Γ ⊢< l > s' : T → Γ ⊢< l > s ≡ s' : T) →
  Γ ⊢< l > t ≡ t' : T.
Proof.
  intros ht ht' hw hw' ih.
  pose proof (red_w_nf_conv _ _ _ _ _ ht hw) as hts.
  pose proof (red_w_nf_conv _ _ _ _ _ ht' hw') as hts'.
  eapply conv_trans. 1: exact hts.
  eapply conv_trans. 2: (apply conv_sym ; exact hts').
  apply ih. all: eapply validity_conv_right ; eassumption.
Qed.

(** η-expansion at Π-types and Σ-types *)

Lemma sound_eta_pi Γ l t t' i j A B T :
  Γ ⊢< l > t : T →
  Γ ⊢< l > t' : T →
  T ↘w Pi i j A B →
  (Γ ,, (i , A) ⊢< j > ebody i j A B t : B → Γ ,, (i , A) ⊢< j > ebody i j A B t' : B →
    Γ ,, (i , A) ⊢< j > ebody i j A B t ≡ ebody i j A B t' : B) →
  Γ ⊢< l > t ≡ t' : T.
Proof.
  intros ht ht' hT ih.
  pose proof (red_w_ty_conv _ _ _ _ _ ht hT) as hTP.
  destruct (pi_ty_inv _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hTP)) as (-> & hA & hB).
  assert (htP : Γ ⊢< lmax i j > t : Pi i j A B) by (eapply type_conv ; eassumption).
  assert (htP' : Γ ⊢< lmax i j > t' : Pi i j A B) by (eapply type_conv ; eassumption).
  eapply conv_conv. 2: (apply conv_sym ; eassumption).
  apply eta_pi_ext. 1,2: assumption.
  apply ih. all: apply ebody_typing ; assumption.
Qed.

Lemma sound_eta_sigma Γ l t t' i j A B T :
  Γ ⊢< l > t : T →
  Γ ⊢< l > t' : T →
  T ↘w Sigma i j A B →
  (Γ ⊢< i > pi1 i j A B t : A → Γ ⊢< i > pi1 i j A B t' : A →
    Γ ⊢< i > pi1 i j A B t ≡ pi1 i j A B t' : A) →
  (Γ ⊢< j > pi2 i j A B t : B <[ (pi1 i j A B t) .. ] →
    Γ ⊢< j > pi2 i j A B t' : B <[ (pi1 i j A B t) .. ] →
    Γ ⊢< j > pi2 i j A B t ≡ pi2 i j A B t' : B <[ (pi1 i j A B t) .. ]) →
  Γ ⊢< l > t ≡ t' : T.
Proof.
  intros ht ht' hT ih1 ih2.
  pose proof (red_w_ty_conv _ _ _ _ _ ht hT) as hTS.
  destruct (sigma_ty_inv _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hTS)) as (-> & hA & hB).
  assert (htS : Γ ⊢< lmax i j > t : Sigma i j A B) by (eapply type_conv ; eassumption).
  assert (htS' : Γ ⊢< lmax i j > t' : Sigma i j A B) by (eapply type_conv ; eassumption).
  assert (e1 : Γ ⊢< i > pi1 i j A B t ≡ pi1 i j A B t' : A).
  { apply ih1. all: econstructor. all: eassumption. }
  eapply conv_conv. 2: (apply conv_sym ; eassumption).
  apply eta_sigma_ext. 1-3: assumption.
  apply ih2.
  - econstructor. all: eassumption.
  - eapply type_conv. 1: (econstructor ; eassumption).
    eapply conv_subst1. 1: (apply conv_refl ; eassumption). apply conv_sym. assumption.
Qed.

(** Abstractions and pairs, compared to abstractions and pairs or to whnes. [lam_body i j
  A B w m]: [m] is the term compared to the body of an abstraction whose annotations are
  [A] and [B]: the body of [w] if it is an abstraction, and the η-expansion of [w] along
  [A] and [B] if it is a whne. Similarly for [pair_body] and the components of a pair. *)

Inductive lam_body i j A B : term → term → Prop :=
| lam_body_lam i' j' A' B' m : lam_body i j A B (lam i' j' A' B' m) m
| lam_body_ne s : whne s → lam_body i j A B s (ebody i j A B s).

Inductive pair_body i j A B : term → term → term → Prop :=
| pair_body_pair i' j' A' B' m1 m2 : pair_body i j A B (pair i' j' A' B' m1 m2) m1 m2
| pair_body_ne s : whne s → pair_body i j A B s (pi1 i j A B s) (pi2 i j A B s).

Lemma lam_body_conv Γ i j A B A0 B0 t w m :
  Γ ⊢< lmax i j > t : Pi i j A0 B0 →
  t ↘w w →
  lam_body i j A B w m →
  Γ ⊢< lsucc i > A0 ≡ A : Sort i →
  Γ ,, (i , A0) ⊢< lsucc j > B0 ≡ B : Sort j →
  Γ ,, (i , A0) ⊢< j > ebody i j A0 B0 t ≡ m : B0.
Proof.
  intros ht hw hb hAA hBB. destruct hb.
  - eapply ebody_whnf_lam. all: eassumption.
  - pose proof (red_w_nf_conv _ _ _ _ _ ht hw) as hts.
    eapply conv_trans. 1: (eapply ebody_conv ; exact hts).
    eapply ebody_conv_annot. 1,2: assumption.
    apply conv_refl. eapply validity_conv_right. exact hts.
Qed.

Lemma pair_body_conv Γ i j A B A0 B0 t w m1 m2 :
  Γ ⊢< lmax i j > t : Sigma i j A0 B0 →
  t ↘w w →
  pair_body i j A B w m1 m2 →
  Γ ⊢< lsucc i > A0 ≡ A : Sort i →
  Γ ,, (i , A0) ⊢< lsucc j > B0 ≡ B : Sort j →
  Γ ⊢< i > pi1 i j A0 B0 t ≡ m1 : A0 ∧
  Γ ⊢< j > pi2 i j A0 B0 t ≡ m2 : B0 <[ (pi1 i j A0 B0 t) .. ].
Proof.
  intros ht hw hb hAA hBB. destruct hb.
  - eapply pi1_whnf_pair. all: eassumption.
  - pose proof (red_w_nf_conv _ _ _ _ _ ht hw) as hts. split.
    + eapply pi1_conv. all: eassumption.
    + eapply pi2_conv. all: eassumption.
Qed.

Lemma sound_lam Γ l t t' w w' i j A B m0 m m' T :
  Γ ⊢< l > t : T →
  Γ ⊢< l > t' : T →
  t ↘w w →
  t' ↘w w' →
  w = lam i j A B m0 ∨ w' = lam i j A B m0 →
  lam_body i j A B w m →
  lam_body i j A B w' m' →
  (∀ A0 B0, T ↘w Pi i j A0 B0 → Γ ⊢< lsucc i > A0 : Sort i →
    Γ ,, (i , A0) ⊢< j > m : B0 → Γ ,, (i , A0) ⊢< j > m' : B0 →
    Γ ,, (i , A0) ⊢< j > m ≡ m' : B0) →
  Γ ⊢< l > t ≡ t' : T.
Proof.
  intros ht ht' hw hw' hann hb hb' ih.
  assert (hT : l = lmax i j ∧ ∃ A0 B0, T ↘w Pi i j A0 B0).
  { destruct hann as [-> | ->].
    - eapply lam_type. eapply red_w_typing. 1: exact ht. exact hw.
    - eapply lam_type. eapply red_w_typing. 1: exact ht'. exact hw'. }
  destruct hT as (-> & A0 & B0 & hT).
  pose proof (red_w_ty_conv _ _ _ _ _ ht hT) as hTP.
  destruct (pi_ty_inv _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hTP)) as (_ & hA0 & _).
  assert (htP : Γ ⊢< lmax i j > t : Pi i j A0 B0) by (eapply type_conv ; eassumption).
  assert (htP' : Γ ⊢< lmax i j > t' : Pi i j A0 B0) by (eapply type_conv ; eassumption).
  assert (hann' : Γ ⊢< lsucc i > A0 ≡ A : Sort i ∧ Γ ,, (i , A0) ⊢< lsucc j > B0 ≡ B : Sort j).
  { destruct hann as [-> | ->].
    - destruct (lam_pi_inv _ _ _ _ _ _ _ _ _ _ (red_w_typing _ _ _ _ _ htP hw))
        as (_ & _ & hAA & hBB & _). auto.
    - destruct (lam_pi_inv _ _ _ _ _ _ _ _ _ _ (red_w_typing _ _ _ _ _ htP' hw'))
        as (_ & _ & hAA & hBB & _). auto. }
  destruct hann' as (hAA & hBB).
  pose proof (lam_body_conv _ _ _ _ _ _ _ _ _ _ htP hw hb hAA hBB) as hm.
  pose proof (lam_body_conv _ _ _ _ _ _ _ _ _ _ htP' hw' hb' hAA hBB) as hm'.
  eapply conv_conv. 2: (apply conv_sym ; eassumption).
  apply eta_pi_ext. 1,2: assumption.
  eapply conv_trans. 1: exact hm.
  eapply conv_trans. 2: (apply conv_sym ; exact hm').
  apply ih. 1,2: assumption.
  all: eapply validity_conv_right ; eassumption.
Qed.

Lemma sound_pair Γ l t t' w w' i j A B m01 m02 m1 m2 m1' m2' T :
  Γ ⊢< l > t : T →
  Γ ⊢< l > t' : T →
  t ↘w w →
  t' ↘w w' →
  w = pair i j A B m01 m02 ∨ w' = pair i j A B m01 m02 →
  pair_body i j A B w m1 m2 →
  pair_body i j A B w' m1' m2' →
  (∀ A0 B0, T ↘w Sigma i j A0 B0 → Γ ⊢< lsucc i > A0 : Sort i →
    (Γ ⊢< i > m1 : A0 → Γ ⊢< i > m1' : A0 → Γ ⊢< i > m1 ≡ m1' : A0) ∧
    (Γ ⊢< j > m2 : B0 <[ (pi1 i j A B t) .. ] → Γ ⊢< j > m2' : B0 <[ (pi1 i j A B t) .. ] →
      Γ ⊢< j > m2 ≡ m2' : B0 <[ (pi1 i j A B t) .. ])) →
  Γ ⊢< l > t ≡ t' : T.
Proof.
  intros ht ht' hw hw' hann hb hb' ih.
  assert (hT : l = lmax i j ∧ ∃ A0 B0, T ↘w Sigma i j A0 B0).
  { destruct hann as [-> | ->].
    - eapply pair_type. eapply red_w_typing. 1: exact ht. exact hw.
    - eapply pair_type. eapply red_w_typing. 1: exact ht'. exact hw'. }
  destruct hT as (-> & A0 & B0 & hT).
  pose proof (red_w_ty_conv _ _ _ _ _ ht hT) as hTS.
  destruct (sigma_ty_inv _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hTS)) as (_ & hA0 & hB0).
  assert (htS : Γ ⊢< lmax i j > t : Sigma i j A0 B0) by (eapply type_conv ; eassumption).
  assert (htS' : Γ ⊢< lmax i j > t' : Sigma i j A0 B0) by (eapply type_conv ; eassumption).
  assert (hann' : Γ ⊢< lsucc i > A0 ≡ A : Sort i ∧ Γ ,, (i , A0) ⊢< lsucc j > B0 ≡ B : Sort j).
  { destruct hann as [-> | ->].
    - destruct (pair_sigma_inv _ _ _ _ _ _ _ _ _ _ _ (red_w_typing _ _ _ _ _ htS hw))
        as (_ & _ & hAA & hBB & _). auto.
    - destruct (pair_sigma_inv _ _ _ _ _ _ _ _ _ _ _ (red_w_typing _ _ _ _ _ htS' hw'))
        as (_ & _ & hAA & hBB & _). auto. }
  destruct hann' as (hAA & hBB).
  pose proof (pi1_annot _ _ _ _ _ _ _ _ hAA hBB htS) as hX.
  destruct (pair_body_conv _ _ _ _ _ _ _ _ _ _ _ htS hw hb hAA hBB) as (hm1 & hm2).
  destruct (pair_body_conv _ _ _ _ _ _ _ _ _ _ _ htS' hw' hb' hAA hBB) as (hm1' & hm2').
  destruct (ih A0 B0 hT hA0) as (ih1 & ih2).
  assert (e1 : Γ ⊢< i > m1 ≡ m1' : A0).
  { apply ih1. all: eapply validity_conv_right ; eassumption. }
  assert (e11 : Γ ⊢< i > pi1 i j A0 B0 t ≡ pi1 i j A0 B0 t' : A0).
  { eapply conv_trans. 1: exact hm1. eapply conv_trans. 1: exact e1. apply conv_sym. exact hm1'. }
  assert (hBt : Γ ⊢< lsucc j > B0 <[ (pi1 i j A0 B0 t') .. ] ≡ B0 <[ (pi1 i j A0 B0 t) .. ] : Sort j).
  { eapply conv_subst1. 1: (apply conv_refl ; exact hB0). apply conv_sym. exact e11. }
  eapply conv_conv. 2: (apply conv_sym ; eassumption).
  apply eta_sigma_ext. 1-3: assumption.
  eapply conv_trans. 1: exact hm2.
  eapply conv_trans. 2: (apply conv_sym ; eapply conv_conv ; [ exact hm2' | exact hBt ]).
  eapply conv_conv. 2: exact hX.
  apply ih2.
  - eapply type_conv. 1: (eapply validity_conv_right ; exact hm2). apply conv_sym. exact hX.
  - eapply type_conv. 2: (apply conv_sym ; exact hX).
    eapply validity_conv_right. eapply conv_conv. 1: exact hm2'. exact hBt.
Qed.

End TypeFirst.

(** The cases of the soundness proofs closed by the lemmas above without induction
  hypotheses *)
Ltac sound_leaf :=
  intros ;
  first [ eapply sound_whnf_eq ; eassumption
        | eapply sound_star ; eassumption
        | apply conv_sym ; eapply sound_star ; eassumption
        | eapply sound_unit_ty ; eassumption ].

Section TypeFirstChecker.

Context `{HI : Injectivity}.

(** ** Soundness (Section 8)

  On well-typed terms, the checker only accepts convertible terms, and the type that it
  synthesises for a whne is one of its types. *)

Lemma tf_sound_gen :
  (∀ Γ t t' T, Γ ⊢ t ≈ t' : T → ∀ l, Γ ⊢< l > t : T → Γ ⊢< l > t' : T →
    Γ ⊢< l > t ≡ t' : T) ∧
  (∀ Γ S S' U, Γ ⊢ S ≈ne S' : U → ∀ l T0 l' T0', Γ ⊢< l > S : T0 → Γ ⊢< l' > S' : T0' →
    Γ ⊢< lsucc l > U ≡ T0 : Sort l ∧ Γ ⊢< l > S ≡ S' : T0).
Proof.
  apply tf_mutind.
  all: try solve [ sound_leaf ].
  - (* Π *)
    intros Γ T i j A B t t' hT h ih l ht ht'.
    eapply sound_eta_pi. 1-3: eassumption. intros. apply ih. all: assumption.
  - (* Σ *)
    intros Γ T i j A B t t' hT h1 ih1 h2 ih2 l ht ht'.
    eapply sound_eta_sigma. 1-3: eassumption.
    all: intros ; first [ apply ih1 | apply ih2 ]. all: assumption.
  - (* successor *)
    intros Γ T t t' m m' hT hw hw' h ih l ht ht'.
    eapply sound_succ. 1-4: eassumption. intros. apply ih. all: assumption.
  - (* Π type *)
    intros Γ T k t t' i j A B A' B' hT hw hw' hA ihA hB ihB l ht ht'.
    eapply sound_pi_ty. 1-4: eassumption.
    all: intros ; first [ apply ihA | apply ihB ]. all: assumption.
  - (* Σ type *)
    intros Γ T k t t' i j A B A' B' hT hw hw' hA ihA hB ihB l ht ht'.
    eapply sound_sigma_ty. 1-4: eassumption.
    all: intros ; first [ apply ihA | apply ihB ]. all: assumption.
  - (* neutral *)
    intros Γ T C t t' s s' U hT hC hw hw' h ih l ht ht'.
    eapply sound_whne. 1-4: eassumption.
    intros hs hs'. apply (ih l T l T hs hs').
  - (* variable *)
    intros Γ x k A hx l T0 l' T0' hS hS'.
    pose proof hS as hS0. apply type_inv in hS0. inversion hS0. subst.
    destruct (var_unique _ _ _ _ _ _ hx var_in_ctx) as [-> ->].
    split.
    + apply conv_sym. assumption.
    + apply conv_refl. assumption.
  - (* application *)
    intros Γ i j A B i' j' A' B' i'' j'' A'' B'' m m' q q' U hm ihm hU hq ihq l T0 l' T0' hS hS'.
    apply type_inv in hS. inversion hS. subst. clear hS.
    apply type_inv in hS'. inversion hS'. subst. clear hS'.
    destruct (ihm _ _ _ _ t_Wt t_Wt0) as (hUT & hmm').
    pose proof (red_w_ty_conv _ _ _ _ _ (validity_conv_left _ _ _ _ _ (conv_conv _ _ _ _ _ _ hmm' (conv_sym _ _ _ _ _ hUT))) hU) as hUP.
    destruct (pi_inj _ _ _ _ _ _ _ _ _ _ (conv_trans _ _ _ _ _ _ (conv_sym _ _ _ _ _ hUP) hUT))
      as (<- & <- & hAA & hBB).
    destruct (type_sort_unique _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hmm') t_Wt0) as (hPP & _).
    destruct (pi_inj _ _ _ _ _ _ _ _ _ _ hPP) as (<- & <- & hAA' & hBB').
    assert (hqq : Γ ⊢< i > q ≡ q' : A').
    { eapply conv_conv. 2: exact hAA. apply ihq.
      - eapply type_conv. 1: eassumption. apply conv_sym. assumption.
      - eapply type_conv. 1: eassumption. apply conv_sym. eapply conv_trans. 1: eassumption. assumption. }
    split.
    + eapply conv_trans. 2: (apply conv_sym ; eassumption).
      eapply conv_subst1. 1: eassumption. apply conv_refl.
      eapply type_conv. 1: eassumption. apply conv_sym. assumption.
    + eapply conv_conv. 2: (apply conv_sym ; eassumption).
      econstructor. all: eassumption.
  - (* first projection *)
    intros Γ i j A B i' j' A' B' i'' j'' A'' B'' m m' U hm ihm hU l T0 l' T0' hS hS'.
    apply type_inv in hS. inversion hS. subst. clear hS.
    apply type_inv in hS'. inversion hS'. subst. clear hS'.
    destruct (ihm _ _ _ _ t_Wt t_Wt0) as (hUT & hmm').
    pose proof (red_w_ty_conv _ _ _ _ _ (validity_conv_left _ _ _ _ _ (conv_conv _ _ _ _ _ _ hmm' (conv_sym _ _ _ _ _ hUT))) hU) as hUP.
    destruct (sigma_inj _ _ _ _ _ _ _ _ _ _ (conv_trans _ _ _ _ _ _ (conv_sym _ _ _ _ _ hUP) hUT))
      as (<- & <- & hAA & hBB).
    destruct (type_sort_unique _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hmm') t_Wt0) as (hPP & _).
    destruct (sigma_inj _ _ _ _ _ _ _ _ _ _ hPP) as (<- & <- & hAA' & hBB').
    split.
    + eapply conv_trans. 2: (apply conv_sym ; eassumption). assumption.
    + eapply conv_conv. 2: (apply conv_sym ; eassumption).
      econstructor. all: eassumption.
  - (* second projection *)
    intros Γ i j A B i' j' A' B' i'' j'' A'' B'' m m' U hm ihm hU l T0 l' T0' hS hS'.
    apply type_inv in hS. inversion hS. subst. clear hS.
    apply type_inv in hS'. inversion hS'. subst. clear hS'.
    destruct (ihm _ _ _ _ t_Wt t_Wt0) as (hUT & hmm').
    pose proof (red_w_ty_conv _ _ _ _ _ (validity_conv_left _ _ _ _ _ (conv_conv _ _ _ _ _ _ hmm' (conv_sym _ _ _ _ _ hUT))) hU) as hUP.
    destruct (sigma_inj _ _ _ _ _ _ _ _ _ _ (conv_trans _ _ _ _ _ _ (conv_sym _ _ _ _ _ hUP) hUT))
      as (<- & <- & hAA & hBB).
    destruct (type_sort_unique _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hmm') t_Wt0) as (hPP & _).
    destruct (sigma_inj _ _ _ _ _ _ _ _ _ _ hPP) as (<- & <- & hAA' & hBB').
    assert (hA : Γ ⊢< lsucc i > A : Sort i) by (eapply validity_conv_left ; eassumption).
    split.
    + eapply conv_trans. 2: (apply conv_sym ; eassumption).
      eapply conv_subst1. 1: eassumption.
      econstructor. 1: assumption.
      * assumption.
      * assumption.
      * apply conv_refl. eapply type_conv. 1: exact t_Wt.
        apply conv_sym. apply conv_sigma'. all: assumption.
    + eapply conv_conv. 2: (apply conv_sym ; eassumption).
      econstructor. all: eassumption.
  - (* recursor *)
    intros Γ k P P' m m' a a' b b' U hm ihm hU hP ihP ha iha hb ihb l T0 l' T0' hS hS'.
    apply type_inv in hS. inversion hS. subst. clear hS.
    apply type_inv in hS'. inversion hS'. subst. clear hS'.
    destruct (ihm _ _ _ _ t_Wt t_Wt0) as (_ & hmm').
    pose proof (ihP _ P_Wt P_Wt0) as hPP.
    assert (hΓ : ⊢ Γ) by (eapply validity_ty_ctx ; eassumption).
    split.
    + apply conv_sym. assumption.
    + eapply conv_conv. 2: (apply conv_sym ; eassumption).
      econstructor. 1-3: assumption.
      * apply iha. 1: assumption.
        eapply type_conv. 1: eassumption.
        eapply conv_subst1. 1: (apply conv_sym ; eassumption). apply conv_refl. constructor. assumption.
      * apply ihb. 1: assumption.
        eapply ty_conv_ext. 2: (apply conv_sym ; exact hPP).
        eapply type_conv. 1: exact b_Wt0. apply conv_psucc. apply conv_sym. assumption.
Qed.

(** Soundness of the type-first checker (Section 8) *)
Theorem tf_sound Γ l t t' T :
  Γ ⊢< l > t : T →
  Γ ⊢< l > t' : T →
  Γ ⊢ t ≈ t' : T →
  Γ ⊢< l > t ≡ t' : T.
Proof.
  intros ht ht' h. eapply (proj1 tf_sound_gen). all: eassumption.
Qed.

(** ** Completeness (Theorem 8.2)

  By induction on the run of the algorithm on the left term, with the statements (P)
  and (Q) of the proof. *)

Lemma tf_complete_gen :
  (∀ Γ t v T, Γ ⊢ t ↘nf v : T → ∀ l t', Γ ⊢< l > t ≡ t' : T → Γ ⊢ t ≈ t' : T) ∧
  (∀ Γ t v C, Γ ⊢ t ↘nfw v : C → ∀ l T t', T ↘w C → Γ ⊢< l > t ≡ t' : T →
    Γ ⊢ t ≈ t' : T) ∧
  (∀ Γ S n U, Γ ⊢ S ↘ne n : U → ∀ l T0 S', Γ ⊢< l > S : T0 → Γ ⊢ S ∼ne S' →
    Γ ⊢ S ≈ne S' : U) ∧
  (∀ Γ S n C, Γ ⊢ S ↘new n : C → ∀ l T0 S', Γ ⊢< l > S : T0 → Γ ⊢ S ∼ne S' →
    ∃ U, Γ ⊢ S ≈ne S' : U ∧ U ↘w C).
Proof.
  apply algo_mutind.
  - (* whnf of the type *)
    intros Γ t v T C hT hw ih l t' h. eapply ih. all: eassumption.
  - (* Π *)
    intros Γ i j A B t v h ih l T t' hT htt'.
    pose proof (red_w_ty_conv _ _ _ _ _ (validity_conv_left _ _ _ _ _ htt') hT) as hTC.
    assert (hPi : Γ ⊢< lsucc l > Pi i j A B : Sort l) by (eapply validity_conv_right ; eassumption).
    destruct (pi_ty_inv _ _ _ _ _ _ hPi) as (-> & hA & hB).
    eapply tf_pi. 1: eassumption.
    eapply ih. apply ebody_conv. eapply conv_conv. all: eassumption.
  - (* unit *)
    intros Γ k t hon l T t' hT htt'. eapply tf_unit. all: eassumption.
  - (* Σ *)
    intros Γ i j A B t v1 v2 h1 ih1 h2 ih2 l T t' hT htt'.
    pose proof (red_w_ty_conv _ _ _ _ _ (validity_conv_left _ _ _ _ _ htt') hT) as hTC.
    assert (hSig : Γ ⊢< lsucc l > Sigma i j A B : Sort l) by (eapply validity_conv_right ; eassumption).
    destruct (sigma_ty_inv _ _ _ _ _ _ hSig) as (-> & hA & hB).
    assert (htt'' : Γ ⊢< lmax i j > t ≡ t' : Sigma i j A B) by (eapply conv_conv ; eassumption).
    eapply tf_sigma. 1: eassumption.
    + eapply ih1. econstructor. all: (try apply conv_refl) ; eassumption.
    + eapply ih2. econstructor. all: (try apply conv_refl) ; eassumption.
  - (* zero *)
    intros Γ t hw l T t' hT htt'.
    pose proof (red_w_ty_conv _ _ _ _ _ (validity_conv_left _ _ _ _ _ htt') hT) as hTC.
    assert (htt'' : Γ ⊢< l > t ≡ t' : Nat) by (eapply conv_conv ; eassumption).
    pose proof (lvl_nat _ _ _ (validity_conv_left _ _ _ _ _ htt'')). subst.
    eapply tf_zero. 1,2: eassumption.
    eapply zero_whnf. eapply conv_trans. 1: (apply conv_sym ; eassumption).
    eapply red_w_nf_conv. 2: eassumption. eapply validity_conv_left. eassumption.
  - (* successor *)
    intros Γ t m v hw h ih l T t' hT htt'.
    pose proof (red_w_ty_conv _ _ _ _ _ (validity_conv_left _ _ _ _ _ htt') hT) as hTC.
    assert (htt'' : Γ ⊢< l > t ≡ t' : Nat) by (eapply conv_conv ; eassumption).
    pose proof (lvl_nat _ _ _ (validity_conv_left _ _ _ _ _ htt'')). subst.
    destruct (succ_whnf Γ t' m) as (m' & hw' & hm').
    { eapply conv_trans. 1: (apply conv_sym ; eassumption).
      eapply red_w_nf_conv. 2: eassumption. eapply validity_conv_left. eassumption. }
    eapply tf_succ. 1-3: eassumption.
    eapply ih. apply conv_sym. eassumption.
  - (* universe *)
    intros Γ k t k' hw l T t' hT htt'.
    pose proof (red_w_ty_conv _ _ _ _ _ (validity_conv_left _ _ _ _ _ htt') hT) as hTC.
    assert (htt'' : Γ ⊢< l > t ≡ t' : Sort k) by (eapply conv_conv ; eassumption).
    pose proof (lvl_sort _ _ _ _ (validity_conv_left _ _ _ _ _ htt'')). subst.
    eapply tf_sort. 1,2: eassumption.
    eapply whnf_sort. eapply conv_trans. 1: (apply conv_sym ; eassumption).
    eapply red_w_nf_conv. 2: eassumption. eapply validity_conv_left. eassumption.
  - (* unit type *)
    intros Γ k t k' hon hw l T t' hT htt'.
    pose proof (red_w_ty_conv _ _ _ _ _ (validity_conv_left _ _ _ _ _ htt') hT) as hTC.
    assert (htt'' : Γ ⊢< l > t ≡ t' : Sort k) by (eapply conv_conv ; eassumption).
    pose proof (lvl_sort _ _ _ _ (validity_conv_left _ _ _ _ _ htt'')). subst.
    eapply tf_unit_ty. 1-3: eassumption.
    eapply whnf_unit. eapply conv_trans. 1: (apply conv_sym ; eassumption).
    eapply red_w_nf_conv. 2: eassumption. eapply validity_conv_left. eassumption.
  - (* natural numbers *)
    intros Γ k t hw l T t' hT htt'.
    pose proof (red_w_ty_conv _ _ _ _ _ (validity_conv_left _ _ _ _ _ htt') hT) as hTC.
    assert (htt'' : Γ ⊢< l > t ≡ t' : Sort k) by (eapply conv_conv ; eassumption).
    pose proof (lvl_sort _ _ _ _ (validity_conv_left _ _ _ _ _ htt'')). subst.
    eapply tf_nat. 1,2: eassumption.
    eapply whnf_nat. eapply conv_trans. 1: (apply conv_sym ; eassumption).
    eapply red_w_nf_conv. 2: eassumption. eapply validity_conv_left. eassumption.
  - (* Π type *)
    intros Γ k t i j A B vA vB hw hA ihA hB ihB l T t' hT htt'.
    pose proof (red_w_ty_conv _ _ _ _ _ (validity_conv_left _ _ _ _ _ htt') hT) as hTC.
    assert (htt'' : Γ ⊢< l > t ≡ t' : Sort k) by (eapply conv_conv ; eassumption).
    pose proof (lvl_sort _ _ _ _ (validity_conv_left _ _ _ _ _ htt'')). subst.
    destruct (whnf_pi Γ k t' i j A B) as (A' & B' & hw' & hAA & hBB).
    { eapply conv_trans. 1: (apply conv_sym ; eassumption).
      eapply red_w_nf_conv. 2: eassumption. eapply validity_conv_left. eassumption. }
    eapply tf_pi_ty. 1-3: eassumption.
    + eapply ihA. apply conv_sym. eassumption.
    + eapply ihB. apply conv_sym. eapply conv_conv_ext. 1: eassumption. assumption.
  - (* Σ type *)
    intros Γ k t i j A B vA vB hw hA ihA hB ihB l T t' hT htt'.
    pose proof (red_w_ty_conv _ _ _ _ _ (validity_conv_left _ _ _ _ _ htt') hT) as hTC.
    assert (htt'' : Γ ⊢< l > t ≡ t' : Sort k) by (eapply conv_conv ; eassumption).
    pose proof (lvl_sort _ _ _ _ (validity_conv_left _ _ _ _ _ htt'')). subst.
    destruct (whnf_sigma Γ k t' i j A B) as (A' & B' & hw' & hAA & hBB).
    { eapply conv_trans. 1: (apply conv_sym ; eassumption).
      eapply red_w_nf_conv. 2: eassumption. eapply validity_conv_left. eassumption. }
    eapply tf_sigma_ty. 1-3: eassumption.
    + eapply ihA. apply conv_sym. eassumption.
    + eapply ihB. apply conv_sym. eapply conv_conv_ext. 1: eassumption. assumption.
  - (* neutral *)
    intros Γ t s n C U hC hw hs ih l T t' hT htt'.
    pose proof (red_w_ty_conv _ _ _ _ _ (validity_conv_left _ _ _ _ _ htt') hT) as hTC.
    assert (htt'' : Γ ⊢< l > t ≡ t' : C) by (eapply conv_conv ; eassumption).
    assert (hts : Γ ⊢< l > t ≡ s : C).
    { eapply red_w_nf_conv. 2: eassumption. eapply validity_conv_left. eassumption. }
    assert (hnn : ∀ h, ¬ neg Γ C h).
    { eapply pos_or_whne_nonneg. 2: eassumption. apply conv_refl.
      eapply validity_conv_right. eassumption. }
    destruct (key_lemma Γ l C t' s hnn (proj2 hw)) as (s' & hw' & _).
    { eapply conv_trans. 1: (apply conv_sym ; eassumption). assumption. }
    assert (hss' : Γ ⊢< l > s ≡ s' : C).
    { eapply conv_trans. 1: (apply conv_sym ; eassumption).
      eapply conv_trans. 1: exact htt''.
      eapply red_w_nf_conv. 2: exact hw'. eapply validity_conv_right. exact htt''. }
    pose proof (proj1 (proj2 (proj2 algo_ne_whne)) _ _ _ _ hs) as hsne.
    eapply tf_whne. 1-4: eassumption.
    eapply ih. 1: (eapply validity_conv_left ; eassumption).
    apply head_cmp_whne_cmp. 1: assumption.
    apply whnf_injectivity in hss'. 1: assumption. 1: assumption.
    + exact (proj2 hw).
    + exact (proj2 hw').
  - (* variable *)
    intros Γ x k A hx l T0 S' hS h.
    inversion h. subst. eapply tf_var. eassumption.
  - (* application *)
    intros Γ i j A B i' j' A' B' m q n v hm ihm hq ihq l T0 S' hS h.
    inversion h as [| ? ? ? ? ? ? A2 B2 m' q' cA cB cm cq | | | ]. subst.
    apply type_inv in hS. inversion hS. subst. clear hS.
    destruct (ihm _ _ _ t_Wt cm) as (U & hmU & hUw).
    inversion hm as [? ? ? U0 ? hm0 hU0]. subst.
    pose proof (algo_ne_retype _ _ _ _ _ _ hm0 t_Wt) as hU0P.
    pose proof (red_w_nf_conv _ _ _ _ _ (validity_conv_left _ _ _ _ _ hU0P) hU0) as hU0P'.
    destruct (pi_inj _ _ _ _ _ _ _ _ _ _ (conv_trans _ _ _ _ _ _ (conv_sym _ _ _ _ _ hU0P') hU0P))
      as (<- & <- & hAA & hBB).
    eapply tf_app. 1,2: eassumption.
    eapply ihq. eapply conv_conv. 1: eassumption. apply conv_sym. assumption.
  - (* first projection *)
    intros Γ i j A B i' j' A' B' m n hm ihm l T0 S' hS h.
    inversion h as [| | ? ? ? ? ? A2 B2 m' cA cB cm | | ]. subst.
    apply type_inv in hS. inversion hS. subst. clear hS.
    destruct (ihm _ _ _ t_Wt cm) as (U & hmU & hUw).
    eapply tf_pi1. all: eassumption.
  - (* second projection *)
    intros Γ i j A B i' j' A' B' m n hm ihm l T0 S' hS h.
    inversion h as [| | | ? ? ? ? ? A2 B2 m' cA cB cm | ]. subst.
    apply type_inv in hS. inversion hS. subst. clear hS.
    destruct (ihm _ _ _ t_Wt cm) as (U & hmU & hUw).
    eapply tf_pi2. all: eassumption.
  - (* recursor *)
    intros Γ k P m a b n V v1 v2 hm ihm hP ihP ha iha hb ihb l T0 S' hS h.
    inversion h as [| | | | ? ? ? ? ? P' m' a' b' cP cm ca cb]. subst.
    apply type_inv in hS. inversion hS. subst. clear hS.
    destruct (ihm _ _ _ t_Wt cm) as (U & hmU & hUw).
    eapply tf_rec. 1,2: eassumption.
    + eapply ihP. eassumption.
    + eapply iha. eassumption.
    + eapply ihb. eassumption.
  - (* whnf of the synthesised type *)
    intros Γ m n T C hm ihm hT l T0 m' hS h.
    exists T. split. 2: assumption. eapply ihm. all: eassumption.
Qed.

(** Theorem 8.2: completeness of the type-first checker: it accepts convertible terms
  when the left one is reduction-free normalisable. *)
Theorem tf_complete Γ l t t' T :
  rfn Γ l t T →
  Γ ⊢< l > t ≡ t' : T →
  Γ ⊢ t ≈ t' : T.
Proof.
  intros (u & hu & htu) h.
  destruct (algo_complete _ _ _ _ _ htu hu) as (v & hv & _).
  eapply (proj1 tf_complete_gen). all: eassumption.
Qed.

End TypeFirstChecker.

End Make.
