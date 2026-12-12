(** * The type-first checker (Section 8.1, Definition 8.1, Figure 4)

  The type-first checker, its soundness (Section 8), and its completeness (Theorem 8.2),
  proved as the completeness of the algorithm (Theorem 4.7). *)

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

  As for the completeness of the algorithm (Theorem 4.7), by induction on the size of a
  long normal form [u] of the terms compared, with the statements (P) and (Q) of the
  proof of Theorem 8.2. *)

(** The η-expansion of a term convertible to an abstraction, and the projections of a
  term convertible to a pair *)

Lemma ebody_conv_lam Γ i j A B A0 B0 x v :
  Γ ⊢< lmax i j > x ≡ lam i j A0 B0 v : Pi i j A B →
  Γ ,, (i , A) ⊢< j > ebody i j A B x ≡ v : B.
Proof.
  intros hx. pose proof (ebody_conv _ _ _ _ _ _ _ hx) as hb.
  eapply conv_trans. 1: exact hb. eapply red_w_conv.
  - eapply validity_conv_right. exact hb.
  - apply ebody_lam.
Qed.

Lemma pi1_conv_pair Γ i j A B A0 B0 a b x :
  Γ ⊢< lmax i j > x ≡ pair i j A0 B0 a b : Sigma i j A B →
  Γ ⊢< i > pi1 i j A B x ≡ a : A.
Proof.
  intros hx.
  destruct (sigma_ty_inv _ _ _ _ _ _ (validity_ty_ty _ _ _ _ (validity_conv_left _ _ _ _ _ hx)))
    as (_ & hA & hB).
  assert (h : Γ ⊢< i > pi1 i j A B x ≡ pi1 i j A B (pair i j A0 B0 a b) : A).
  { econstructor. 1: exact hA. 1,2: apply conv_refl ; assumption. exact hx. }
  eapply conv_trans. 1: exact h.
  eapply red_w_conv. 2: constructor. eapply validity_conv_right. exact h.
Qed.

Lemma pi2_conv_pair Γ i j A B A0 B0 a b x y :
  Γ ⊢< lmax i j > x ≡ pair i j A0 B0 a b : Sigma i j A B →
  Γ ⊢< lmax i j > y ≡ pair i j A0 B0 a b : Sigma i j A B →
  Γ ⊢< j > pi2 i j A B x ≡ b : B <[ (pi1 i j A B y) .. ].
Proof.
  intros hx hy.
  destruct (sigma_ty_inv _ _ _ _ _ _ (validity_ty_ty _ _ _ _ (validity_conv_left _ _ _ _ _ hx)))
    as (_ & hA & hB).
  assert (h : Γ ⊢< j > pi2 i j A B x ≡ pi2 i j A B (pair i j A0 B0 a b) : B <[ (pi1 i j A B x) .. ]).
  { econstructor. 1: exact hA. 1,2: apply conv_refl ; assumption. exact hx. }
  eapply conv_conv.
  - eapply conv_trans. 1: exact h.
    eapply red_w_conv. 2: constructor. eapply validity_conv_right. exact h.
  - eapply conv_subst1. 1: (apply conv_refl ; exact hB).
    apply pi1_conv. 1,2: apply conv_refl ; assumption.
    eapply conv_trans. 1: exact hx. apply conv_sym. exact hy.
Qed.

(** Statement (P) of the proof *)
Definition tf_compl u := ∀ Γ l T t t',
  Γ ⊢nf< l > u : T →
  Γ ⊢< l > t ≡ u : T →
  Γ ⊢< l > t' ≡ u : T →
  Γ ⊢ t ≈ t' : T.

(** Statement (Q) of the proof, assuming (P) for smaller terms *)
Lemma tf_complete_ne :
  ∀ Γ l n T, Γ ⊢ne< l > n : T →
  (∀ u, size u < size n → tf_compl u) →
  ∀ m m', Γ ⊢ m ∼ne n → Γ ⊢ m' ∼ne n →
  ∃ U, Γ ⊢ m ≈ne m' : U ∧ Γ ⊢< lsucc l > U ≡ T : Sort l.
Proof.
  induction 1 as [ Γ x l A hΓ hx | Γ i j A0 B0 n1 v1 hA0 hB0 hn1 ihn hv1
    | Γ i j A0 B0 n1 hA0 hB0 hn1 ihn | Γ i j A0 B0 n1 hA0 hB0 hn1 ihn
    | Γ k P0 n1 v1 v2 hP0 hn1 ihn hv1 hv2 | Γ l n T T' hn ihn hTT' ].
  all: intros hsz m m' hmn hmn'.
  - (* variable *)
    inversion hmn. inversion hmn'. subst.
    exists A. split. 1: (eapply tf_var ; eassumption).
    apply conv_refl. eapply validity_ty_ty. econstructor. all: eassumption.
  - (* application *)
    inversion hmn as [| ? ? Am Bm m1 q ? ? ? ? cAm cBm cm1 cq | | | ]. subst.
    inversion hmn' as [| ? ? Am' Bm' m1' q' ? ? ? ? cAm' cBm' cm1' cq' | | | ]. subst.
    destruct (ihn (λ u hu, hsz u ltac:(cbn ; lia)) m1 m1' cm1 cm1') as (U & hn & hU).
    destruct (whnf_pi _ _ _ _ _ _ _ hU) as (A & B & hUw & hAA & hBB).
    assert (hqv : Γ ⊢< i > q ≡ v1 : A).
    { eapply conv_conv. 1: exact cq. eapply conv_trans. 1: exact cAm. apply conv_sym. exact hAA. }
    assert (hq'v : Γ ⊢< i > q' ≡ v1 : A).
    { eapply conv_conv. 1: exact cq'. eapply conv_trans. 1: exact cAm'. apply conv_sym. exact hAA. }
    exists (B <[ q .. ]). split.
    + eapply tf_app. 1: exact hn. 1: exact hUw.
      eapply (hsz v1 ltac:(cbn ; lia)). 2,3: eassumption.
      eapply nf_conv. 1: exact hv1. apply conv_sym. exact hAA.
    + eapply conv_subst1. 1: exact hBB. exact hqv.
  - (* first projection *)
    inversion hmn as [| | ? ? Am Bm m1 ? ? ? cAm cBm cm1 | | ]. subst.
    inversion hmn' as [| | ? ? Am' Bm' m1' ? ? ? cAm' cBm' cm1' | | ]. subst.
    destruct (ihn (λ u hu, hsz u ltac:(cbn ; lia)) m1 m1' cm1 cm1') as (U & hn & hU).
    destruct (whnf_sigma _ _ _ _ _ _ _ hU) as (A & B & hUw & hAA & hBB).
    exists A. split. 2: exact hAA. eapply tf_pi1. all: eassumption.
  - (* second projection *)
    inversion hmn as [| | | ? ? Am Bm m1 ? ? ? cAm cBm cm1 | ]. subst.
    inversion hmn' as [| | | ? ? Am' Bm' m1' ? ? ? cAm' cBm' cm1' | ]. subst.
    destruct (ihn (λ u hu, hsz u ltac:(cbn ; lia)) m1 m1' cm1 cm1') as (U & hn & hU).
    destruct (whnf_sigma _ _ _ _ _ _ _ hU) as (A & B & hUw & hAA & hBB).
    pose proof (whne_cmp_sound _ _ _ _ _ (whne_cmp_typing _ _ _ _ _ (ne_typing _ _ _ _ hn1) cm1) cm1) as hm1.
    exists (B <[ (pi1 i j A B m1) .. ]). split. 1: (eapply tf_pi2 ; eassumption).
    eapply conv_subst1. 1: exact hBB. apply pi1_conv. 1,2: assumption.
    eapply conv_conv. 1: exact hm1. apply conv_sym. apply conv_sigma'. all: assumption.
  - (* recursor *)
    inversion hmn as [| | | | ? Pm m1 a b ? ? ? ? cPm cm1 cav cbv]. subst.
    inversion hmn' as [| | | | ? Pm' m1' a' b' ? ? ? ? cPm' cm1' cav' cbv']. subst.
    pose proof (ne_typing _ _ _ _ hn1) as hn1t.
    assert (hΓ : ⊢ Γ) by (eapply validity_ty_ctx ; exact hn1t).
    destruct (ihn (λ u hu, hsz u ltac:(cbn ; lia)) m1 m1' cm1 cm1') as (U & hn & hU).
    pose proof (whne_cmp_sound _ _ _ _ _ (whne_cmp_typing _ _ _ _ _ hn1t cm1) cm1) as hm1.
    assert (hP'P : Γ ,, (lzero , Nat) ⊢< lsucc k > Pm' ≡ Pm : Sort k).
    { eapply conv_trans. 1: exact cPm'. apply conv_sym. exact cPm. }
    exists (Pm <[ m1 .. ]). split.
    + eapply tf_rec. 1: exact hn. 1: (eapply whnf_nat ; exact hU).
      * eapply (hsz P0 ltac:(cbn ; lia)). all: eassumption.
      * eapply (hsz v1 ltac:(cbn ; lia)).
        -- eapply nf_conv. 1: exact hv1.
           eapply conv_subst1. 1: (apply conv_sym ; exact cPm). apply conv_refl. constructor. assumption.
        -- exact cav.
        -- eapply conv_conv. 1: exact cav'.
           eapply conv_subst1. 1: exact hP'P. apply conv_refl. constructor. assumption.
      * eapply (hsz v2 ltac:(cbn ; lia)).
        -- eapply nf_conv_ctx. 2: (apply ctx_conv_rec ; apply conv_sym ; exact cPm).
           eapply nf_conv. 1: exact hv2. apply conv_psucc. apply conv_sym. exact cPm.
        -- exact cbv.
        -- eapply conv_conv_ext. 2: exact hP'P.
           eapply conv_conv. 1: exact cbv'. apply conv_psucc. exact hP'P.
    + eapply conv_subst1. 1: exact cPm. exact hm1.
  - (* conversion *)
    destruct (ihn hsz m m' hmn hmn') as (U & h1 & h2).
    exists U. split. 1: exact h1. eapply conv_trans. 1: exact h2. exact hTT'.
Qed.

(** Statement (P) of the proof, by induction on the size of [u] *)
Lemma tf_complete_gen u : tf_compl u.
Proof.
  induction u as [u ih] using (well_founded_ind (well_founded_ltof _ size)).
  unfold ltof in ih.
  intros Γ l T t t' hu ht ht'.
  pose proof hu as hinv. apply nf_inv in hinv.
  inversion hinv as [ k ? hΓ el hT | i j A0 B0 ? hA0 hB0 el hT | i j A0 B0 ? hA0 hB0 el hT
    | k ? hΓ el hT | ? hΓ el hT | k ? hΓ el hT | ? hΓ el hT | v0 ? hv0 el hT
    | i j A0 B0 v0 ? hA0 hB0 hv0 el hT | i j A0 B0 a b ? hA0 hB0 ha hb el hT | ? T0 ? hn hT0 hT ].
  all: subst.
  - (* universe *)
    eapply tf_sort with (k := k). 1: (eapply whnf_sort ; exact hT).
    + eapply whnf_sort. eapply conv_conv. 1: exact ht. exact hT.
    + eapply whnf_sort. eapply conv_conv. 1: exact ht'. exact hT.
  - (* Π *)
    destruct (whnf_pi _ _ _ _ _ _ _ (conv_conv _ _ _ _ _ _ ht hT)) as (A & B & htw & hAA & hBB).
    destruct (whnf_pi _ _ _ _ _ _ _ (conv_conv _ _ _ _ _ _ ht' hT)) as (A' & B' & htw' & hAA' & hBB').
    eapply tf_pi_ty. 1: (eapply whnf_sort ; exact hT). 1: exact htw. 1: exact htw'.
    + eapply (ih A0 ltac:(cbn ; lia)). 1: exact hA0. 1: exact hAA. exact hAA'.
    + eapply (ih B0 ltac:(cbn ; lia)).
      * eapply nf_conv_ctx. 1: exact hB0. apply ctx_conv_ext. apply conv_sym. exact hAA.
      * exact hBB.
      * eapply conv_conv_ext. 1: exact hBB'. eapply conv_trans. 1: exact hAA'. apply conv_sym. exact hAA.
  - (* Σ *)
    destruct (whnf_sigma _ _ _ _ _ _ _ (conv_conv _ _ _ _ _ _ ht hT)) as (A & B & htw & hAA & hBB).
    destruct (whnf_sigma _ _ _ _ _ _ _ (conv_conv _ _ _ _ _ _ ht' hT)) as (A' & B' & htw' & hAA' & hBB').
    eapply tf_sigma_ty. 1: (eapply whnf_sort ; exact hT). 1: exact htw. 1: exact htw'.
    + eapply (ih A0 ltac:(cbn ; lia)). 1: exact hA0. 1: exact hAA. exact hAA'.
    + eapply (ih B0 ltac:(cbn ; lia)).
      * eapply nf_conv_ctx. 1: exact hB0. apply ctx_conv_ext. apply conv_sym. exact hAA.
      * exact hBB.
      * eapply conv_conv_ext. 1: exact hBB'. eapply conv_trans. 1: exact hAA'. apply conv_sym. exact hAA.
  - (* unit type *)
    eapply tf_unit_ty with (k := k).
    + eapply unit_on_unit. eapply nf_typing. exact hu.
    + eapply whnf_sort. exact hT.
    + eapply whnf_unit. eapply conv_conv. 1: exact ht. exact hT.
    + eapply whnf_unit. eapply conv_conv. 1: exact ht'. exact hT.
  - (* natural numbers *)
    eapply tf_nat. 1: (eapply whnf_sort ; exact hT).
    + eapply whnf_nat. eapply conv_conv. 1: exact ht. exact hT.
    + eapply whnf_nat. eapply conv_conv. 1: exact ht'. exact hT.
  - (* unit *)
    eapply tf_unit. 2: (eapply whnf_unit ; exact hT).
    eapply unit_on_unit. eapply validity_conv_right. exact hT.
  - (* zero *)
    eapply tf_zero. 1: (eapply whnf_nat ; exact hT).
    + eapply zero_whnf. eapply conv_conv. 1: exact ht. exact hT.
    + eapply zero_whnf. eapply conv_conv. 1: exact ht'. exact hT.
  - (* successor *)
    destruct (succ_whnf Γ t v0) as (s & hts & hs). 1: (eapply conv_conv ; [ exact ht | exact hT ]).
    destruct (succ_whnf Γ t' v0) as (s' & hts' & hs'). 1: (eapply conv_conv ; [ exact ht' | exact hT ]).
    eapply tf_succ. 1: (eapply whnf_nat ; exact hT). 1: exact hts. 1: exact hts'.
    eapply (ih v0 ltac:(cbn ; lia)). all: eassumption.
  - (* λ *)
    destruct (whnf_pi Γ (lmax i j) T i j A0 B0 hT) as (A & B & hTw & hAA & hBB).
    assert (hTP : Γ ⊢< lsucc (lmax i j) > T ≡ Pi i j A B : Sort (lmax i j)).
    { eapply red_w_nf_conv. 2: exact hTw. eapply validity_conv_left. exact hT. }
    eapply tf_pi. 1: exact hTw.
    eapply (ih v0 ltac:(cbn ; lia)).
    + eapply nf_conv. 2: (apply conv_sym ; exact hBB).
      eapply nf_conv_ctx. 1: exact hv0. apply ctx_conv_ext. apply conv_sym. exact hAA.
    + eapply ebody_conv_lam. eapply conv_conv. 1: exact ht. exact hTP.
    + eapply ebody_conv_lam. eapply conv_conv. 1: exact ht'. exact hTP.
  - (* pair *)
    destruct (whnf_sigma Γ (lmax i j) T i j A0 B0 hT) as (A & B & hTw & hAA & hBB).
    assert (hTS : Γ ⊢< lsucc (lmax i j) > T ≡ Sigma i j A B : Sort (lmax i j)).
    { eapply red_w_nf_conv. 2: exact hTw. eapply validity_conv_left. exact hT. }
    assert (htS : Γ ⊢< lmax i j > t ≡ pair i j A0 B0 a b : Sigma i j A B) by (eapply conv_conv ; eassumption).
    assert (ht'S : Γ ⊢< lmax i j > t' ≡ pair i j A0 B0 a b : Sigma i j A B) by (eapply conv_conv ; eassumption).
    eapply tf_sigma. 1: exact hTw.
    + eapply (ih a ltac:(cbn ; lia)).
      * eapply nf_conv. 1: exact ha. apply conv_sym. exact hAA.
      * eapply pi1_conv_pair. exact htS.
      * eapply pi1_conv_pair. exact ht'S.
    + eapply (ih b ltac:(cbn ; lia)).
      * eapply nf_conv. 1: exact hb. apply conv_sym.
        eapply conv_subst1. 1: exact hBB. eapply pi1_conv_pair. exact htS.
      * eapply pi2_conv_pair. all: eassumption.
      * eapply pi2_conv_pair. all: eassumption.
  - (* neutral *)
    pose proof (ne_whne _ _ _ _ hn) as hsn0.
    destruct (neutral_type_whnf _ _ _ _ hT hT0) as (C & hTC & hC).
    pose proof (pos_or_whne_nonneg _ _ _ _ hT hT0) as hnn.
    destruct (whne_whnf _ _ _ _ _ hnn ht hsn0) as (s & hts & hsn).
    destruct (whne_whnf _ _ _ _ _ hnn ht' hsn0) as (s' & hts' & hs'n).
    pose proof (proj2 (head_cmp_whne _ _ _ hsn) hsn0) as hs.
    pose proof (proj2 (head_cmp_whne _ _ _ hs'n) hsn0) as hs'.
    destruct (tf_complete_ne _ _ _ _ hn ih s s' (head_cmp_whne_cmp _ _ _ hs hsn)
      (head_cmp_whne_cmp _ _ _ hs' hs'n)) as (U & htf & _).
    eapply tf_whne. 1: exact hTC. 1: exact hC. 1: exact hts. 1: exact hts'. exact htf.
Qed.

(** Theorem 8.2: completeness of the type-first checker: it accepts convertible terms
  when the left one is reduction-free normalisable. *)
Theorem tf_complete Γ l t t' T :
  rfn Γ l t T →
  Γ ⊢< l > t ≡ t' : T →
  Γ ⊢ t ≈ t' : T.
Proof.
  intros (u & hu & htu) h.
  eapply (tf_complete_gen u). 1: exact hu. 1: exact htu.
  eapply conv_trans. 1: (apply conv_sym ; exact h). exact htu.
Qed.

End TypeFirstChecker.

End Make.
