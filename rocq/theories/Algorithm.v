(** * Algorithmic normalisation and its completeness (Sections 3.2 and 4)

  The algorithm is defined in Section 3 of the paper, and its completeness is proved in
  Section 4 from the key lemma (Lemma 4.3), whose statement is the module type
  [KeyLemmaSig]: the results that rely on it are in the functor [Completeness], applied
  in KeyLemma.v, where the key lemma is proved. *)

From Stdlib Require Import Utf8 List Arith Lia Relation_Definitions Relation_Operators
  Operators_Properties.
From DTT Require Import core unscoped Util RAsimpl Levels.
From DTT Require HeadComparison.

Module Make (Import L : Levels).

Module Export HeadComparisonL := HeadComparison.Make L.


Import ListNotations.
Import CombineNotations.

Set Default Goal Selector "!".

(** ** The algorithm (Definition 3.2)

  [Γ ⊢ t ↘nf v : T] means that [t] normalises to [v] at type [T], [Γ ⊢ t ↘nfw v : C] that
  [t] normalises to [v] at the weak head normal type [C], [Γ ⊢ m ↘ne n : T] that the
  spine [m] normalises to [n] and has type [T], and [Γ ⊢ m ↘new n : C] that the spine
  [m] normalises to [n] and has the weak head normal type [C]. The rules have no
  typing premises. In the rule for dependent function types, the fresh variable is
  [var 0], and the term is weakened. *)

Reserved Notation "Γ ⊢ t ↘nf v : A" (at level 50, t, v, A at next level).
Reserved Notation "Γ ⊢ t ↘nfw v : A" (at level 50, t, v, A at next level).
Reserved Notation "Γ ⊢ t ↘ne v : A" (at level 50, t, v, A at next level).
Reserved Notation "Γ ⊢ t ↘new v : A" (at level 50, t, v, A at next level).

Inductive algo : ctx → term → term → term → Prop :=
| algo_whnf Γ t v T C :
    T ↘w C →
    Γ ⊢ t ↘nfw v : C →
    Γ ⊢ t ↘nf v : T

with algow : ctx → term → term → term → Prop :=
| algow_pi Γ i j A B t v :
    Γ ,, (i , A) ⊢ app i j (S ⋅ A) (up_ren S ⋅ B) (S ⋅ t) (var 0) ↘nf v : B →
    Γ ⊢ t ↘nfw lam i j A B v : Pi i j A B
| algow_unit Γ l t :
    unit_on = true →
    Γ ⊢ t ↘nfw star l : Unit l
| algow_sigma Γ i j A B t v1 v2 :
    Γ ⊢ pi1 i j A B t ↘nf v1 : A →
    Γ ⊢ pi2 i j A B t ↘nf v2 : B <[ (pi1 i j A B t) .. ] →
    Γ ⊢ t ↘nfw pair i j A B v1 v2 : Sigma i j A B
| algow_zero Γ t :
    t ↘w zero →
    Γ ⊢ t ↘nfw zero : Nat
| algow_succ Γ t m v :
    t ↘w succ m →
    Γ ⊢ m ↘nf v : Nat →
    Γ ⊢ t ↘nfw succ v : Nat
| algow_sort Γ l t k :
    t ↘w Sort k →
    Γ ⊢ t ↘nfw Sort k : Sort l
| algow_unit_ty Γ l t k :
    unit_on = true →
    t ↘w Unit k →
    Γ ⊢ t ↘nfw Unit k : Sort l
| algow_nat Γ l t :
    t ↘w Nat →
    Γ ⊢ t ↘nfw Nat : Sort l
| algow_pi_ty Γ l t i j A B vA vB :
    t ↘w Pi i j A B →
    Γ ⊢ A ↘nf vA : Sort i →
    Γ ,, (i , A) ⊢ B ↘nf vB : Sort j →
    Γ ⊢ t ↘nfw Pi i j vA vB : Sort l
| algow_sigma_ty Γ l t i j A B vA vB :
    t ↘w Sigma i j A B →
    Γ ⊢ A ↘nf vA : Sort i →
    Γ ,, (i , A) ⊢ B ↘nf vB : Sort j →
    Γ ⊢ t ↘nfw Sigma i j vA vB : Sort l
| algow_ne Γ t s n C T :
    pos_or_spine C →
    t ↘w s →
    Γ ⊢ s ↘ne n : T →
    Γ ⊢ t ↘nfw n : C

with algo_ne : ctx → term → term → term → Prop :=
| algo_var Γ x l A :
    Γ ∋< l > x : A →
    Γ ⊢ var x ↘ne var x : A
| algo_app Γ i j A B i' j' A' B' m q n v :
    Γ ⊢ m ↘new n : Pi i j A B →
    Γ ⊢ q ↘nf v : A →
    Γ ⊢ app i' j' A' B' m q ↘ne app i j A B n v : B <[ q .. ]
| algo_pi1 Γ i j A B i' j' A' B' m n :
    Γ ⊢ m ↘new n : Sigma i j A B →
    Γ ⊢ pi1 i' j' A' B' m ↘ne pi1 i j A B n : A
| algo_pi2 Γ i j A B i' j' A' B' m n :
    Γ ⊢ m ↘new n : Sigma i j A B →
    Γ ⊢ pi2 i' j' A' B' m ↘ne pi2 i j A B n : B <[ (pi1 i j A B m) .. ]
| algo_rec Γ l P m a b n V v1 v2 :
    Γ ⊢ m ↘new n : Nat →
    Γ ,, (lzero , Nat) ⊢ P ↘nf V : Sort l →
    Γ ⊢ a ↘nf v1 : P <[ zero .. ] →
    Γ ,, (lzero , Nat) ,, (l , P) ⊢ b ↘nf v2 : P <[ psucc ] →
    Γ ⊢ rec l P m a b ↘ne rec l V n v1 v2 : P <[ m .. ]

with algo_new : ctx → term → term → term → Prop :=
| algo_new_whnf Γ m n T C :
    Γ ⊢ m ↘ne n : T →
    T ↘w C →
    Γ ⊢ m ↘new n : C

where "Γ ⊢ t ↘nf v : A" := (algo Γ t v A)
and "Γ ⊢ t ↘nfw v : A" := (algow Γ t v A)
and "Γ ⊢ t ↘ne v : A" := (algo_ne Γ t v A)
and "Γ ⊢ t ↘new v : A" := (algo_new Γ t v A).

Scheme algo_mut := Induction for algo Sort Prop
with algow_mut := Induction for algow Sort Prop
with algo_ne_mut := Induction for algo_ne Sort Prop
with algo_new_mut := Induction for algo_new Sort Prop.

Combined Scheme algo_mutind from algo_mut, algow_mut, algo_ne_mut, algo_new_mut.

(** ** The key lemma (Section 4.2)

  The statement of the key lemma (Lemma 4.3), assuming Hypothesis 2.9. The results of
  Section 4 that rely on it are in the functor [Completeness] below, over a proof of
  this statement: they only depend on the statement, and on the files before this
  one. The functor is applied in KeyLemma.v, where the key lemma is proved, so that
  its results have the statements of the paper. *)

Module Type KeyLemmaSig.
  Parameter key_lemma :
    ∀ `{Injectivity} Γ l T t w,
      (∀ h, ¬ neg Γ T h) →
      whnf w →
      Γ ⊢< l > t ≡ w : T →
      ∃ s, t ↘w s ∧ Γ ⊢ s ∼ w.
End KeyLemmaSig.

(** ** Subject reduction for weak head reduction (Lemma 4.5)

  Weak head reduction ignores the annotations of the redexes it contracts: on
  well-typed terms, they are convertible by Hypothesis 2.9. The lemmas below invert
  the typing of the β-redexes; they are also used in the proof of Lemma 5.3. *)

Section SubjectReduction.

Context `{HI : Injectivity}.

(** Inversion of the typing of an abstraction in the principal position of an
  application. *)
Lemma lam_pi_inv Γ i j A B i' j' A' B' s :
  Γ ⊢< lmax i j > lam i' j' A' B' s : Pi i j A B →
  i = i' ∧ j = j' ∧
  Γ ⊢< lsucc i > A ≡ A' : Sort i ∧
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j ∧
  Γ ,, (i , A) ⊢< j > s : B.
Proof.
  intros h. apply type_inv in h. inversion h. subst.
  match goal with
  | e : Γ ⊢< lsucc _ > Pi i j A B ≡ Pi i' j' A' B' : Sort _ |- _ =>
    destruct (pi_inj _ _ _ _ _ _ _ _ _ _ e) as (-> & -> & hA & hB)
  end.
  split. 1: reflexivity. split. 1: reflexivity. split. 1: assumption. split. 1: assumption.
  eapply type_conv. 2: (apply conv_sym ; eassumption).
  eapply ty_conv_ext. 1: eassumption. apply conv_sym. assumption.
Qed.

Lemma pair_sigma_inv Γ i j A B i' j' A' B' a b :
  Γ ⊢< lmax i j > pair i' j' A' B' a b : Sigma i j A B →
  i = i' ∧ j = j' ∧
  Γ ⊢< lsucc i > A ≡ A' : Sort i ∧
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j ∧
  Γ ⊢< i > a : A ∧
  Γ ⊢< j > b : B <[ a .. ].
Proof.
  intros h. apply type_inv in h. inversion h. subst.
  match goal with
  | e : Γ ⊢< lsucc _ > Sigma i j A B ≡ Sigma i' j' A' B' : Sort _ |- _ =>
    destruct (sigma_inj _ _ _ _ _ _ _ _ _ _ e) as (-> & -> & hA & hB)
  end.
  split. 1: reflexivity. split. 1: reflexivity. split. 1: assumption. split. 1: assumption.
  split.
  - eapply type_conv. 1: eassumption. apply conv_sym. assumption.
  - eapply type_conv. 1: eassumption.
    eapply conv_subst1. 1: (apply conv_sym ; eassumption).
    apply conv_refl. eapply type_conv. 1: eassumption. apply conv_sym. assumption.
Qed.

(** Typing of the β-redexes. *)

Lemma app_lam_typing Γ l i j A B i' j' A' B' s u T :
  Γ ⊢< l > app i j A B (lam i' j' A' B' s) u : T →
  l = j ∧
  Γ ,, (i , A) ⊢< j > s : B ∧
  Γ ⊢< i > u : A ∧
  Γ ⊢< lsucc j > T ≡ B <[ u .. ] : Sort j ∧
  Γ ⊢< j > app i j A B (lam i' j' A' B' s) u ≡ s <[ u .. ] : B <[ u .. ].
Proof.
  intros h. apply type_inv in h. inversion h. subst.
  destruct (lam_pi_inv _ _ _ _ _ _ _ _ _ _ t_Wt) as (<- & <- & hA & hB & hs).
  split. 1: reflexivity. split. 1: assumption. split. 1: assumption. split. 1: assumption.
  eapply conv_trans. 2: (eapply conv_beta ; eassumption).
  econstructor. 1-3: eauto using conv_refl. 2: apply conv_refl ; assumption.
  eapply conv_conv.
  - econstructor. 1: eauto using validity_conv_right.
    + apply conv_sym. eassumption.
    + eapply conv_conv_ext. 2: eassumption. apply conv_sym. assumption.
    + apply conv_refl. eapply ty_conv_ext. 2: eassumption.
      eapply type_conv. 1: eassumption. assumption.
  - apply conv_sym. apply conv_pi'. all: assumption.
Qed.

Lemma pair_conv_annot Γ i j A B A' B' a b :
  Γ ⊢< lsucc i > A ≡ A' : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
  Γ ⊢< i > a : A →
  Γ ⊢< j > b : B <[ a .. ] →
  Γ ⊢< lmax i j > pair i j A' B' a b ≡ pair i j A B a b : Sigma i j A B.
Proof.
  intros hA hB ha hb.
  eapply conv_conv.
  - econstructor. 1: eauto using validity_conv_right.
    + apply conv_sym. eassumption.
    + eapply conv_conv_ext. 2: eassumption. apply conv_sym. assumption.
    + apply conv_refl. eapply type_conv. 1: eassumption. assumption.
    + apply conv_refl. eapply type_conv. 1: eassumption.
      eapply conv_subst1. 1: eassumption. apply conv_refl. assumption.
  - apply conv_sym. apply conv_sigma'. all: assumption.
Qed.

Lemma pi1_pair_typing Γ l i j A B i' j' A' B' a b T :
  Γ ⊢< l > pi1 i j A B (pair i' j' A' B' a b) : T →
  l = i ∧
  Γ ⊢< i > a : A ∧
  Γ ⊢< lsucc i > T ≡ A : Sort i ∧
  Γ ⊢< i > pi1 i j A B (pair i' j' A' B' a b) ≡ a : A.
Proof.
  intros h. apply type_inv in h. inversion h. subst.
  destruct (pair_sigma_inv _ _ _ _ _ _ _ _ _ _ _ t_Wt) as (<- & <- & hA & hB & ha & hb).
  split. 1: reflexivity. split. 1: assumption. split. 1: assumption.
  eapply conv_trans. 2: (eapply conv_pi1pair ; eassumption).
  econstructor. 1-3: eauto using conv_refl.
  eapply pair_conv_annot. all: assumption.
Qed.

Lemma pi2_pair_typing Γ l i j A B i' j' A' B' a b T :
  Γ ⊢< l > pi2 i j A B (pair i' j' A' B' a b) : T →
  l = j ∧
  Γ ⊢< j > b : B <[ a .. ] ∧
  Γ ⊢< lsucc j > T ≡ B <[ a .. ] : Sort j ∧
  Γ ⊢< j > pi2 i j A B (pair i' j' A' B' a b) ≡ b : B <[ a .. ].
Proof.
  intros h. apply type_inv in h. inversion h. subst.
  destruct (pair_sigma_inv _ _ _ _ _ _ _ _ _ _ _ t_Wt) as (<- & <- & hA & hB & ha & hb).
  assert (hp : Γ ⊢< lmax i j > pair i j A' B' a b ≡ pair i j A B a b : Sigma i j A B).
  { eapply pair_conv_annot. all: assumption. }
  assert (hp1 : Γ ⊢< i > pi1 i j A B (pair i j A' B' a b) ≡ a : A).
  { eapply conv_trans with (u := pi1 i j A B (pair i j A B a b)).
    - econstructor. 1-3: eauto using conv_refl. exact hp.
    - eapply conv_pi1pair. all: assumption. }
  assert (hBB : Γ ⊢< lsucc j > B <[ (pi1 i j A B (pair i j A' B' a b)) .. ] ≡ B <[ a .. ] : Sort j).
  { eapply conv_sort_refl_subst1. all: eassumption. }
  split. 1: reflexivity. split. 1: assumption. split.
  1: eapply conv_trans ; eassumption.
  eapply conv_trans with (u := pi2 i j A B (pair i j A B a b)).
  - eapply conv_conv. 2: eassumption.
    econstructor. 1-3: eauto using conv_refl. exact hp.
  - eapply conv_pi2pair. all: assumption.
Qed.

(** Lemma 4.5, for one step; the typing of the reduct follows by validity. *)
Lemma red_w_conv Γ l t t' T :
  Γ ⊢< l > t : T →
  t →w t' →
  Γ ⊢< l > t ≡ t' : T.
Proof.
  intros ht h. induction h in Γ, l, T, ht |- *.
  (* compatibility rules: by the congruence rules of conversion *)
  6-9: apply type_inv in ht ; inversion ht ; subst ;
    eapply conv_conv ; [ econstructor ; eauto using conv_refl | apply conv_sym ; eassumption ].
  - destruct (app_lam_typing _ _ _ _ _ _ _ _ _ _ _ _ _ ht) as (-> & _ & _ & hT & hc).
    eapply conv_conv. 1: exact hc. apply conv_sym. assumption.
  - destruct (pi1_pair_typing _ _ _ _ _ _ _ _ _ _ _ _ _ ht) as (-> & _ & hT & hc).
    eapply conv_conv. 1: exact hc. apply conv_sym. assumption.
  - destruct (pi2_pair_typing _ _ _ _ _ _ _ _ _ _ _ _ _ ht) as (-> & _ & hT & hc).
    eapply conv_conv. 1: exact hc. apply conv_sym. assumption.
  - apply type_inv in ht. inversion ht. subst.
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    eapply conv_rec_zero. all: assumption.
  - apply type_inv in ht. inversion ht. subst.
    apply type_inv in t_Wt. inversion t_Wt. subst.
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    eapply conv_rec_succ. all: assumption.
Qed.

(** Lemma 4.5 *)
Lemma red_w_star_conv Γ l t u T :
  Γ ⊢< l > t : T →
  t →w* u →
  Γ ⊢< l > t ≡ u : T.
Proof.
  intros ht h. apply clos_rt_rt1n_iff in h. induction h as [| t t1 u h1 h ih].
  - apply conv_refl. assumption.
  - assert (h1' : Γ ⊢< l > t ≡ t1 : T) by (eapply red_w_conv ; eassumption).
    eapply conv_trans. 1: exact h1'. apply ih. eapply validity_conv_right. exact h1'.
Qed.

End SubjectReduction.

(** ** Consequences of the key lemma (Sections 4.2 to 4.5) *)

Module Completeness (Import K : KeyLemmaSig).

Section Algorithm.

Context `{HI : Injectivity}.

(** ** Injectivity of weak head normal forms (Corollary 4.4) *)

(** Corollary 4.4 *)
Corollary whnf_injectivity Γ l T w w' :
  (∀ h, ¬ neg Γ T h) →
  whnf w →
  whnf w' →
  Γ ⊢< l > w ≡ w' : T →
  Γ ⊢ w ∼ w'.
Proof.
  intros hT hw hw' h.
  destruct (key_lemma _ _ _ _ _ hT hw' h) as (s & [hws _] & hsw').
  pose proof (whnf_refl _ _ (wnf_whnf _ hw) hws). subst.
  exact hsw'.
Qed.

(** Non-confusion of spines and canonical types, a consequence of Corollary 4.4
  (Section 4.2). *)

Lemma spine_canonical_conv Γ l S C :
  Γ ⊢< lsucc l > S ≡ C : Sort l →
  spine S →
  canonical C →
  False.
Proof.
  intros h hS hC.
  pose proof (whnf_injectivity _ _ _ _ _ (nonneg_sort _ _ (validity_conv_ctx _ _ _ _ _ h))
    (whnf_ne _ hS) (whnf_can _ hC) h) as hSC.
  pose proof (proj1 (head_cmp_spine _ _ _ hSC) hS) as hs.
  destruct hs. all: inversion hC.
Qed.

(** Universes, [Nat] and the types convertible to a positive canonical type or a spine
  are non-negative. *)
Lemma pos_or_spine_nonneg Γ l T V :
  Γ ⊢< lsucc l > T ≡ V : Sort l →
  pos_or_spine V →
  ∀ h, ¬ neg Γ T h.
Proof.
  intros hTV hV h hh.
  pose proof (neg_conv _ _ _ _ _ hh hTV) as hV'.
  destruct hV as [| k | V hs].
  - eapply neg_nat. 1: exact hV'. apply conv_refl. constructor.
    eapply validity_ty_ctx. eapply validity_conv_left. eassumption.
  - eapply neg_sort. 1: exact hV'. apply conv_refl. constructor.
    eapply validity_ty_ctx. eapply validity_conv_left. eassumption.
  - destruct hV' as [hh' hV'].
    eapply spine_canonical_conv. 1: exact hV'. 1: exact hs.
    destruct hh'. all: constructor.
Qed.


(** ** Weak head normalisation at non-negative types (Lemma 4.3) *)

Lemma conv_ctx_back Γ Δ l t u T :
  ⊢ Γ ≡ Δ →
  Δ ⊢< l > t ≡ u : T →
  Γ ⊢< l > t ≡ u : T.
Proof.
  intros hc h. eapply conv_in_ctx_conv. 2: eassumption. apply ctx_conv_sym. assumption.
Qed.

Lemma red_w_nf_conv Γ l t u T :
  Γ ⊢< l > t : T →
  t ↘w u →
  Γ ⊢< l > t ≡ u : T.
Proof.
  intros ht [h _]. eapply red_w_star_conv. all: eassumption.
Qed.

(** Instances of Lemma 4.3 used in the proof of completeness. *)

Lemma canonical_whnf Γ l T C :
  Γ ⊢< lsucc l > T ≡ C : Sort l →
  canonical C →
  ∃ C', T ↘w C' ∧ canonical C' ∧ canonical_conv Γ C' C.
Proof.
  intros h hC.
  destruct (key_lemma _ _ _ _ _ (nonneg_sort _ _ (validity_conv_ctx _ _ _ _ _ h)) (whnf_can _ hC) h)
    as (C' & hTC' & hC').
  exists C'. split. 1: assumption. apply head_cmp_canonical_conv. all: assumption.
Qed.

Lemma nonneg_nat Γ :
  ⊢ Γ →
  ∀ h, ¬ neg Γ Nat h.
Proof.
  intros hΓ h hh. eapply neg_nat. 1: exact hh. apply conv_refl. constructor. assumption.
Qed.

Lemma zero_whnf Γ t :
  Γ ⊢< lzero > t ≡ zero : Nat →
  t ↘w zero.
Proof.
  intros h.
  destruct (key_lemma _ _ _ _ _ (nonneg_nat _ (validity_conv_ctx _ _ _ _ _ h)) whnf_zero h)
    as (s & hts & hs).
  inversion hs. all: subst.
  all: try solve [ match goal with h : _ ⊢ _ ∼ne _ |- _ => inversion h end ].
  all: try solve [ match goal with h : canonical_conv _ _ _ |- _ => inversion h end ].
  assumption.
Qed.

Lemma succ_whnf Γ t u :
  Γ ⊢< lzero > t ≡ succ u : Nat →
  ∃ s, t ↘w succ s ∧ Γ ⊢< lzero > s ≡ u : Nat.
Proof.
  intros h.
  destruct (key_lemma _ _ _ _ _ (nonneg_nat _ (validity_conv_ctx _ _ _ _ _ h)) (whnf_succ _) h)
    as (s & hts & hs).
  inversion hs. all: subst.
  all: try solve [ match goal with h : _ ⊢ _ ∼ne _ |- _ => inversion h end ].
  all: try solve [ match goal with h : canonical_conv _ _ _ |- _ => inversion h end ].
  eauto.
Qed.

Lemma spine_whnf Γ l T t S :
  (∀ h, ¬ neg Γ T h) →
  Γ ⊢< l > t ≡ S : T →
  spine S →
  ∃ s, t ↘w s ∧ Γ ⊢ s ∼ S.
Proof.
  intros hT h hS. eapply key_lemma. 1,3: eassumption. apply whnf_ne. assumption.
Qed.

(** The types of neutral long normal forms (neutral case of the proof of Theorem 4.8). *)
Lemma neutral_type_whnf Γ l T V :
  Γ ⊢< lsucc l > T ≡ V : Sort l →
  pos_or_spine V →
  ∃ C, T ↘w C ∧ pos_or_spine C.
Proof.
  intros h hV. destruct hV as [| k | V hs].
  - destruct (canonical_whnf _ _ _ _ h ltac:(constructor)) as (C & hTC & _ & hCV).
    inversion hCV. subst. exists Nat. split. 1: assumption. constructor.
  - destruct (canonical_whnf _ _ _ _ h ltac:(constructor)) as (C & hTC & _ & hCV).
    inversion hCV. subst. exists (Sort k). split. 1: assumption. constructor.
  - destruct (spine_whnf _ _ _ _ _ (nonneg_sort _ _ (validity_conv_ctx _ _ _ _ _ h)) h hs)
      as (C & hTC & hCs).
    exists C. split. 1: assumption.
    apply pos_spine. exact (proj2 (head_cmp_spine _ _ _ hCs) hs).
Qed.

Lemma whnf_sort Γ l T k :
  Γ ⊢< lsucc l > T ≡ Sort k : Sort l →
  T ↘w Sort k.
Proof.
  intros h. destruct (canonical_whnf _ _ _ _ h ltac:(constructor)) as (C & hw & _ & hcc).
  inversion hcc. subst. assumption.
Qed.

Lemma whnf_unit Γ l T k :
  Γ ⊢< lsucc l > T ≡ Unit k : Sort l →
  T ↘w Unit k.
Proof.
  intros h. destruct (canonical_whnf _ _ _ _ h ltac:(constructor)) as (C & hw & _ & hcc).
  inversion hcc. subst. assumption.
Qed.

Lemma whnf_nat Γ l T :
  Γ ⊢< lsucc l > T ≡ Nat : Sort l →
  T ↘w Nat.
Proof.
  intros h. destruct (canonical_whnf _ _ _ _ h ltac:(constructor)) as (C & hw & _ & hcc).
  inversion hcc. subst. assumption.
Qed.

Lemma whnf_pi Γ l T i j A0 B0 :
  Γ ⊢< lsucc l > T ≡ Pi i j A0 B0 : Sort l →
  ∃ A B, T ↘w Pi i j A B ∧ Γ ⊢< lsucc i > A ≡ A0 : Sort i ∧ Γ ,, (i , A) ⊢< lsucc j > B ≡ B0 : Sort j.
Proof.
  intros h. destruct (canonical_whnf _ _ _ _ h ltac:(constructor)) as (C & hw & _ & hcc).
  inversion hcc. subst. eauto.
Qed.

Lemma whnf_sigma Γ l T i j A0 B0 :
  Γ ⊢< lsucc l > T ≡ Sigma i j A0 B0 : Sort l →
  ∃ A B, T ↘w Sigma i j A B ∧ Γ ⊢< lsucc i > A ≡ A0 : Sort i ∧ Γ ,, (i , A) ⊢< lsucc j > B ≡ B0 : Sort j.
Proof.
  intros h. destruct (canonical_whnf _ _ _ _ h ltac:(constructor)) as (C & hw & _ & hcc).
  inversion hcc. subst. eauto.
Qed.

(** The body of the η-expansion of [t] at [Π i j A B]. *)
Definition ebody i j A B t :=
  app i j (S ⋅ A) (up_ren S ⋅ B) (S ⋅ t) (var 0).

Lemma ebody_conv Γ i j A B t u :
  Γ ⊢< lmax i j > t ≡ u : Pi i j A B →
  Γ ,, (i , A) ⊢< j > ebody i j A B t ≡ ebody i j A B u : B.
Proof.
  intros h.
  assert (hPi : Γ ⊢< lsucc (lmax i j) > Pi i j A B : Sort (lmax i j)).
  { eapply validity_ty_ty. eapply validity_conv_left. eassumption. }
  destruct (pi_ty_inv _ _ _ _ _ _ hPi) as (_ & hA & hB).
  pose proof (conv_weak _ _ _ _ _ i A h hA) as hw.
  pose proof (ty_weak _ _ _ _ i A hPi hA) as hPi'.
  cbn in hw, hPi'.
  destruct (pi_ty_inv _ _ _ _ _ _ hPi') as (_ & hA' & hB').
  unfold ebody. eapply meta_conv_conv.
  1: eapply conv_app.
  - exact hA'.
  - apply conv_refl. exact hA'.
  - apply conv_refl. exact hB'.
  - exact hw.
  - apply conv_refl. econstructor. 1: (eapply validity_ty_ctx ; exact hA'). constructor.
  - apply ren_up_subst_var0.
Qed.

(** ** Soundness (Lemma 4.6) *)

Lemma ebody_typing Γ i j A B t :
  Γ ⊢< lmax i j > t : Pi i j A B →
  Γ ,, (i , A) ⊢< j > ebody i j A B t : B.
Proof.
  intros h. eapply validity_conv_left. apply ebody_conv. apply conv_refl. assumption.
Qed.

(** The type of a neutral normal form is convertible to any type of the spine. *)
Lemma sound_ne_retype Γ l m n C T0 :
  Γ ⊢ne< l > n : C ∧ Γ ⊢< l > m ≡ n : C →
  Γ ⊢< l > m : T0 →
  Γ ⊢< lsucc l > C ≡ T0 : Sort l ∧ Γ ⊢ne< l > n : T0 ∧ Γ ⊢< l > m ≡ n : T0.
Proof.
  intros (hn & hmn) hm.
  destruct (type_sort_unique _ _ _ _ _ _ (validity_conv_left _ _ _ _ _ hmn) hm) as [hC _].
  split. 2: split.
  - exact hC.
  - eapply ne_conv. all: eassumption.
  - eapply conv_conv. all: eassumption.
Qed.

(** Reduces a goal at the synthesised type to the same goal at the given type [T0]. *)
Ltac via_T0 T0 :=
  match goal with
  | |- ?Γ ⊢ne< ?l > ?n : ?T ∧ ?Γ ⊢< ?l > ?m ≡ ?n : ?T =>
    cut (Γ ⊢< lsucc l > T ≡ T0 : Sort l ∧ Γ ⊢ne< l > n : T0 ∧ Γ ⊢< l > m ≡ n : T0) ;
    [ let hT := fresh in let hn := fresh in let hmn := fresh in
      intros (hT & hn & hmn) ; split ;
      [ eapply ne_conv ; [ exact hn | apply conv_sym ; exact hT ]
      | eapply conv_conv ; [ exact hmn | apply conv_sym ; exact hT ] ] | ]
  end.

Lemma algo_sound_gen :
  (∀ Γ t v T, Γ ⊢ t ↘nf v : T → ∀ l, Γ ⊢< l > t : T →
    Γ ⊢nf< l > v : T ∧ Γ ⊢< l > t ≡ v : T) ∧
  (∀ Γ t v C, Γ ⊢ t ↘nfw v : C → ∀ l, Γ ⊢< l > t : C →
    Γ ⊢nf< l > v : C ∧ Γ ⊢< l > t ≡ v : C) ∧
  (∀ Γ m n T, Γ ⊢ m ↘ne n : T → ∀ l T0, Γ ⊢< l > m : T0 →
    Γ ⊢ne< l > n : T ∧ Γ ⊢< l > m ≡ n : T) ∧
  (∀ Γ m n C, Γ ⊢ m ↘new n : C → ∀ l T0, Γ ⊢< l > m : T0 →
    Γ ⊢ne< l > n : C ∧ Γ ⊢< l > m ≡ n : C).
Proof.
  apply algo_mutind.
  - (* weak head normal form of the type *)
    intros Γ t v T C hTC hw ih l ht.
    assert (hTC' : Γ ⊢< lsucc l > T ≡ C : Sort l).
    { eapply red_w_nf_conv. 2: eassumption. eapply validity_ty_ty. eassumption. }
    destruct (ih l) as (hv & htv). 1: (eapply type_conv ; eassumption).
    split.
    + eapply nf_conv. 1: eassumption. apply conv_sym. assumption.
    + eapply conv_conv. 1: eassumption. apply conv_sym. assumption.
  - (* Π *)
    intros Γ i j A B t v h ih l ht.
    pose proof (validity_ty_ty _ _ _ _ ht) as hPi.
    destruct (pi_ty_inv _ _ _ _ _ _ hPi) as (-> & hA & hB).
    destruct (ih j (ebody_typing _ _ _ _ _ _ ht)) as (hv & htv).
    split.
    + constructor. all: assumption.
    + eapply conv_trans. 1: (eapply conv_eta_pi ; eassumption).
      apply conv_lam. 1: assumption.
      * apply conv_refl. assumption.
      * apply conv_refl. assumption.
      * exact htv.
  - (* unit *)
    intros Γ k t hon l ht.
    pose proof (validity_ty_ty _ _ _ _ ht) as hU.
    apply type_inv in hU. inversion hU. subst. apply lsucc_inj in lvl_eq. subst.
    split.
    + constructor. 1: assumption. eapply validity_ty_ctx. eassumption.
    + apply conv_eta_unit. all: assumption.
  - (* Σ *)
    intros Γ i j A B t v1 v2 h1 ih1 h2 ih2 l ht.
    pose proof (validity_ty_ty _ _ _ _ ht) as hSig.
    destruct (sigma_ty_inv _ _ _ _ _ _ hSig) as (-> & hA & hB).
    assert (hp1 : Γ ⊢< i > pi1 i j A B t : A) by (econstructor ; eassumption).
    assert (hp2 : Γ ⊢< j > pi2 i j A B t : B <[ (pi1 i j A B t) .. ]) by (econstructor ; eassumption).
    destruct (ih1 i hp1) as (hv1 & htv1).
    destruct (ih2 j hp2) as (hv2 & htv2).
    split.
    + constructor. 1-3: assumption.
      eapply nf_conv. 1: eassumption.
      eapply conv_subst1. 2: eassumption. apply conv_refl. assumption.
    + eapply conv_trans. 1: (eapply conv_eta_sigma ; eassumption).
      apply conv_pair. 1: assumption.
      * apply conv_refl. assumption.
      * apply conv_refl. assumption.
      * assumption.
      * assumption.
  - (* zero *)
    intros Γ t hw l ht.
    pose proof (validity_ty_ty _ _ _ _ ht) as hN.
    apply type_inv in hN. inversion hN. subst. apply lsucc_inj in lvl_eq. subst.
    split.
    + constructor. eapply validity_ty_ctx. eassumption.
    + eapply red_w_nf_conv. all: eassumption.
  - (* successor *)
    intros Γ t m v hw h ih l ht.
    pose proof (validity_ty_ty _ _ _ _ ht) as hN.
    apply type_inv in hN. inversion hN. subst. apply lsucc_inj in lvl_eq. subst.
    assert (htm : Γ ⊢< lzero > t ≡ succ m : Nat) by (eapply red_w_nf_conv ; eassumption).
    assert (hm : Γ ⊢< lzero > m : Nat).
    { pose proof (validity_conv_right _ _ _ _ _ htm) as hs. apply type_inv in hs.
      inversion hs. assumption. }
    destruct (ih lzero hm) as (hv & hmv).
    split.
    + constructor. assumption.
    + eapply conv_trans. 1: eassumption. constructor. assumption.
  - (* universe *)
    intros Γ k t k' hw l ht.
    assert (hts : Γ ⊢< l > t ≡ Sort k' : Sort k) by (eapply red_w_nf_conv ; eassumption).
    pose proof (validity_conv_right _ _ _ _ _ hts) as hs.
    apply type_inv in hs. inversion hs. subst.
    match goal with h : _ ⊢< _ > Sort k ≡ Sort _ : _ |- _ => inj h end.
    split.
    + constructor. eapply validity_ty_ctx. eassumption.
    + assumption.
  - (* unit type *)
    intros Γ k t k' hon hw l ht.
    assert (hts : Γ ⊢< l > t ≡ Unit k' : Sort k) by (eapply red_w_nf_conv ; eassumption).
    pose proof (validity_conv_right _ _ _ _ _ hts) as hs.
    apply type_inv in hs. inversion hs. subst.
    match goal with h : _ ⊢< _ > Sort k ≡ Sort _ : _ |- _ => inj h end.
    split.
    + constructor. 1: assumption. eapply validity_ty_ctx. eassumption.
    + assumption.
  - (* natural numbers *)
    intros Γ k t hw l ht.
    assert (hts : Γ ⊢< l > t ≡ Nat : Sort k) by (eapply red_w_nf_conv ; eassumption).
    pose proof (validity_conv_right _ _ _ _ _ hts) as hs.
    apply type_inv in hs. inversion hs. subst.
    match goal with h : _ ⊢< _ > Sort k ≡ Sort _ : _ |- _ => inj h end.
    split.
    + constructor. eapply validity_ty_ctx. eassumption.
    + assumption.
  - (* Π type *)
    intros Γ k t i j A B vA vB hw hA ihA hB ihB l ht.
    assert (hts : Γ ⊢< l > t ≡ Pi i j A B : Sort k) by (eapply red_w_nf_conv ; eassumption).
    pose proof (validity_conv_right _ _ _ _ _ hts) as hs.
    apply type_inv in hs. inversion hs. subst.
    match goal with h : _ ⊢< _ > Sort k ≡ Sort _ : _ |- _ => inj h end.
    destruct (ihA (lsucc i)) as (hvA & hAv). 1: assumption.
    destruct (ihB (lsucc j)) as (hvB & hBv). 1: assumption.
    split.
    + constructor. 1: assumption.
      eapply nf_conv_ctx. 1: eassumption. apply ctx_conv_ext. assumption.
    + eapply conv_trans. 1: eassumption. apply conv_pi'. all: assumption.
  - (* Σ type *)
    intros Γ k t i j A B vA vB hw hA ihA hB ihB l ht.
    assert (hts : Γ ⊢< l > t ≡ Sigma i j A B : Sort k) by (eapply red_w_nf_conv ; eassumption).
    pose proof (validity_conv_right _ _ _ _ _ hts) as hs.
    apply type_inv in hs. inversion hs. subst.
    match goal with h : _ ⊢< _ > Sort k ≡ Sort _ : _ |- _ => inj h end.
    destruct (ihA (lsucc i)) as (hvA & hAv). 1: assumption.
    destruct (ihB (lsucc j)) as (hvB & hBv). 1: assumption.
    split.
    + constructor. 1: assumption.
      eapply nf_conv_ctx. 1: eassumption. apply ctx_conv_ext. assumption.
    + eapply conv_trans. 1: eassumption. apply conv_sigma'. all: assumption.
  - (* neutral *)
    intros Γ t s n C T hC hts hs ih l ht.
    assert (hts' : Γ ⊢< l > t ≡ s : C) by (eapply red_w_nf_conv ; eassumption).
    assert (hsC : Γ ⊢< l > s : C) by (eapply validity_conv_right ; eassumption).
    destruct (sound_ne_retype _ _ _ _ _ _ (ih l C hsC) hsC) as (_ & hn & hsn).
    pose proof (validity_ty_ty _ _ _ _ ht) as hCt.
    split.
    + apply nf_ne. all: assumption.
    + eapply conv_trans. all: eassumption.
  - (* variable *)
    intros Γ x k A hx l T0 hm. via_T0 T0.
    pose proof hm as hm'. apply type_inv in hm'. inversion hm'. subst.
    destruct (var_unique _ _ _ _ _ _ hx var_in_ctx) as [-> ->].
    split. 2: split.
    + apply conv_sym. assumption.
    + eapply ne_conv. 1: (constructor ; eauto using validity_ty_ctx). apply conv_sym. assumption.
    + apply conv_refl. assumption.
  - (* application *)
    intros Γ i j A B i' j' A' B' m q n v hm ihm hq ihq l T0 ht. via_T0 T0.
    pose proof ht as ht'. apply type_inv in ht'. inversion ht'. subst. clear ht'.
    destruct (sound_ne_retype _ _ _ _ _ _ (ihm _ _ t_Wt) t_Wt) as (hPi & hn & hmn).
    destruct (pi_inj _ _ _ _ _ _ _ _ _ _ hPi) as (<- & <- & hAA & hBB).
    destruct (ihq i) as (hv & hqv). 1: (eapply type_conv ; [ eassumption | apply conv_sym ; assumption ]).
    assert (hA : Γ ⊢< lsucc i > A : Sort i) by (eapply validity_conv_left ; eassumption).
    assert (hB : Γ ,, (i , A) ⊢< lsucc j > B : Sort j) by (eapply validity_conv_left ; eassumption).
    assert (hBB' : Γ ,, (i , A') ⊢< lsucc j > B' ≡ B : Sort j).
    { apply conv_sym. eapply conv_conv_ext. 1: eassumption. assumption. }
    assert (hBq : Γ ⊢< lsucc j > B <[ q .. ] ≡ B' <[ q .. ] : Sort j).
    { eapply conv_subst1. 1: eassumption. apply conv_refl.
      eapply type_conv. 1: eassumption. apply conv_sym. assumption. }
    split. 2: split.
    + eapply conv_trans. 1: eassumption. apply conv_sym. assumption.
    + eapply ne_conv.
      * econstructor. 1,2: eassumption.
        -- eapply ne_conv. 1: eassumption. apply conv_sym. apply conv_pi'. all: assumption.
        -- assumption.
      * eapply conv_trans.
        -- eapply conv_subst1. 2: (apply conv_sym ; eassumption). apply conv_refl. assumption.
        -- eapply conv_trans. 1: eassumption. apply conv_sym. assumption.
    + eapply conv_conv. 2: (apply conv_sym ; eassumption).
      econstructor. 1: assumption.
      * apply conv_sym. assumption.
      * assumption.
      * assumption.
      * eapply conv_conv. 1: eassumption. exact hAA.
  - (* first projection *)
    intros Γ i j A B i' j' A' B' m n hm ihm l T0 ht. via_T0 T0.
    pose proof ht as ht'. apply type_inv in ht'. inversion ht'. subst. clear ht'.
    destruct (sound_ne_retype _ _ _ _ _ _ (ihm _ _ t_Wt) t_Wt) as (hSig & hn & hmn).
    destruct (sigma_inj _ _ _ _ _ _ _ _ _ _ hSig) as (<- & <- & hAA & hBB).
    assert (hA : Γ ⊢< lsucc i > A : Sort i) by (eapply validity_conv_left ; eassumption).
    assert (hB : Γ ,, (i , A) ⊢< lsucc j > B : Sort j) by (eapply validity_conv_left ; eassumption).
    assert (hBB' : Γ ,, (i , A') ⊢< lsucc j > B' ≡ B : Sort j).
    { apply conv_sym. eapply conv_conv_ext. 1: eassumption. assumption. }
    split. 2: split.
    + eapply conv_trans. 1: eassumption. apply conv_sym. assumption.
    + eapply ne_conv.
      * econstructor. 1,2: eassumption.
        eapply ne_conv. 1: eassumption. apply conv_sym. apply conv_sigma'. all: assumption.
      * eapply conv_trans. 1: eassumption. apply conv_sym. assumption.
    + eapply conv_conv. 2: (apply conv_sym ; eassumption).
      econstructor. 1: assumption.
      * apply conv_sym. assumption.
      * assumption.
      * assumption.
  - (* second projection *)
    intros Γ i j A B i' j' A' B' m n hm ihm l T0 ht. via_T0 T0.
    pose proof ht as ht'. apply type_inv in ht'. inversion ht'. subst. clear ht'.
    destruct (sound_ne_retype _ _ _ _ _ _ (ihm _ _ t_Wt) t_Wt) as (hSig & hn & hmn).
    destruct (sigma_inj _ _ _ _ _ _ _ _ _ _ hSig) as (<- & <- & hAA & hBB).
    assert (hA : Γ ⊢< lsucc i > A : Sort i) by (eapply validity_conv_left ; eassumption).
    assert (hB : Γ ,, (i , A) ⊢< lsucc j > B : Sort j) by (eapply validity_conv_left ; eassumption).
    assert (hBB' : Γ ,, (i , A') ⊢< lsucc j > B' ≡ B : Sort j).
    { apply conv_sym. eapply conv_conv_ext. 1: eassumption. assumption. }
    split. 2: split.
    + eapply conv_trans. 2: (apply conv_sym ; exact conv_ty).
      eapply conv_subst1. 1: exact hBB.
      econstructor. 1: assumption.
      * exact hAA.
      * exact hBB.
      * apply conv_refl. eapply type_conv. 1: exact t_Wt.
        apply conv_sym. apply conv_sigma'. all: assumption.
    + eapply ne_conv.
      * econstructor. 1,2: eassumption.
        eapply ne_conv. 1: eassumption. apply conv_sym. apply conv_sigma'. all: assumption.
      * eapply conv_trans. 2: (apply conv_sym ; exact conv_ty).
        eapply conv_subst1. 1: exact hBB.
        econstructor. 1: assumption.
        -- exact hAA.
        -- exact hBB.
        -- eapply conv_conv. 1: (apply conv_sym ; exact hmn).
           apply conv_sym. apply conv_sigma'. all: assumption.
    + eapply conv_conv. 2: (apply conv_sym ; eassumption).
      econstructor. 1: assumption.
      * apply conv_sym. assumption.
      * assumption.
      * assumption.
  - (* recursor *)
    intros Γ k P m a b n V v1 v2 hm ihm hP ihP ha iha hb ihb l T0 ht. via_T0 T0.
    pose proof ht as ht'. apply type_inv in ht'. inversion ht'. subst. clear ht'.
    destruct (sound_ne_retype _ _ _ _ _ _ (ihm _ _ t_Wt) t_Wt) as (_ & hn & hmn).
    destruct (ihP (lsucc k) P_Wt) as (hV' & hPV).
    destruct (iha k a_Wt) as (hv1 & hav1).
    destruct (ihb k b_Wt) as (hv2 & hbv2).
    assert (hΓ : ⊢ Γ) by (eapply validity_ty_ctx ; eassumption).
    split. 2: split.
    + apply conv_sym. assumption.
    + eapply ne_conv.
      * econstructor. 1,2: eassumption.
        -- eapply nf_conv. 1: eassumption.
           eapply conv_subst1. 1: eassumption. apply conv_refl. constructor. assumption.
        -- eapply nf_conv_ctx. 2: (apply ctx_conv_rec ; eassumption).
           eapply nf_conv. 1: eassumption. apply conv_psucc. assumption.
      * eapply conv_trans. 2: (apply conv_sym ; eassumption).
        eapply conv_subst1. 1: (apply conv_sym ; eassumption).
        apply conv_sym. assumption.
    + eapply conv_conv. 2: (apply conv_sym ; eassumption).
      econstructor. all: eassumption.
  - (* weak head normal form of the synthesised type *)
    intros Γ m n T C hm ihm hTC l T0 ht.
    destruct (ihm _ _ ht) as (hn & hmn).
    assert (hTC' : Γ ⊢< lsucc l > T ≡ C : Sort l).
    { eapply red_w_nf_conv. 2: eassumption. eapply validity_ty_ty. eapply validity_conv_left. eassumption. }
    split.
    + eapply ne_conv. all: eassumption.
    + eapply conv_conv. all: eassumption.
Qed.

(** Lemma 4.6 *)
Lemma algo_sound Γ l t v T :
  Γ ⊢< l > t : T →
  Γ ⊢ t ↘nf v : T →
  Γ ⊢nf< l > v : T ∧ Γ ⊢< l > t ≡ v : T.
Proof.
  intros ht h. eapply (proj1 algo_sound_gen). all: eassumption.
Qed.

(** ** Determinism of the algorithm (Lemma 4.7) *)

(** Two weak head normal forms of the same term are equal; when they have different
  shapes, or when one of them is a spine and the other is not, this is a
  contradiction. *)
Ltac wcontra :=
  match goal with
  | h1 : ?t ↘w ?a, h2 : ?t ↘w ?b |- _ =>
    let e := fresh "e" in
    pose proof (red_w_nf_det _ _ _ h1 h2) as e ;
    first [
      discriminate e
    | (subst ; match goal with h : _ ⊢ _ ↘ne _ : _ |- _ => solve [ inversion h ] end)
    ]
  end.

Ltac not_ntype :=
  exfalso ; match goal with h : pos_or_spine _ |- _ => inversion h as [ | | ? hsp ] ; inversion hsp end.

(** Lemma 4.7 *)
Lemma algo_det :
  (∀ Γ t v T, Γ ⊢ t ↘nf v : T → ∀ v', Γ ⊢ t ↘nf v' : T → v = v') ∧
  (∀ Γ t v C, Γ ⊢ t ↘nfw v : C → ∀ v', Γ ⊢ t ↘nfw v' : C → v = v') ∧
  (∀ Γ m n T, Γ ⊢ m ↘ne n : T → ∀ n' T', Γ ⊢ m ↘ne n' : T' → n = n' ∧ T = T') ∧
  (∀ Γ m n C, Γ ⊢ m ↘new n : C → ∀ n' C', Γ ⊢ m ↘new n' : C' → n = n' ∧ C = C').
Proof.
  apply algo_mutind.
  - (* weak head normal form of the type *)
    intros Γ t v T C hTC hw ih v' h.
    inversion h as [? ? ? ? C' hTC' hw']. subst.
    pose proof (red_w_nf_det _ _ _ hTC hTC').
    subst. auto.
  - (* Π *)
    intros Γ i j A B t v h ih v' h'.
    inversion h'. 2: not_ntype.
    subst. f_equal. auto.
  - (* unit *)
    intros Γ l t hon v' h'.
    inversion h'. 1: reflexivity.
    not_ntype.
  - (* Σ *)
    intros Γ i j A B t v1 v2 h1 ih1 h2 ih2 v' h'.
    inversion h'. 2: not_ntype.
    subst. f_equal. all: auto.
  - (* zero *)
    intros Γ t hw v' h'.
    inversion h'. all: subst. all: try wcontra.
    reflexivity.
  - (* successor *)
    intros Γ t m v hw h ih v' h'.
    inversion h'. all: subst. all: try wcontra.
    match goal with h1 : t ↘w succ _ |- _ =>
      pose proof (red_w_nf_det _ _ _ hw h1) as e ; injection e as <-
    end.
    f_equal. auto.
  - (* universe *)
    intros Γ l t k hw v' h'.
    inversion h'. all: subst. all: try wcontra.
    match goal with h1 : t ↘w Sort _ |- _ =>
      pose proof (red_w_nf_det _ _ _ hw h1) as e ; injection e as <-
    end.
    reflexivity.
  - (* unit type *)
    intros Γ l t k hon hw v' h'.
    inversion h'. all: subst. all: try wcontra.
    match goal with h1 : t ↘w Unit _ |- _ =>
      pose proof (red_w_nf_det _ _ _ hw h1) as e ; injection e as <-
    end.
    reflexivity.
  - (* natural numbers *)
    intros Γ l t hw v' h'.
    inversion h'. all: subst. all: try wcontra.
    reflexivity.
  - (* Π type *)
    intros Γ l t i j A B vA vB hw hA ihA hB ihB v' h'.
    inversion h'. all: subst. all: try wcontra.
    match goal with h1 : t ↘w Pi _ _ _ _ |- _ =>
      pose proof (red_w_nf_det _ _ _ hw h1) as e ;
      injection e as <- <- <- <-
    end.
    f_equal. all: auto.
  - (* Σ type *)
    intros Γ l t i j A B vA vB hw hA ihA hB ihB v' h'.
    inversion h'. all: subst. all: try wcontra.
    match goal with h1 : t ↘w Sigma _ _ _ _ |- _ =>
      pose proof (red_w_nf_det _ _ _ hw h1) as e ;
      injection e as <- <- <- <-
    end.
    f_equal. all: auto.
  - (* neutral *)
    intros Γ t s n C T hC hts hs ih v' h'.
    inversion h'. all: subst. all: try not_ntype. all: try wcontra.
    match goal with h1 : t ↘w ?s', h2 : _ ⊢ ?s' ↘ne _ : _ |- _ =>
      pose proof (red_w_nf_det _ _ _ hts h1) as e ; subst s'
    end.
    eapply ih. eassumption.
  - (* variable *)
    intros Γ x l A hx n' T' h'.
    inversion h'. subst.
    match goal with h : _ ∋< _ > x : _ |- _ => destruct (var_unique _ _ _ _ _ _ hx h) as [_ ->] end.
    auto.
  - (* application *)
    intros Γ i j A B i' j' A' B' m q n v hm ihm hq ihq n' T' h'.
    inversion h'. subst.
    match goal with h : _ ⊢ m ↘new _ : _ |- _ =>
      destruct (ihm _ _ h) as [<- e] ; injection e as <- <- <- <-
    end.
    match goal with h : _ ⊢ q ↘nf _ : _ |- _ => pose proof (ihq _ h) end.
    subst. auto.
  - (* first projection *)
    intros Γ i j A B i' j' A' B' m n hm ihm n' T' h'.
    inversion h'. subst.
    match goal with h : _ ⊢ m ↘new _ : _ |- _ =>
      destruct (ihm _ _ h) as [<- e] ; injection e as <- <- <- <-
    end.
    auto.
  - (* second projection *)
    intros Γ i j A B i' j' A' B' m n hm ihm n' T' h'.
    inversion h'. subst.
    match goal with h : _ ⊢ m ↘new _ : _ |- _ =>
      destruct (ihm _ _ h) as [<- e] ; injection e as <- <- <- <-
    end.
    auto.
  - (* recursor *)
    intros Γ l P m a b n V v1 v2 hm ihm hP ihP ha iha hb ihb n' T' h'.
    inversion h'. subst.
    match goal with h : _ ⊢ m ↘new _ : _ |- _ =>
      destruct (ihm _ _ h) as [<- _]
    end.
    match goal with h : _ ⊢ P ↘nf _ : _ |- _ => pose proof (ihP _ h) end.
    match goal with h : _ ⊢ a ↘nf _ : _ |- _ => pose proof (iha _ h) end.
    match goal with h : _ ⊢ b ↘nf _ : _ |- _ => pose proof (ihb _ h) end.
    subst. auto.
  - (* weak head normal form of the synthesised type *)
    intros Γ m n T C hm ihm hTC n' C' h'.
    inversion h' as [? ? ? T' ? hm' hTC']. subst.
    destruct (ihm _ _ hm') as [<- <-].
    split. 1: reflexivity.
    eapply red_w_nf_det. all: eassumption.
Qed.

(** ** Completeness (Theorem 4.8) *)

Lemma ebody_lam i j A B i' j' A' B' v :
  ebody i j A B (lam i' j' A' B' v) →w v.
Proof.
  unfold ebody. cbn.
  rewrite <- (ren_up_subst_var0 v) at 2.
  constructor.
Qed.

Theorem algo_complete_gen :
  (∀ Γ l u T0, Γ ⊢nf< l > u : T0 →
    ∀ Δ T t, ⊢ Γ ≡ Δ → Δ ⊢< lsucc l > T ≡ T0 : Sort l → Δ ⊢< l > t ≡ u : T →
    ∃ v, Δ ⊢ t ↘nf v : T ∧ erase v = erase u) ∧
  (∀ Γ l n T0, Γ ⊢ne< l > n : T0 →
    ∀ Δ T m, ⊢ Γ ≡ Δ → Δ ⊢< lsucc l > T ≡ T0 : Sort l → Δ ⊢< l > m : T → Δ ⊢ m ∼ne n →
      ∃ n'' T', Δ ⊢ m ↘ne n'' : T' ∧ erase n'' = erase n ∧ Δ ⊢< lsucc l > T' ≡ T : Sort l).
Proof.
  apply nf_mutind.
  - (* universe *)
    intros Γ l hΓ Δ T t hΓΔ hT ht.
    pose proof (whnf_sort _ _ _ _ hT) as hTw.
    assert (ht' : Δ ⊢< lsucc (lsucc l) > t ≡ Sort l : Sort (lsucc l)) by (eapply conv_conv ; eassumption).
    pose proof (whnf_sort _ _ _ _ ht') as htw.
    exists (Sort l). split.
    + econstructor. 1: eassumption. constructor. assumption.
    + reflexivity.
  - (* Π *)
    intros Γ i j A0 B0 hA0 ihA hB0 ihB Δ T t hΓΔ hT ht.
    pose proof (whnf_sort _ _ _ _ hT) as hTw.
    assert (ht' : Δ ⊢< lsucc (lmax i j) > t ≡ Pi i j A0 B0 : Sort (lmax i j)) by (eapply conv_conv ; eassumption).
    destruct (whnf_pi _ _ _ _ _ _ _ ht') as (A & B & htw & hAA & hBB).
    destruct (ihA Δ (Sort i) A hΓΔ) as (vA & hvA & hvAA).
    { apply conv_refl. constructor. eapply validity_ty_ctx. eapply validity_conv_left. eassumption. }
    { assumption. }
    destruct (ihB (Δ ,, (i , A)) (Sort j) B) as (vB & hvB & hvBB).
    { constructor. 1: assumption. apply conv_sym. eapply conv_ctx_back. all: eassumption. }
    { apply conv_refl. constructor. eapply validity_ty_ctx. eapply validity_conv_left. eassumption. }
    { assumption. }
    exists (Pi i j vA vB). split.
    + econstructor. 1: eassumption. econstructor. all: eassumption.
    + cbn. congruence.
  - (* Σ *)
    intros Γ i j A0 B0 hA0 ihA hB0 ihB Δ T t hΓΔ hT ht.
    pose proof (whnf_sort _ _ _ _ hT) as hTw.
    assert (ht' : Δ ⊢< lsucc (lmax i j) > t ≡ Sigma i j A0 B0 : Sort (lmax i j)) by (eapply conv_conv ; eassumption).
    destruct (whnf_sigma _ _ _ _ _ _ _ ht') as (A & B & htw & hAA & hBB).
    destruct (ihA Δ (Sort i) A hΓΔ) as (vA & hvA & hvAA).
    { apply conv_refl. constructor. eapply validity_ty_ctx. eapply validity_conv_left. eassumption. }
    { assumption. }
    destruct (ihB (Δ ,, (i , A)) (Sort j) B) as (vB & hvB & hvBB).
    { constructor. 1: assumption. apply conv_sym. eapply conv_ctx_back. all: eassumption. }
    { apply conv_refl. constructor. eapply validity_ty_ctx. eapply validity_conv_left. eassumption. }
    { assumption. }
    exists (Sigma i j vA vB). split.
    + econstructor. 1: eassumption. econstructor. all: eassumption.
    + cbn. congruence.
  - (* unit type *)
    intros Γ l hon hΓ Δ T t hΓΔ hT ht.
    pose proof (whnf_sort _ _ _ _ hT) as hTw.
    assert (ht' : Δ ⊢< lsucc l > t ≡ Unit l : Sort l) by (eapply conv_conv ; eassumption).
    pose proof (whnf_unit _ _ _ _ ht') as htw.
    exists (Unit l). split.
    + econstructor. 1: eassumption. constructor. all: assumption.
    + reflexivity.
  - (* natural numbers *)
    intros Γ hΓ Δ T t hΓΔ hT ht.
    pose proof (whnf_sort _ _ _ _ hT) as hTw.
    assert (ht' : Δ ⊢< lsucc lzero > t ≡ Nat : Sort lzero) by (eapply conv_conv ; eassumption).
    pose proof (whnf_nat _ _ _ ht') as htw.
    exists Nat. split.
    + econstructor. 1: eassumption. constructor. assumption.
    + reflexivity.
  - (* unit *)
    intros Γ l hon hΓ Δ T t hΓΔ hT ht.
    pose proof (whnf_unit _ _ _ _ hT) as hTw.
    exists (star l). split.
    + econstructor. 1: eassumption. constructor. assumption.
    + reflexivity.
  - (* zero *)
    intros Γ hΓ Δ T t hΓΔ hT ht.
    pose proof (whnf_nat _ _ _ hT) as hTw.
    assert (ht' : Δ ⊢< lzero > t ≡ zero : Nat) by (eapply conv_conv ; eassumption).
    exists zero. split.
    + econstructor. 1: eassumption. constructor. apply (zero_whnf _ _ ht').
    + reflexivity.
  - (* successor *)
    intros Γ v0 hv0 ih Δ T t hΓΔ hT ht.
    pose proof (whnf_nat _ _ _ hT) as hTw.
    assert (ht' : Δ ⊢< lzero > t ≡ succ v0 : Nat) by (eapply conv_conv ; eassumption).
    destruct (succ_whnf _ _ _ ht') as (s1 & hts & hs1).
    destruct (ih Δ Nat s1 hΓΔ) as (v1' & hv1' & hv1'v0).
    { apply conv_refl. constructor. eapply validity_ty_ctx. eapply validity_conv_left. eassumption. }
    { assumption. }
    exists (succ v1'). split.
    + econstructor. 1: eassumption. econstructor. all: eassumption.
    + cbn. congruence.
  - (* λ *)
    intros Γ i j A0 B0 v0 hA0 hB0 hv0 ih Δ T t hΓΔ hT ht.
    destruct (whnf_pi _ _ _ _ _ _ _ hT) as (A & B & hTw & hAA & hBB).
    assert (hTC : Δ ⊢< lsucc (lmax i j) > T ≡ Pi i j A B : Sort (lmax i j)).
    { eapply red_w_nf_conv. 2: eassumption. eapply validity_conv_left. eassumption. }
    assert (ht' : Δ ⊢< lmax i j > t ≡ lam i j A0 B0 v0 : Pi i j A B) by (eapply conv_conv ; eassumption).
    pose proof (ebody_conv _ _ _ _ _ _ _ ht') as hb.
    destruct (ih (Δ ,, (i , A)) B (ebody i j A B t)) as (v & hv & hvv0).
    { constructor. 1: assumption. apply conv_sym. eapply conv_ctx_back. all: eassumption. }
    { assumption. }
    { eapply conv_trans. 1: exact hb.
      eapply red_w_conv.
      - eapply validity_conv_right. exact hb.
      - apply ebody_lam. }
    exists (lam i j A B v). split.
    + econstructor. 1: eassumption. constructor. exact hv.
    + cbn. congruence.
  - (* pair *)
    intros Γ i j A0 B0 a b hA0 hB0 ha iha hb ihb Δ T t hΓΔ hT ht.
    destruct (whnf_sigma _ _ _ _ _ _ _ hT) as (A & B & hTw & hAA & hBB).
    assert (hTC : Δ ⊢< lsucc (lmax i j) > T ≡ Sigma i j A B : Sort (lmax i j)).
    { eapply red_w_nf_conv. 2: eassumption. eapply validity_conv_left. eassumption. }
    assert (ht' : Δ ⊢< lmax i j > t ≡ pair i j A0 B0 a b : Sigma i j A B) by (eapply conv_conv ; eassumption).
    assert (hSig : Δ ⊢< lsucc (lmax i j) > Sigma i j A B : Sort (lmax i j)).
    { eapply validity_conv_right. eassumption. }
    destruct (sigma_ty_inv _ _ _ _ _ _ hSig) as (_ & hA & hB).
    assert (hp1 : Δ ⊢< i > pi1 i j A B t ≡ a : A).
    { eapply conv_trans.
      1: (econstructor ; [ exact hA | apply conv_refl ; exact hA | apply conv_refl ; exact hB | exact ht' ]).
      eapply red_w_conv. 2: constructor.
      eapply validity_conv_right.
      econstructor ; [ exact hA | apply conv_refl ; exact hA | apply conv_refl ; exact hB | exact ht' ]. }
    destruct (iha Δ A (pi1 i j A B t) hΓΔ hAA hp1) as (v1 & hv1 & hv1a).
    assert (hp2 : Δ ⊢< j > pi2 i j A B t ≡ b : B <[ (pi1 i j A B t) .. ]).
    { eapply conv_trans.
      1: (econstructor ; [ exact hA | apply conv_refl ; exact hA | apply conv_refl ; exact hB | exact ht' ]).
      eapply red_w_conv. 2: constructor.
      eapply validity_conv_right.
      econstructor ; [ exact hA | apply conv_refl ; exact hA | apply conv_refl ; exact hB | exact ht' ]. }
    destruct (ihb Δ (B <[ (pi1 i j A B t) .. ]) (pi2 i j A B t) hΓΔ) as (v2 & hv2 & hv2b).
    { eapply conv_subst1. all: eassumption. }
    { assumption. }
    exists (pair i j A B v1 v2). split.
    + econstructor. 1: eassumption. constructor. all: assumption.
    + cbn. congruence.
  - (* neutral *)
    intros Γ l n T0 hn ihn hT0 Δ T t hΓΔ hT ht.
    destruct (neutral_type_whnf _ _ _ _ hT hT0) as (C & hTC & hC).
    destruct (spine_whnf _ _ _ _ _ (pos_or_spine_nonneg _ _ _ _ hT hT0) ht (ne_spine _ _ _ _ hn))
      as (s & hts & hsn).
    assert (hs : Δ ⊢< l > s : T).
    { eapply validity_conv_right. eapply red_w_nf_conv. 2: eassumption.
      eapply validity_conv_left. eassumption. }
    assert (hsn' : Δ ⊢ s ∼ne n).
    { apply head_cmp_spine_cmp. 2: exact hsn.
      apply (proj2 (head_cmp_spine _ _ _ hsn)). eapply ne_spine. eassumption. }
    destruct (ihn Δ T s hΓΔ hT hs hsn') as (n'' & T' & hs' & hn'' & hT').
    exists n''. split. 2: assumption.
    econstructor. 1: eassumption. eapply algow_ne. all: eassumption.
  - (* conversion *)
    intros Γ l v T0 T0' hv ih hT0 Δ T t hΓΔ hT ht.
    apply (ih Δ T t hΓΔ). 2: assumption.
    eapply conv_trans. 1: eassumption. apply conv_sym. eapply conv_in_ctx_conv. all: eassumption.
  - (* variable *)
    intros Γ x l A0 hΓ hx Δ T m hΓΔ hT hm hmn.
    inversion hmn. subst.
    pose proof hm as hm'. apply type_inv in hm'. inversion hm'. subst.
    eexists _, _. split. 1: (eapply algo_var ; eassumption).
    split. 1: reflexivity.
    apply conv_sym. assumption.
  - (* application *)
    intros Γ i j A0 B0 n1 v1 hA0 hB0 hn1 ihn1 hv1 ihv1 Δ T m hΓΔ hT hm hmn.
    inversion hmn as [| ? ? Am Bm m1 q ? ? ? ? cAm cBm cm1 cq | | | ]. subst.
    pose proof hm as hm'. apply type_inv in hm'. inversion hm'. subst. clear hm'.
    assert (hA0Δ : Δ ⊢< lsucc i > A0 : Sort i) by (eapply conv_in_ctx_ty ; eassumption).
    assert (hB0Δ : Δ ,, (i , A0) ⊢< lsucc j > B0 : Sort j).
    { eapply conv_in_ctx_ty. 2: eassumption. apply ctx_conv_cons. all: assumption. }
    assert (hPi : Δ ⊢< lsucc (lmax i j) > Pi i j Am Bm ≡ Pi i j A0 B0 : Sort (lmax i j))
      by (apply conv_pi' ; assumption).
    destruct (ihn1 Δ (Pi i j Am Bm) m1 hΓΔ hPi t_Wt cm1) as (n1'' & T1 & hm1a & an1'' & hT1).
    destruct (whnf_pi _ _ _ _ _ _ _ hT1) as (A & B & hT1w & hAA & hBB).
    assert (cqv : Δ ⊢< i > q ≡ v1 : A).
    { eapply conv_conv. 2: (apply conv_sym ; exact hAA). exact cq. }
    destruct (ihv1 Δ A q hΓΔ) as (v1'' & hqa & av1'').
    { eapply conv_trans. all: eassumption. }
    { assumption. }
    exists (app i j A B n1'' v1''), (B <[ q .. ]). split.
    + eapply algo_app. 2: eassumption. eapply algo_new_whnf. all: eassumption.
    + assert (cA : Δ ⊢< lsucc i > A0 ≡ A : Sort i).
      { apply conv_sym. eapply conv_trans. all: eassumption. }
      split.
      * cbn. congruence.
      * eapply conv_trans.
        -- eapply conv_subst1. 1: exact hBB.
           apply conv_refl. eapply type_conv. 1: eassumption.
           apply conv_sym. assumption.
        -- apply conv_sym. eapply conv_trans. 1: eassumption.
           eapply conv_subst1. 2: (apply conv_refl ; eassumption).
           apply conv_refl. assumption.
  - (* first projection *)
    intros Γ i j A0 B0 n1 hA0 hB0 hn1 ihn1 Δ T m hΓΔ hT hm hmn.
    inversion hmn as [| | ? ? Am Bm m1 ? ? ? cAm cBm cm1 | ? ? Am Bm m1 ? ? ? cAm cBm cm1 | ]. subst.
    pose proof hm as hm'. apply type_inv in hm'. inversion hm'. subst. clear hm'.
    assert (hA0Δ : Δ ⊢< lsucc i > A0 : Sort i) by (eapply conv_in_ctx_ty ; eassumption).
    assert (hB0Δ : Δ ,, (i , A0) ⊢< lsucc j > B0 : Sort j).
    { eapply conv_in_ctx_ty. 2: eassumption. apply ctx_conv_cons. all: assumption. }
    assert (hSig : Δ ⊢< lsucc (lmax i j) > Sigma i j Am Bm ≡ Sigma i j A0 B0 : Sort (lmax i j))
      by (apply conv_sigma' ; assumption).
    destruct (ihn1 Δ (Sigma i j Am Bm) m1 hΓΔ hSig t_Wt cm1) as (n1'' & T1 & hm1a & an1'' & hT1).
    destruct (whnf_sigma _ _ _ _ _ _ _ hT1) as (A & B & hT1w & hAA & hBB).
    exists (pi1 i j A B n1''), A. split.
    + eapply algo_pi1. eapply algo_new_whnf. all: eassumption.
    + assert (cA : Δ ⊢< lsucc i > A0 ≡ A : Sort i).
      { apply conv_sym. eapply conv_trans. all: eassumption. }
      split.
      * cbn. congruence.
      * eapply conv_trans. 1: (apply conv_sym ; exact cA).
        apply conv_sym. eapply conv_trans. 1: eassumption. assumption.
  - (* second projection *)
    intros Γ i j A0 B0 n1 hA0 hB0 hn1 ihn1 Δ T m hΓΔ hT hm hmn.
    inversion hmn as [| | ? ? Am Bm m1 ? ? ? cAm cBm cm1 | ? ? Am Bm m1 ? ? ? cAm cBm cm1 | ]. subst.
    pose proof hm as hm'. apply type_inv in hm'. inversion hm'. subst. clear hm'.
    assert (hA0Δ : Δ ⊢< lsucc i > A0 : Sort i) by (eapply conv_in_ctx_ty ; eassumption).
    assert (hB0Δ : Δ ,, (i , A0) ⊢< lsucc j > B0 : Sort j).
    { eapply conv_in_ctx_ty. 2: eassumption. apply ctx_conv_cons. all: assumption. }
    assert (hSig : Δ ⊢< lsucc (lmax i j) > Sigma i j Am Bm ≡ Sigma i j A0 B0 : Sort (lmax i j))
      by (apply conv_sigma' ; assumption).
    destruct (ihn1 Δ (Sigma i j Am Bm) m1 hΓΔ hSig t_Wt cm1) as (n1'' & T1 & hm1a & an1'' & hT1).
    destruct (whnf_sigma _ _ _ _ _ _ _ hT1) as (A & B & hT1w & hAA & hBB).
    exists (pi2 i j A B n1''), (B <[ (pi1 i j A B m1) .. ]). split.
    + eapply algo_pi2. eapply algo_new_whnf. all: eassumption.
    + assert (cA : Δ ⊢< lsucc i > A0 ≡ A : Sort i).
      { apply conv_sym. eapply conv_trans. all: eassumption. }
      assert (cB : Δ ,, (i , A0) ⊢< lsucc j > B0 ≡ B : Sort j).
      { apply conv_sym. eapply conv_trans.
        - eapply conv_conv_ext. 1: exact hBB. apply conv_sym. exact cA.
        - eapply conv_conv_ext. 1: exact cBm. assumption. }
      split.
      * cbn. congruence.
      * assert (hAs : Δ ⊢< lsucc i > A : Sort i) by (eapply validity_conv_left ; eassumption).
        assert (hm1 : Δ ⊢< lmax i j > m1 : Sigma i j A B).
        { eapply type_conv. 1: eassumption. apply conv_sigma'.
          - apply conv_sym. assumption.
          - apply conv_sym. eapply conv_conv_ext. 1: exact hBB. exact hAA. }
        eapply conv_trans.
        -- eapply (conv_subst1 _ _ _ _ _ _ (pi1 i j A B m1) (pi1 i j Am Bm m1)). 1: exact hBB.
           econstructor. 1: exact hAs. 1: exact hAA. 1: exact hBB.
           apply conv_refl. exact hm1.
        -- apply conv_sym. assumption.
  - (* recursor *)
    intros Γ l P0 n1 v1 v2 hP0 ihP hn1 ihn1 hv1 ihv1 hv2 ihv2 Δ T m hΓΔ hT hm hmn.
    inversion hmn as [| | | | ? Pm m1 a b ? ? ? ? cPm cm1 cav cbv]. subst.
    pose proof hm as hm'. apply type_inv in hm'. inversion hm'. subst. clear hm'.
    assert (hΓ : ⊢ Γ) by (eapply validity_ty_ctx ; eapply ne_typing ; eassumption).
    assert (hΔ : ⊢ Δ) by (eapply validity_ctx_conv_right ; eassumption).
    assert (hΓΔN : ⊢ Γ ,, (lzero , Nat) ≡ Δ ,, (lzero , Nat)).
    { apply ctx_conv_cons. 1: assumption. constructor. assumption. }
    destruct (ihn1 Δ Nat m1 hΓΔ) as (n1'' & T1 & hm1a & an1'' & hT1).
    { apply conv_refl. constructor. assumption. }
    { assumption. }
    { assumption. }
    pose proof (whnf_nat _ _ _ hT1) as hT1w.
    destruct (ihP (Δ ,, (lzero , Nat)) (Sort l) Pm hΓΔN) as (V & hPa & aV).
    { apply conv_refl. constructor. eapply validity_ty_ctx. exact P_Wt. }
    { assumption. }
    assert (cz : ∀ P P', Δ ,, (lzero , Nat) ⊢< lsucc l > P ≡ P' : Sort l →
      Δ ⊢< lsucc l > P <[ zero .. ] ≡ P' <[ zero .. ] : Sort l).
    { intros P P' hPP. eapply conv_subst1. 1: exact hPP. apply conv_refl. constructor. assumption. }
    destruct (ihv1 Δ (Pm <[ zero .. ]) a hΓΔ) as (v1'' & ha & av1'').
    { apply cz. assumption. }
    { assumption. }
    destruct (ihv2 (Δ ,, (lzero , Nat) ,, (l , Pm)) (Pm <[ psucc ]) b) as (v2'' & hb & av2'').
    { constructor. 1: assumption. apply conv_sym. eapply conv_ctx_back. all: eassumption. }
    { apply conv_psucc. assumption. }
    { assumption. }
    exists (rec l V n1'' v1'' v2''), (Pm <[ m1 .. ]). split.
    + eapply algo_rec. 2-4: eassumption. eapply algo_new_whnf. all: eassumption.
    + split.
      * cbn. congruence.
      * apply conv_sym. assumption.
  - (* conversion *)
    intros Γ l n T0 T0' hn ih hT0 Δ T m hΓΔ hT hm hmn.
    apply (ih Δ T m hΓΔ). 2,3: assumption.
    eapply conv_trans. 1: eassumption. apply conv_sym. eapply conv_in_ctx_conv. all: eassumption.
Qed.

(** Theorem 4.8 *)
Theorem algo_complete Γ l t u T :
  Γ ⊢< l > t ≡ u : T →
  Γ ⊢nf< l > u : T →
  ∃ v, Γ ⊢ t ↘nf v : T ∧ erase v = erase u.
Proof.
  intros h hu. eapply (proj1 algo_complete_gen). 1,4: eassumption.
  - apply ctx_conv_refl. eapply validity_conv_ctx. eassumption.
  - apply conv_refl. eapply validity_ty_ty. eapply validity_conv_left. eassumption.
Qed.


(** ** Uniqueness of long normal forms *)

(** Corollary 4.10, direct implication *)
Corollary long_unique Γ l v v' T :
  Γ ⊢nf< l > v : T →
  Γ ⊢nf< l > v' : T →
  Γ ⊢< l > v ≡ v' : T →
  erase v = erase v'.
Proof.
  intros hv hv' h.
  destruct (algo_complete _ _ _ _ _ (conv_refl _ _ _ _ (validity_conv_left _ _ _ _ _ h)) hv)
    as (w & hw & hwv).
  destruct (algo_complete _ _ _ _ _ h hv') as (w' & hw' & hw'v').
  pose proof (proj1 algo_det _ _ _ _ hw _ hw') as e. subst.
  congruence.
Qed.

(** Corollary 4.10 *)
Corollary erasure_conv Γ l v v' T :
  Γ ⊢nf< l > v : T →
  Γ ⊢nf< l > v' : T →
  Γ ⊢< l > v ≡ v' : T ↔ erase v = erase v'.
Proof.
  intros hv hv'. split.
  - intros h. eapply long_unique. all: eassumption.
  - intros e. eapply erase_nf. all: eassumption.
Qed.

(** ** Corollaries *)

(** Normalisation by the algorithm of a reduction-free normalisable term, used in the
  proof of Corollary 4.11. *)
Corollary algo_total Γ l t T :
    rfn Γ l t T →
    ∃ v,
      Γ ⊢ t ↘nf v : T ∧
      (∀ v', Γ ⊢ t ↘nf v' : T → v' = v) ∧
      Γ ⊢nf< l > v : T ∧ Γ ⊢< l > t ≡ v : T.
Proof.
  intros (u & hu & htu).
  pose proof (validity_conv_left _ _ _ _ _ htu) as ht.
  destruct (algo_complete _ _ _ _ _ htu hu) as (v & hv & hvu).
  destruct (algo_sound _ _ _ _ _ ht hv) as (hvnf & htv).
  exists v. split. 2: split. 3: split.
  - assumption.
  - intros v' hv'. symmetry. eapply (proj1 algo_det). all: eassumption.
  - assumption.
  - assumption.
Qed.

(** Corollary 4.11 *)
Corollary decide_conversion Γ l t t' T :
    rfn Γ l t T →
    rfn Γ l t' T →
    ∃ v v',
      Γ ⊢ t ↘nf v : T ∧ (∀ w, Γ ⊢ t ↘nf w : T → w = v) ∧
      Γ ⊢ t' ↘nf v' : T ∧ (∀ w, Γ ⊢ t' ↘nf w : T → w = v') ∧
      (Γ ⊢< l > t ≡ t' : T ↔ erase v = erase v').
Proof.
  intros ht ht'.
  destruct (algo_total _ _ _ _ ht) as (v & hv & huv & hvnf & htv).
  destruct (algo_total _ _ _ _ ht') as (v' & hv' & huv' & hvnf' & htv').
  exists v, v'. repeat split. 1-4: assumption.
  - intros h. apply (proj1 (erasure_conv _ _ _ _ _ hvnf hvnf')).
    eapply conv_trans. 1: (apply conv_sym ; eassumption).
    eapply conv_trans. 1: eassumption. assumption.
  - intros e. eapply conv_trans. 1: eassumption.
    eapply conv_trans. 1: exact (proj2 (erasure_conv _ _ _ _ _ hvnf hvnf') e).
    apply conv_sym. assumption.
Qed.

End Algorithm.

End Completeness.

End Make.
