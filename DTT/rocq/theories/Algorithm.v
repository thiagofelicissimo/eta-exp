(** * Completeness of type-directed normalisation (Section 14) *)

From Stdlib Require Import Utf8 List Arith Lia Relation_Definitions Relation_Operators
  Operators_Properties.
From DTT Require Import core unscoped Util RAsimpl AbstractRewriting Levels.
From DTT Require WeakHeadFactorisation.

Module Make (Import L : Levels).

Include WeakHeadFactorisation.Make L.


Import ListNotations.
Import CombineNotations.

Set Default Goal Selector "!".

(** ** Weak head normal forms (Section 14) *)

(** Terms without [→w]-steps, and weak head normalisation [t ↘w u]: [t →w* u] where [u]
  has no [→w]-step. *)
Definition wnf (t : term) : Prop :=
  ∀ c, ¬ t →w c.

Definition red_w_nf (t u : term) : Prop :=
  t →w* u ∧ wnf u.

Notation "t ↘w u" := (red_w_nf t u) (at level 70).

(** Weak head reduction is deterministic, so weak head normal forms are unique. *)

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

Lemma red_w_nf_det t a b :
  t ↘w a →
  t ↘w b →
  a = b.
Proof.
  intros [ha na] [hb nb]. eapply whnf_unique. all: eassumption.
Qed.

(** ** The algorithm (Definition 14.1)

  [Γ ⊢ t ↘nf v : T] means that [t] normalises to [v] at type [T], [Γ ⊢ t ↘nfw v : C] that
  [t] normalises to [v] at the weak head normal type [C], [Γ ⊢ m ↘ne n : T] that the
  spine [m] normalises to [n] and has type [T], and [Γ ⊢ m ↘new n : C] that the spine
  [m] normalises to [n] and has the weak head normal type [C]. The rules have no
  typing premises. In the rule for dependent function types, the fresh variable is
  [var 0], and the term is weakened. *)

Definition whnf_ntype (C : term) : Prop :=
  wnf C ∧ ¬ is_neg_canonical C.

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
    whnf_ntype C →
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

Lemma algo_spine :
  (∀ Γ t v T, Γ ⊢ t ↘nf v : T → True) ∧
  (∀ Γ t v C, Γ ⊢ t ↘nfw v : C → True) ∧
  (∀ Γ m n T, Γ ⊢ m ↘ne n : T → spine m) ∧
  (∀ Γ m n C, Γ ⊢ m ↘new n : C → spine m).
Proof.
  apply algo_mutind. all: intros. all: auto. all: constructor. all: assumption.
Qed.



(** ** Weak head reduction of shapes and spines *)

Lemma pred_iota_star_shape s u :
  s ⇛ι* u →
  shape s = shape u.
Proof.
  intros h. induction h as [s u h | | ]. 2: reflexivity.
  - destruct h. all: reflexivity.
  - congruence.
Qed.

Lemma shape_red_w C C' s :
  shape C = Some s →
  ¬ C →w C'.
Proof.
  intros e h. destruct h. all: discriminate.
Qed.

Lemma spine_red_w C C' :
  spine C →
  ¬ C →w C'.
Proof.
  intros h. induction h in C' |- *. all: intros hw. all: inversion hw. all: subst.
  all: try solve [ inversion h ].
  all: eapply IHh ; eassumption.
Qed.

Lemma wnf_zero : wnf zero.
Proof.
  intros c h. inversion h.
Qed.

Lemma wnf_succ m : wnf (succ m).
Proof.
  intros c h. inversion h.
Qed.

Lemma wnf_shape t s :
  shape t = Some s →
  wnf t.
Proof.
  intros e c. eapply shape_red_w. eassumption.
Qed.

Lemma wnf_spine t :
  spine t →
  wnf t.
Proof.
  intros h c. apply spine_red_w. assumption.
Qed.

Lemma pred_iota_star_spine s u :
  s ⇛ι* u →
  spine u →
  spine s.
Proof.
  intros h hu. induction hu in s, h |- *.
  all: apply pred_iota_star_inv in h ; cbn in h.
  - subst. constructor.
  - destruct h as (? & ? & ? & ? & -> & _ & _ & h & _). constructor. auto.
  - destruct h as (? & ? & ? & -> & _ & _ & h). constructor. auto.
  - destruct h as (? & ? & ? & -> & _ & _ & h). constructor. auto.
  - destruct h as (? & ? & ? & ? & -> & _ & h & _). constructor. auto.
Qed.

Section Algorithm.

Context `{HI : Injectivity}.

(** ** Weak head normal forms of types (Lemma 14.2) *)

(** Lemma 14.2(1) *)
Lemma canonical_whnf Γ l T C :
  Γ ⊢< lsucc l > T ≡ C : Sort l →
  canonical C →
  ∃ C', T ↘w C' ∧ canonical C' ∧ canonical_conv Γ C' C.
Proof.
  intros h hC.
  destruct (canonical_pred_beta _ _ _ _ h hC) as (C'' & hTC'' & hcan'' & _).
  destruct (canonical_shape _ hcan'') as (s & hC'').
  destruct (w_factorisation _ _ hTC'') as (C' & hTC' & hC'C'').
  assert (hC' : shape C' = Some s) by (rewrite (pred_iota_star_shape _ _ hC'C'') ; assumption).
  exists C'. split. 1: (split ; [ assumption | intros c ; eapply shape_red_w ; eassumption ]).
  pose proof (shape_canonical _ _ hC') as hcan.
  split. 1: assumption.
  eapply injectivity. 1,2: assumption.
  eapply conv_trans. 2: exact h.
  apply conv_sym. eapply pred_beta_star_conv.
  - eapply validity_conv_left. eassumption.
  - apply red_w_star_pred_beta_star. assumption.
Qed.

(** Lemma 14.2(2) *)
Lemma spine_whnf Γ l T V :
  Γ ⊢< lsucc l > T ≡ V : Sort l →
  spine V →
  ∃ C, T ↘w C ∧ spine C.
Proof.
  intros h hs.
  destruct (spine_pred_beta _ _ _ _ h hs) as (S' & hTS' & hS').
  destruct (w_factorisation _ _ hTS') as (C & hTC & hCS').
  assert (hCs : spine C) by (eapply pred_iota_star_spine ; eassumption).
  exists C. split. 2: assumption. split. 1: assumption.
  intros C' hC. eapply spine_red_w. all: eassumption.
Qed.

(** The types of neutral long normal forms (neutral case of the proof of Theorem 14.3). *)
Lemma neutral_type_whnf Γ l T V :
  Γ ⊢< lsucc l > T ≡ V : Sort l →
  pos_or_spine V →
  ∃ C, T ↘w C ∧ whnf_ntype C.
Proof.
  intros h hV. destruct hV as [| k | V hs].
  - destruct (canonical_whnf _ _ _ _ h ltac:(constructor)) as (C & hTC & _ & hCV).
    inversion hCV. subst. exists Nat. split. 1: assumption.
    split. 2: (intros hh ; inversion hh).
    intros C' hC'. inversion hC'.
  - destruct (canonical_whnf _ _ _ _ h ltac:(constructor)) as (C & hTC & _ & hCV).
    inversion hCV. subst. exists (Sort k). split. 1: assumption.
    split. 2: (intros hh ; inversion hh).
    intros C' hC'. inversion hC'.
  - destruct (spine_whnf _ _ _ _ h hs) as (C & hTC & hCs).
    exists C. split. 1: assumption. split. 1: apply hTC.
    intros hh. destruct hh. all: inversion hCs.
Qed.


(** ** Completeness (Theorem 14.3) *)

Lemma pred_beta_star_typing Γ l t u T :
  Γ ⊢< l > t : T →
  t ⇛β* u →
  Γ ⊢< l > u : T.
Proof.
  intros. eapply validity_conv_right. eapply pred_beta_star_conv. all: eassumption.
Qed.

Lemma conv_ctx_back Γ Δ l t u T :
  ⊢ Γ ≡ Δ →
  Δ ⊢< l > t ≡ u : T →
  Γ ⊢< l > t ≡ u : T.
Proof.
  intros hc h. eapply conv_in_ctx_conv. 2: eassumption. apply ctx_conv_sym. assumption.
Qed.

Lemma red_w_star_conv Γ l t u T :
  Γ ⊢< l > t : T →
  t →w* u →
  Γ ⊢< l > t ≡ u : T.
Proof.
  intros ht h. eapply pred_beta_star_conv. 1: eassumption.
  apply red_w_star_pred_beta_star. assumption.
Qed.

Lemma red_w_nf_conv Γ l t u T :
  Γ ⊢< l > t : T →
  t ↘w u →
  Γ ⊢< l > t ≡ u : T.
Proof.
  intros ht [h _]. eapply red_w_star_conv. all: eassumption.
Qed.

Lemma pred_iota_star_conv Γ l s u T :
  Γ ⊢< l > s : T →
  s ⇛ι* u →
  Γ ⊢< l > s ≡ u : T.
Proof.
  intros hs h. eapply pred_beta_star_conv. 1: eassumption.
  apply pred_iota_star_pred_beta_star. assumption.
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

Lemma ebody_lam i j A B i' j' A' B' v :
  ebody i j A B (lam i' j' A' B' v) →β v.
Proof.
  unfold ebody. cbn.
  rewrite <- (ren_up_subst_var0 v) at 2.
  constructor.
Qed.

(** The factorisation of a term convertible to a long normal form. *)
Lemma factorise Γ l t u T :
  Γ ⊢< l > t ≡ u : T →
  Γ ⊢nf< l > u : T →
  ∃ s v u', t →w* s ∧ s ⇛ι* v ∧ Γ ⊢< l > v ⇛η* u' : T ∧ Γ ⊢< l > u' ≈ u : T.
Proof.
  intros h hu.
  destruct (long_factorisation _ _ _ _ _ h hu) as (v & u' & htv & hvu' & hu'u).
  destruct (w_factorisation_red _ _ htv) as (s & hts & hsv).
  exists s, v, u'. repeat split. 1,2,4: assumption.
  apply red_eta_star_peta_star. assumption.
Qed.

Theorem algo_complete_gen :
  (∀ Γ l u T0, Γ ⊢nf< l > u : T0 →
    ∀ Δ T t, ⊢ Γ ≡ Δ → Δ ⊢< lsucc l > T ≡ T0 : Sort l → Δ ⊢< l > t ≡ u : T →
    ∃ v, Δ ⊢ t ↘nf v : T ∧ Δ ⊢< l > v ≈ u : T) ∧
  (∀ Γ l n T0, Γ ⊢ne< l > n : T0 →
    ∀ Δ T m w n', ⊢ Γ ≡ Δ → Δ ⊢< lsucc l > T ≡ T0 : Sort l → Δ ⊢< l > m : T →
      m ⇛ι* w → Δ ⊢< l > w ⇛η* n' : T → Δ ⊢< l > n' ≈ n : T →
      ∃ n'' T', Δ ⊢ m ↘ne n'' : T' ∧ Δ ⊢< l > n'' ≈ n : T ∧ Δ ⊢< lsucc l > T' ≡ T : Sort l).
Proof.
  apply nf_mutind.
  - (* universe *)
    intros Γ l hΓ Δ T t hΓΔ hT ht.
    pose proof (whnf_sort _ _ _ _ hT) as hTw.
    assert (ht' : Δ ⊢< lsucc (lsucc l) > t ≡ Sort l : Sort (lsucc l)) by (eapply conv_conv ; eassumption).
    pose proof (whnf_sort _ _ _ _ ht') as htw.
    exists (Sort l). split.
    + econstructor. 1: eassumption. constructor. assumption.
    + apply annirr_refl. eapply validity_conv_right. eassumption.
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
    + eapply annirr_conv_ty_sym. 2: eassumption.
      eapply ai_pi_at. 2,3: eassumption.
      eapply conv_trans. 1: eassumption. apply conv_sym. apply annirr_conv. assumption.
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
    + eapply annirr_conv_ty_sym. 2: eassumption.
      eapply ai_sigma_at. 2,3: eassumption.
      eapply conv_trans. 1: eassumption. apply conv_sym. apply annirr_conv. assumption.
  - (* unit type *)
    intros Γ l hΓ Δ T t hΓΔ hT ht.
    pose proof (whnf_sort _ _ _ _ hT) as hTw.
    assert (ht' : Δ ⊢< lsucc l > t ≡ Unit l : Sort l) by (eapply conv_conv ; eassumption).
    pose proof (whnf_unit _ _ _ _ ht') as htw.
    exists (Unit l). split.
    + econstructor. 1: eassumption. constructor. assumption.
    + apply annirr_refl. eapply validity_conv_right. eassumption.
  - (* natural numbers *)
    intros Γ hΓ Δ T t hΓΔ hT ht.
    pose proof (whnf_sort _ _ _ _ hT) as hTw.
    assert (ht' : Δ ⊢< lsucc lzero > t ≡ Nat : Sort lzero) by (eapply conv_conv ; eassumption).
    pose proof (whnf_nat _ _ _ ht') as htw.
    exists Nat. split.
    + econstructor. 1: eassumption. constructor. assumption.
    + apply annirr_refl. eapply validity_conv_right. eassumption.
  - (* unit *)
    intros Γ l hΓ Δ T t hΓΔ hT ht.
    pose proof (whnf_unit _ _ _ _ hT) as hTw.
    exists (star l). split.
    + econstructor. 1: eassumption. constructor.
    + apply annirr_refl. eapply validity_conv_right. eassumption.
  - (* zero *)
    intros Γ hΓ Δ T t hΓΔ hT ht.
    pose proof (whnf_nat _ _ _ hT) as hTw.
    destruct (factorise _ _ _ _ _ ht) as (s & v & u' & hts & hsv & hvu' & hu').
    { eapply nf_conv. 1: (constructor ; eapply validity_ty_ctx ; eapply validity_conv_left ; eassumption).
      apply conv_sym. assumption. }
    pose proof (ai_atom_inv _ _ _ _ _ (annirr_sym _ _ _ _ _ hu')) as e. cbn in e. subst.
    pose proof (peta_star_inv_zero _ _ _ _ hvu'). subst.
    apply pred_iota_star_inv in hsv. cbn in hsv. subst.
    exists zero. split.
    + econstructor. 1: eassumption. constructor. split. 1: assumption. apply wnf_zero.
    + apply annirr_refl. eapply validity_conv_right. eassumption.
  - (* successor *)
    intros Γ v0 hv0 ih Δ T t hΓΔ hT ht.
    pose proof (whnf_nat _ _ _ hT) as hTw.
    assert (hv0' : Δ ⊢nf< lzero > v0 : Nat) by (eapply nf_conv_ctx ; eassumption).
    destruct (factorise _ _ _ _ _ ht) as (s & v & u' & hts & hsv & hvu' & hu').
    { eapply nf_conv. 1: (constructor ; eassumption). apply conv_sym. assumption. }
    destruct (ai_succ_inv _ _ _ _ _ (annirr_sym _ _ _ _ _ hu')) as (u1 & -> & hu1 & _ & _).
    destruct (peta_star_inv_succ _ _ _ _ _ hvu') as (v1 & -> & hv1).
    apply pred_iota_star_inv in hsv. cbn in hsv. destruct hsv as (s1 & -> & hs1).
    assert (hs : Δ ⊢< lzero > succ s1 : T).
    { eapply validity_conv_right. eapply red_w_star_conv. 2: eassumption.
      eapply validity_conv_left. eassumption. }
    assert (hs1t : Δ ⊢< lzero > s1 : Nat).
    { apply type_inv in hs. inversion hs. assumption. }
    destruct (ih Δ Nat s1 hΓΔ) as (v1' & hv1' & hv1'v0).
    { apply conv_refl. constructor. eapply validity_ty_ctx. eassumption. }
    { eapply conv_trans. 1: (eapply pred_beta_star_conv ; eassumption).
      eapply conv_trans.
      - eapply peta_star_conv. 2: eassumption.
        eapply pred_beta_star_typing. all: eassumption.
      - apply conv_sym. apply annirr_conv. assumption. }
    exists (succ v1'). split.
    + econstructor. 1: eassumption. econstructor. 2: eassumption.
      split. 1: assumption. apply wnf_succ.
    + eapply annirr_conv_ty_sym. 2: eassumption. constructor. assumption.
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
      eapply red_beta_star_conv.
      - eapply validity_conv_right. exact hb.
      - apply rt_step. apply ebody_lam. }
    exists (lam i j A B v). split.
    + econstructor. 1: eassumption. constructor. exact hv.
    + eapply annirr_conv_ty_sym. 2: eassumption.
      eapply ai_lam_at.
      * apply conv_refl. eapply validity_conv_left. eassumption.
      * apply conv_refl. eapply validity_conv_left. eassumption.
      * assumption.
      * assumption.
      * assumption.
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
      eapply red_beta_star_conv. 2: (apply rt_step ; constructor).
      eapply validity_conv_right.
      econstructor ; [ exact hA | apply conv_refl ; exact hA | apply conv_refl ; exact hB | exact ht' ]. }
    destruct (iha Δ A (pi1 i j A B t) hΓΔ hAA hp1) as (v1 & hv1 & hv1a).
    assert (hp2 : Δ ⊢< j > pi2 i j A B t ≡ b : B <[ (pi1 i j A B t) .. ]).
    { eapply conv_trans.
      1: (econstructor ; [ exact hA | apply conv_refl ; exact hA | apply conv_refl ; exact hB | exact ht' ]).
      eapply red_beta_star_conv. 2: (apply rt_step ; constructor).
      eapply validity_conv_right.
      econstructor ; [ exact hA | apply conv_refl ; exact hA | apply conv_refl ; exact hB | exact ht' ]. }
    destruct (ihb Δ (B <[ (pi1 i j A B t) .. ]) (pi2 i j A B t) hΓΔ) as (v2 & hv2 & hv2b).
    { eapply conv_subst1. all: eassumption. }
    { assumption. }
    exists (pair i j A B v1 v2). split.
    + econstructor. 1: eassumption. constructor. all: assumption.
    + eapply annirr_conv_ty_sym. 2: eassumption.
      assert (hv1' : Δ ⊢< i > v1 ≡ pi1 i j A B t : A).
      { eapply conv_trans. 1: (apply annirr_conv ; eassumption). apply conv_sym. assumption. }
      eapply (ai_pair_at _ _ _ A B v1).
      * apply conv_refl. assumption.
      * apply conv_refl. assumption.
      * assumption.
      * assumption.
      * apply conv_refl. eapply validity_conv_left. eassumption.
      * assumption.
      * eapply annirr_conv_ty_sym. 1: eassumption.
        eapply conv_subst1. 2: exact hv1'. apply conv_refl. assumption.
  - (* neutral *)
    intros Γ l n T0 hn ihn hT0 Δ T t hΓΔ hT ht.
    destruct (neutral_type_whnf _ _ _ _ hT hT0) as (C & hTC & hC).
    assert (hn' : Δ ⊢ne< l > n : T).
    { eapply ne_conv. 1: (eapply ne_conv_ctx ; eassumption). apply conv_sym. assumption. }
    destruct (factorise _ _ _ _ _ ht) as (s & v & n' & hts & hsv & hvn' & hn'n).
    { eapply nf_conv. 2: (apply conv_sym ; eassumption).
      apply nf_ne. 2: assumption. eapply ne_conv_ctx. all: eassumption. }
    assert (hs : Δ ⊢< l > s : T).
    { eapply validity_conv_right. eapply red_w_star_conv. 2: eassumption.
      eapply validity_conv_left. eassumption. }
    destruct (ihn Δ T s v n' hΓΔ hT hs hsv hvn' hn'n) as (n'' & T' & hs' & hn'' & hT').
    exists n''. split. 2: assumption.
    econstructor. 1: eassumption. eapply algow_ne. 1: assumption. 2: eassumption.
    split. 1: assumption. apply wnf_spine. eapply (proj1 (proj2 (proj2 algo_spine))). eassumption.
  - (* conversion *)
    intros Γ l v T0 T0' hv ih hT0 Δ T t hΓΔ hT ht.
    apply (ih Δ T t hΓΔ). 2: assumption.
    eapply conv_trans. 1: eassumption. apply conv_sym. eapply conv_in_ctx_conv. all: eassumption.
  - (* variable *)
    intros Γ x l A0 hΓ hx Δ T m w n' hΓΔ hT hm hmw hwn hn'.
    pose proof (ai_var_inv _ _ _ _ _ (annirr_sym _ _ _ _ _ hn')). subst.
    pose proof (peta_star_inv_var _ _ _ _ _ hwn). subst.
    apply pred_iota_star_inv in hmw. cbn in hmw. subst.
    pose proof hm as hm'. apply type_inv in hm'. inversion hm'. subst.
    eexists _, _. split. 1: (eapply algo_var ; eassumption).
    split. 1: (apply annirr_refl ; assumption).
    apply conv_sym. assumption.
  - (* application *)
    intros Γ i j A0 B0 n1 v1 hA0 hB0 hn1 ihn1 hv1 ihv1 Δ T m w n' hΓΔ hT hm hmw hwn hn'.
    destruct (ai_app_inv _ _ _ _ _ _ _ _ _ _ (annirr_sym _ _ _ _ _ hn'))
      as (A0' & B0' & n1' & v1' & -> & cA0 & cB0 & an1 & av1 & _ & _).
    destruct (peta_star_inv_app _ _ _ _ _ _ _ _ _ _ hwn)
      as (Aw & Bw & w1 & w2 & -> & eAw & eBw & ew1 & ew2).
    apply pred_iota_star_inv in hmw. cbn in hmw.
    destruct hmw as (Am & Bm & m1 & q & -> & rAm & rBm & rm1 & rq).
    pose proof hm as hm'. apply type_inv in hm'. inversion hm'. subst. clear hm'.
    assert (hA0Δ : Δ ⊢< lsucc i > A0 : Sort i) by (eapply conv_in_ctx_ty ; eassumption).
    assert (hB0Δ : Δ ,, (i , A0) ⊢< lsucc j > B0 : Sort j).
    { eapply conv_in_ctx_ty. 2: eassumption. apply ctx_conv_cons. all: assumption. }
    assert (cAmw : Δ ⊢< lsucc i > Am ≡ Aw : Sort i) by (eapply pred_beta_star_conv ; eassumption).
    assert (cAm : Δ ⊢< lsucc i > Am ≡ A0 : Sort i).
    { eapply conv_trans. 1: exact cAmw. eapply conv_trans.
      - eapply peta_star_conv. 2: eassumption. eapply validity_conv_right. exact cAmw.
      - apply conv_sym. assumption. }
    assert (cBmw : Δ ,, (i , Am) ⊢< lsucc j > Bm ≡ Bw : Sort j) by (eapply pred_beta_star_conv ; eassumption).
    assert (cBm : Δ ,, (i , Am) ⊢< lsucc j > Bm ≡ B0 : Sort j).
    { eapply conv_trans. 1: exact cBmw. eapply conv_trans.
      - eapply conv_conv_ext. 2: (apply conv_sym ; exact cAmw).
        eapply peta_star_conv. 2: eassumption.
        eapply ty_conv_ext. 2: exact cAmw. eapply validity_conv_right. exact cBmw.
      - eapply conv_conv_ext. 2: (apply conv_sym ; exact cAm). apply conv_sym. assumption. }
    assert (hPi : Δ ⊢< lsucc (lmax i j) > Pi i j Am Bm ≡ Pi i j A0 B0 : Sort (lmax i j))
      by (apply conv_pi' ; assumption).
    assert (hPiw : Δ ⊢< lsucc (lmax i j) > Pi i j Aw Bw ≡ Pi i j Am Bm : Sort (lmax i j)).
    { apply conv_sym. apply conv_pi'. 1: assumption. assumption. }
    destruct (ihn1 Δ (Pi i j Am Bm) m1 w1 n1' hΓΔ hPi t_Wt rm1) as (n1'' & T1 & hm1a & an1'' & hT1).
    { eapply peta_star_conv_ty. all: eassumption. }
    { eapply annirr_conv_ty_sym. 2: exact hPi. apply annirr_sym. assumption. }
    destruct (whnf_pi _ _ _ _ _ _ _ hT1) as (A & B & hT1w & hAA & hBB).
    assert (cqv : Δ ⊢< i > q ≡ v1 : A).
    { eapply conv_conv. 2: (apply conv_sym ; exact hAA).
      assert (cqw : Δ ⊢< i > q ≡ w2 : Am) by (eapply pred_beta_star_conv ; eassumption).
      eapply conv_trans. 1: exact cqw. eapply conv_trans.
      - eapply conv_conv. 2: (apply conv_sym ; exact cAmw).
        eapply peta_star_conv. 2: eassumption.
        eapply type_conv. 2: exact cAmw. eapply validity_conv_right. exact cqw.
      - eapply conv_conv. 2: (apply conv_sym ; exact cAm).
        apply conv_sym. apply annirr_conv. assumption. }
    destruct (ihv1 Δ A q hΓΔ) as (v1'' & hqa & av1'').
    { eapply conv_trans. all: eassumption. }
    { assumption. }
    exists (app i j A B n1'' v1''), (B <[ q .. ]). split.
    + eapply algo_app. 2: eassumption. eapply algo_new_whnf. all: eassumption.
    + assert (cA : Δ ⊢< lsucc i > A0 ≡ A : Sort i).
      { apply conv_sym. eapply conv_trans. all: eassumption. }
      split.
      * eapply annirr_conv_ty_sym. 2: exact hT.
        eapply (ai_app_at _ _ _ A0 B0 v1).
        -- exact cA.
        -- apply conv_sym. eapply conv_trans.
           ++ eapply conv_conv_ext. 1: exact hBB. apply conv_sym. exact cA.
           ++ eapply conv_conv_ext. 1: exact cBm. assumption.
        -- apply conv_refl. assumption.
        -- apply conv_refl. assumption.
        -- apply conv_sym. eapply conv_conv. 2: (apply conv_sym ; exact cA).
           apply annirr_conv. assumption.
        -- eapply annirr_conv_ty. 1: eassumption. assumption.
        -- eapply annirr_conv_ty. 1: eassumption. apply conv_sym. assumption.
      * eapply conv_trans.
        -- eapply conv_subst1. 1: exact hBB.
           apply conv_refl. eapply type_conv. 1: eassumption.
           apply conv_sym. assumption.
        -- apply conv_sym. eapply conv_trans. 1: eassumption.
           eapply conv_subst1. 2: (apply conv_refl ; eassumption).
           apply conv_refl. assumption.
  - (* first projection *)
    intros Γ i j A0 B0 n1 hA0 hB0 hn1 ihn1 Δ T m w n' hΓΔ hT hm hmw hwn hn'.
    destruct (ai_pi1_inv _ _ _ _ _ _ _ _ _ (annirr_sym _ _ _ _ _ hn'))
      as (A0' & B0' & n1' & -> & cA0 & cB0 & an1 & _ & _).
    destruct (peta_star_inv_pi1 _ _ _ _ _ _ _ _ _ hwn)
      as (Aw & Bw & w1 & -> & eAw & eBw & ew1).
    apply pred_iota_star_inv in hmw. cbn in hmw.
    destruct hmw as (Am & Bm & m1 & -> & rAm & rBm & rm1).
    pose proof hm as hm'. apply type_inv in hm'. inversion hm'. subst. clear hm'.
    assert (hA0Δ : Δ ⊢< lsucc i > A0 : Sort i) by (eapply conv_in_ctx_ty ; eassumption).
    assert (hB0Δ : Δ ,, (i , A0) ⊢< lsucc j > B0 : Sort j).
    { eapply conv_in_ctx_ty. 2: eassumption. apply ctx_conv_cons. all: assumption. }
    assert (cAmw : Δ ⊢< lsucc i > Am ≡ Aw : Sort i) by (eapply pred_beta_star_conv ; eassumption).
    assert (cAm : Δ ⊢< lsucc i > Am ≡ A0 : Sort i).
    { eapply conv_trans. 1: exact cAmw. eapply conv_trans.
      - eapply peta_star_conv. 2: eassumption. eapply validity_conv_right. exact cAmw.
      - apply conv_sym. assumption. }
    assert (cBmw : Δ ,, (i , Am) ⊢< lsucc j > Bm ≡ Bw : Sort j) by (eapply pred_beta_star_conv ; eassumption).
    assert (cBm : Δ ,, (i , Am) ⊢< lsucc j > Bm ≡ B0 : Sort j).
    { eapply conv_trans. 1: exact cBmw. eapply conv_trans.
      - eapply conv_conv_ext. 2: (apply conv_sym ; exact cAmw).
        eapply peta_star_conv. 2: eassumption.
        eapply ty_conv_ext. 2: exact cAmw. eapply validity_conv_right. exact cBmw.
      - eapply conv_conv_ext. 2: (apply conv_sym ; exact cAm). apply conv_sym. assumption. }
    assert (hSig : Δ ⊢< lsucc (lmax i j) > Sigma i j Am Bm ≡ Sigma i j A0 B0 : Sort (lmax i j))
      by (apply conv_sigma' ; assumption).
    assert (hSigw : Δ ⊢< lsucc (lmax i j) > Sigma i j Aw Bw ≡ Sigma i j Am Bm : Sort (lmax i j)).
    { apply conv_sym. apply conv_sigma'. 1: assumption. assumption. }
    destruct (ihn1 Δ (Sigma i j Am Bm) m1 w1 n1' hΓΔ hSig t_Wt rm1) as (n1'' & T1 & hm1a & an1'' & hT1).
    { eapply peta_star_conv_ty. all: eassumption. }
    { eapply annirr_conv_ty_sym. 2: exact hSig. apply annirr_sym. assumption. }
    destruct (whnf_sigma _ _ _ _ _ _ _ hT1) as (A & B & hT1w & hAA & hBB).
    exists (pi1 i j A B n1''), A. split.
    + eapply algo_pi1. eapply algo_new_whnf. all: eassumption.
    + assert (cA : Δ ⊢< lsucc i > A0 ≡ A : Sort i).
      { apply conv_sym. eapply conv_trans. all: eassumption. }
      split.
      * eapply annirr_conv_ty_sym. 2: exact hT.
        eapply (ai_pi1_at _ _ _ A0 B0).
        -- exact cA.
        -- apply conv_sym. eapply conv_trans.
           ++ eapply conv_conv_ext. 1: exact hBB. apply conv_sym. exact cA.
           ++ eapply conv_conv_ext. 1: exact cBm. assumption.
        -- apply conv_refl. assumption.
        -- apply conv_refl. assumption.
        -- eapply annirr_conv_ty. 1: eassumption. assumption.
      * eapply conv_trans. 1: (apply conv_sym ; exact cA).
        apply conv_sym. eapply conv_trans. 1: eassumption. assumption.
  - (* second projection *)
    intros Γ i j A0 B0 n1 hA0 hB0 hn1 ihn1 Δ T m w n' hΓΔ hT hm hmw hwn hn'.
    destruct (ai_pi2_inv _ _ _ _ _ _ _ _ _ (annirr_sym _ _ _ _ _ hn'))
      as (A0' & B0' & n1' & -> & cA0 & cB0 & an1 & _ & _).
    destruct (peta_star_inv_pi2 _ _ _ _ _ _ _ _ _ hwn)
      as (Aw & Bw & w1 & -> & eAw & eBw & ew1).
    apply pred_iota_star_inv in hmw. cbn in hmw.
    destruct hmw as (Am & Bm & m1 & -> & rAm & rBm & rm1).
    pose proof hm as hm'. apply type_inv in hm'. inversion hm'. subst. clear hm'.
    assert (hA0Δ : Δ ⊢< lsucc i > A0 : Sort i) by (eapply conv_in_ctx_ty ; eassumption).
    assert (hB0Δ : Δ ,, (i , A0) ⊢< lsucc j > B0 : Sort j).
    { eapply conv_in_ctx_ty. 2: eassumption. apply ctx_conv_cons. all: assumption. }
    assert (cAmw : Δ ⊢< lsucc i > Am ≡ Aw : Sort i) by (eapply pred_beta_star_conv ; eassumption).
    assert (cAm : Δ ⊢< lsucc i > Am ≡ A0 : Sort i).
    { eapply conv_trans. 1: exact cAmw. eapply conv_trans.
      - eapply peta_star_conv. 2: eassumption. eapply validity_conv_right. exact cAmw.
      - apply conv_sym. assumption. }
    assert (cBmw : Δ ,, (i , Am) ⊢< lsucc j > Bm ≡ Bw : Sort j) by (eapply pred_beta_star_conv ; eassumption).
    assert (cBm : Δ ,, (i , Am) ⊢< lsucc j > Bm ≡ B0 : Sort j).
    { eapply conv_trans. 1: exact cBmw. eapply conv_trans.
      - eapply conv_conv_ext. 2: (apply conv_sym ; exact cAmw).
        eapply peta_star_conv. 2: eassumption.
        eapply ty_conv_ext. 2: exact cAmw. eapply validity_conv_right. exact cBmw.
      - eapply conv_conv_ext. 2: (apply conv_sym ; exact cAm). apply conv_sym. assumption. }
    assert (hSig : Δ ⊢< lsucc (lmax i j) > Sigma i j Am Bm ≡ Sigma i j A0 B0 : Sort (lmax i j))
      by (apply conv_sigma' ; assumption).
    assert (hSigw : Δ ⊢< lsucc (lmax i j) > Sigma i j Aw Bw ≡ Sigma i j Am Bm : Sort (lmax i j)).
    { apply conv_sym. apply conv_sigma'. 1: assumption. assumption. }
    destruct (ihn1 Δ (Sigma i j Am Bm) m1 w1 n1' hΓΔ hSig t_Wt rm1) as (n1'' & T1 & hm1a & an1'' & hT1).
    { eapply peta_star_conv_ty. all: eassumption. }
    { eapply annirr_conv_ty_sym. 2: exact hSig. apply annirr_sym. assumption. }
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
      * eapply annirr_conv_ty_sym. 2: exact hT.
        eapply (ai_pi2_at _ _ _ A0 B0 n1).
        -- exact cA.
        -- exact cB.
        -- apply conv_refl. assumption.
        -- apply conv_refl. assumption.
        -- apply conv_sym. eapply conv_conv. 2: exact hSig.
           apply annirr_conv. eapply annirr_conv_ty. 1: eassumption. apply conv_refl.
           eapply validity_conv_left. exact hSig.
        -- eapply annirr_conv_ty. 1: eassumption. assumption.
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
    intros Γ l P0 n1 v1 v2 hP0 ihP hn1 ihn1 hv1 ihv1 hv2 ihv2 Δ T m w n' hΓΔ hT hm hmw hwn hn'.
    destruct (ai_rec_inv _ _ _ _ _ _ _ _ _ (annirr_sym _ _ _ _ _ hn'))
      as (P0' & n1' & v1' & v2' & -> & aP & an1 & av1 & av2 & _ & _).
    destruct (peta_star_inv_rec _ _ _ _ _ _ _ _ _ hwn)
      as (Pw & w1 & aw & bw & -> & eP & ew1 & ea & eb).
    apply pred_iota_star_inv in hmw. cbn in hmw.
    destruct hmw as (Pm & m1 & a & b & -> & rP & rm1 & ra & rb).
    pose proof hm as hm'. apply type_inv in hm'. inversion hm'. subst. clear hm'.
    assert (hΓ : ⊢ Γ) by (eapply validity_ty_ctx ; eapply ne_typing ; eassumption).
    assert (hΔ : ⊢ Δ) by (eapply validity_ctx_conv_right ; eassumption).
    assert (hΓΔN : ⊢ Γ ,, (lzero , Nat) ≡ Δ ,, (lzero , Nat)).
    { apply ctx_conv_cons. 1: assumption. constructor. assumption. }
    assert (cPmw : Δ ,, (lzero , Nat) ⊢< lsucc l > Pm ≡ Pw : Sort l) by (eapply pred_beta_star_conv ; eassumption).
    assert (cPm : Δ ,, (lzero , Nat) ⊢< lsucc l > Pm ≡ P0 : Sort l).
    { eapply conv_trans. 1: exact cPmw. eapply conv_trans.
      - eapply peta_star_conv. 2: eassumption. eapply validity_conv_right. exact cPmw.
      - apply conv_sym. apply annirr_conv. assumption. }
    destruct (ihn1 Δ Nat m1 w1 n1' hΓΔ) as (n1'' & T1 & hm1a & an1'' & hT1).
    { apply conv_refl. constructor. assumption. }
    { assumption. }
    { assumption. }
    { assumption. }
    { apply annirr_sym. assumption. }
    pose proof (whnf_nat _ _ _ hT1) as hT1w.
    destruct (ihP (Δ ,, (lzero , Nat)) (Sort l) Pm hΓΔN) as (V & hPa & aV).
    { apply conv_refl. constructor. eapply validity_ty_ctx. exact P_Wt. }
    { assumption. }
    assert (cz : ∀ P P', Δ ,, (lzero , Nat) ⊢< lsucc l > P ≡ P' : Sort l →
      Δ ⊢< lsucc l > P <[ zero .. ] ≡ P' <[ zero .. ] : Sort l).
    { intros P P' hPP. eapply conv_subst1. 1: exact hPP. apply conv_refl. constructor. assumption. }
    assert (cav : Δ ⊢< l > a ≡ v1 : Pm <[ zero .. ]).
    { assert (caw : Δ ⊢< l > a ≡ aw : Pm <[ zero .. ]) by (eapply pred_beta_star_conv ; eassumption).
      eapply conv_trans. 1: exact caw. eapply conv_trans.
      - eapply conv_conv. 2: (apply cz ; apply conv_sym ; exact cPmw).
        eapply peta_star_conv. 2: eassumption.
        eapply type_conv. 2: (apply cz ; exact cPmw). eapply validity_conv_right. exact caw.
      - eapply conv_conv. 2: (apply cz ; apply conv_sym ; exact cPm).
        apply conv_sym. apply annirr_conv. assumption. }
    destruct (ihv1 Δ (Pm <[ zero .. ]) a hΓΔ) as (v1'' & ha & av1'').
    { apply cz. assumption. }
    { assumption. }
    assert (cbv : Δ ,, (lzero , Nat) ,, (l , Pm) ⊢< l > b ≡ v2 : Pm <[ psucc ]).
    { assert (cbw : Δ ,, (lzero , Nat) ,, (l , Pm) ⊢< l > b ≡ bw : Pm <[ psucc ])
        by (eapply pred_beta_star_conv ; eassumption).
      eapply conv_trans. 1: exact cbw. eapply conv_trans.
      - eapply peta_star_conv. 1: (eapply validity_conv_right ; exact cbw).
        eapply peta_star_conv_ty.
        + eapply peta_star_ext. 1: eassumption. apply conv_sym. assumption.
        + apply conv_sym. apply conv_psucc. assumption.
      - eapply conv_conv.
        + eapply conv_conv_ext. 2: (apply conv_sym ; exact cPm).
          apply conv_sym. apply annirr_conv. exact av2.
        + apply conv_sym. apply conv_psucc. assumption. }
    destruct (ihv2 (Δ ,, (lzero , Nat) ,, (l , Pm)) (Pm <[ psucc ]) b) as (v2'' & hb & av2'').
    { constructor. 1: assumption. apply conv_sym. eapply conv_ctx_back. all: eassumption. }
    { apply conv_psucc. assumption. }
    { assumption. }
    exists (rec l V n1'' v1'' v2''), (Pm <[ m1 .. ]). split.
    + eapply algo_rec. 2-4: eassumption. eapply algo_new_whnf. all: eassumption.
    + split.
      * eapply annirr_conv_ty_sym. 2: exact hT.
        assert (hP0Δ : Δ ,, (lzero , Nat) ⊢< lsucc l > P0 : Sort l).
        { eapply validity_conv_right. exact cPm. }
        eapply (ai_rec_at _ _ P0 n1).
        -- apply conv_sym. apply annirr_conv. assumption.
        -- apply conv_sym. apply annirr_conv. assumption.
        -- assumption.
        -- assumption.
        -- eapply annirr_conv_ty. 1: eassumption. apply cz. assumption.
        -- eapply annirr_conv_ty_in_ctx.
           ++ eapply annirr_conv_ty. 1: eassumption. eapply conv_psucc. assumption.
           ++ assumption.
      * apply conv_sym. assumption.
  - (* conversion *)
    intros Γ l n T0 T0' hn ih hT0 Δ T m w n' hΓΔ hT hm hmw hwn hn'.
    apply (ih Δ T m w n' hΓΔ). 2-5: assumption.
    eapply conv_trans. 1: eassumption. apply conv_sym. eapply conv_in_ctx_conv. all: eassumption.
Qed.

(** Theorem 14.3 *)
Theorem algo_complete Γ l t u T :
  Γ ⊢< l > t ≡ u : T →
  Γ ⊢nf< l > u : T →
  ∃ v, Γ ⊢ t ↘nf v : T ∧ Γ ⊢< l > v ≈ u : T.
Proof.
  intros h hu. eapply (proj1 algo_complete_gen). 1,4: eassumption.
  - apply ctx_conv_refl. eapply validity_conv_ctx. eassumption.
  - apply conv_refl. eapply validity_ty_ty. eapply validity_conv_left. eassumption.
Qed.


(** ** Soundness (Lemma 14.5) *)

Lemma ebody_typing Γ i j A B t :
  Γ ⊢< lmax i j > t : Pi i j A B →
  Γ ,, (i , A) ⊢< j > ebody i j A B t : B.
Proof.
  intros h. eapply validity_conv_left. apply ebody_conv. apply conv_refl. assumption.
Qed.

Definition intro_head (t : term) : Prop :=
  match t with
  | lam _ _ _ _ _ | pair _ _ _ _ _ _ | star _ | zero | succ _ => True
  | _ => False
  end.

(** A well-typed term without [→w]-steps is a spine, a type former or an
  introduction. *)
Lemma wnf_typed Γ l t T :
  Γ ⊢< l > t : T →
  (∀ c, ¬ t →w c) →
  spine t ∨ (∃ s, shape t = Some s) ∨ intro_head t.
Proof.
  induction t in Γ, l, T |- *. all: intros ht hw.
  all: try solve [ left ; constructor ].
  all: try solve [ right ; left ; eexists ; reflexivity ].
  all: try solve [ right ; right ; exact I ].
  all: pose proof ht as ht' ; apply type_inv in ht' ; inversion ht' ; subst.
  all: left ; constructor.
  all: match goal with
    | hm : _ ⊢< _ > ?m : _, IH : ∀ _ _ _, _ ⊢< _ > ?m : _ → _ |- spine ?m =>
      assert (hwm : ∀ c, ¬ m →w c) by (intros c hc ; eapply hw ; econstructor ; exact hc) ;
      destruct (IH _ _ _ hm hwm) as [hs | [[s hs] | hi]] ; [ assumption | exfalso | exfalso ] ;
      destruct m ; try (cbn in hs ; discriminate) ; try (cbn in hi ; contradiction)
    end.
  all: try solve [ eapply hw ; econstructor ].
  all: match goal with
    | hm : _ ⊢< _ > ?m : _ |- False =>
      let h := fresh in
      pose proof hm as h ; apply type_inv in h ; inversion h ; subst ;
      match goal with hc : _ ⊢< _ > _ ≡ _ : _ |- _ => solve [ inj hc ] end
    end.
Qed.

(** A well-typed weak head normal type which is not a negative canonical type is a
  positive canonical type or a spine. *)
Lemma whnf_ntype_pos_or_spine Γ k C :
  Γ ⊢< lsucc k > C : Sort k →
  whnf_ntype C →
  pos_or_spine C.
Proof.
  intros hC [hw hneg].
  destruct (wnf_typed _ _ _ _ hC hw) as [hs | [[s hs] | hi]].
  - apply pos_spine. assumption.
  - destruct C. all: cbn in hs. all: try discriminate.
    all: try solve [ constructor ].
    all: exfalso ; apply hneg ; constructor.
  - destruct C. all: cbn in hi. all: try contradiction.
    all: exfalso ; apply type_inv in hC ; inversion hC ; subst.
    all: match goal with hc : _ ⊢< _ > _ ≡ _ : _ |- _ => solve [ inj hc ] end.
Qed.

Lemma algo_sound_gen :
  (∀ Γ t v T, Γ ⊢ t ↘nf v : T → ∀ l, Γ ⊢< l > t : T →
    Γ ⊢nf< l > v : T ∧ Γ ⊢< l > t ≡ v : T) ∧
  (∀ Γ t v C, Γ ⊢ t ↘nfw v : C → ∀ l, Γ ⊢< l > t : C →
    Γ ⊢nf< l > v : C ∧ Γ ⊢< l > t ≡ v : C) ∧
  (∀ Γ m n T, Γ ⊢ m ↘ne n : T → ∀ l T0, Γ ⊢< l > m : T0 →
    Γ ⊢< lsucc l > T ≡ T0 : Sort l ∧ Γ ⊢ne< l > n : T0 ∧ Γ ⊢< l > m ≡ n : T0) ∧
  (∀ Γ m n C, Γ ⊢ m ↘new n : C → ∀ l T0, Γ ⊢< l > m : T0 →
    Γ ⊢< lsucc l > C ≡ T0 : Sort l ∧ Γ ⊢ne< l > n : T0 ∧ Γ ⊢< l > m ≡ n : T0).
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
    intros Γ k t l ht.
    pose proof (validity_ty_ty _ _ _ _ ht) as hU.
    apply type_inv in hU. inversion hU. subst. apply lsucc_inj in lvl_eq. subst.
    split.
    + constructor. eapply validity_ty_ctx. eassumption.
    + apply conv_eta_unit. assumption.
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
    intros Γ k t k' hw l ht.
    assert (hts : Γ ⊢< l > t ≡ Unit k' : Sort k) by (eapply red_w_nf_conv ; eassumption).
    pose proof (validity_conv_right _ _ _ _ _ hts) as hs.
    apply type_inv in hs. inversion hs. subst.
    match goal with h : _ ⊢< _ > Sort k ≡ Sort _ : _ |- _ => inj h end.
    split.
    + constructor. eapply validity_ty_ctx. eassumption.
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
    destruct (ih l C) as (_ & hn & hsn). 1: (eapply validity_conv_right ; eassumption).
    pose proof (validity_ty_ty _ _ _ _ ht) as hCt.
    split.
    + apply nf_ne. 1: assumption. eapply whnf_ntype_pos_or_spine. all: eassumption.
    + eapply conv_trans. all: eassumption.
  - (* variable *)
    intros Γ x k A hx l T0 hm.
    pose proof hm as hm'. apply type_inv in hm'. inversion hm'. subst.
    destruct (var_unique _ _ _ _ _ _ hx var_in_ctx) as [-> ->].
    split. 2: split.
    + apply conv_sym. assumption.
    + eapply ne_conv. 1: (constructor ; eauto using validity_ty_ctx). apply conv_sym. assumption.
    + apply conv_refl. assumption.
  - (* application *)
    intros Γ i j A B i' j' A' B' m q n v hm ihm hq ihq l T0 ht.
    pose proof ht as ht'. apply type_inv in ht'. inversion ht'. subst. clear ht'.
    destruct (ihm _ _ t_Wt) as (hPi & hn & hmn).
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
    intros Γ i j A B i' j' A' B' m n hm ihm l T0 ht.
    pose proof ht as ht'. apply type_inv in ht'. inversion ht'. subst. clear ht'.
    destruct (ihm _ _ t_Wt) as (hSig & hn & hmn).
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
    intros Γ i j A B i' j' A' B' m n hm ihm l T0 ht.
    pose proof ht as ht'. apply type_inv in ht'. inversion ht'. subst. clear ht'.
    destruct (ihm _ _ t_Wt) as (hSig & hn & hmn).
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
    intros Γ k P m a b n V v1 v2 hm ihm hP ihP ha iha hb ihb l T0 ht.
    pose proof ht as ht'. apply type_inv in ht'. inversion ht'. subst. clear ht'.
    destruct (ihm _ _ t_Wt) as (_ & hn & hmn).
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
    destruct (ihm _ _ ht) as (hT & hn & hmn).
    split. 2: split. 2,3: assumption.
    eapply conv_trans. 2: eassumption.
    apply conv_sym. eapply red_w_nf_conv. 2: eassumption.
    eapply validity_conv_left. eassumption.
Qed.

(** Lemma 14.5 *)
Lemma algo_sound Γ l t v T :
  Γ ⊢< l > t : T →
  Γ ⊢ t ↘nf v : T →
  Γ ⊢nf< l > v : T ∧ Γ ⊢< l > t ≡ v : T.
Proof.
  intros ht h. eapply (proj1 algo_sound_gen). all: eassumption.
Qed.

(** ** Determinism of the algorithm (Lemma 14.6) *)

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
  exfalso ; match goal with h : whnf_ntype _ |- _ => apply (proj2 h) end ; constructor.

(** Lemma 14.6 *)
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
    intros Γ l t v' h'.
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
    intros Γ l t k hw v' h'.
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

(** ** Corollaries *)

(** Corollary 14.7 *)
Corollary algo_total :
  (∀ Γ l t T, Γ ⊢< l > t : T → ∃ u, Γ ⊢nf< l > u : T ∧ Γ ⊢< l > t ≡ u : T) →
  ∀ Γ l t T,
    Γ ⊢< l > t : T →
    ∃ v,
      Γ ⊢ t ↘nf v : T ∧
      (∀ v', Γ ⊢ t ↘nf v' : T → v' = v) ∧
      Γ ⊢nf< l > v : T ∧ Γ ⊢< l > t ≡ v : T ∧
      (∀ u, Γ ⊢nf< l > u : T → (Γ ⊢< l > t ≡ u : T ↔ Γ ⊢< l > u ≈ v : T)).
Proof.
  intros hnorm Γ l t T ht.
  destruct (hnorm _ _ _ _ ht) as (u & hu & htu).
  destruct (algo_complete _ _ _ _ _ htu hu) as (v & hv & hvu).
  destruct (algo_sound _ _ _ _ _ ht hv) as (hvnf & htv).
  exists v. split. 2: split. 3: split. 4: split.
  - assumption.
  - intros v' hv'. symmetry. eapply (proj1 algo_det). all: eassumption.
  - assumption.
  - assumption.
  - intros u' hu'. split.
    + intros htu'. apply long_unique. 1,2: assumption.
      eapply conv_trans. 2: eassumption. apply conv_sym. assumption.
    + intros hu'v. eapply conv_trans. 1: eassumption.
      apply conv_sym. apply annirr_conv. assumption.
Qed.

(** Corollary 14.8 *)
Corollary decide_conversion :
  (∀ Γ l t T, Γ ⊢< l > t : T → ∃ u, Γ ⊢nf< l > u : T ∧ Γ ⊢< l > t ≡ u : T) →
  ∀ Γ l t t' T,
    Γ ⊢< l > t : T →
    Γ ⊢< l > t' : T →
    ∃ v v',
      Γ ⊢ t ↘nf v : T ∧ (∀ w, Γ ⊢ t ↘nf w : T → w = v) ∧
      Γ ⊢ t' ↘nf v' : T ∧ (∀ w, Γ ⊢ t' ↘nf w : T → w = v') ∧
      (Γ ⊢< l > t ≡ t' : T ↔ erase v = erase v').
Proof.
  intros hnorm Γ l t t' T ht ht'.
  destruct (algo_total hnorm _ _ _ _ ht) as (v & hv & huv & hvnf & htv & _).
  destruct (algo_total hnorm _ _ _ _ ht') as (v' & hv' & huv' & hvnf' & htv' & _).
  exists v, v'. repeat split. 1-4: assumption.
  - intros h. apply (proj1 (erasure_conv _ _ _ _ _ hvnf hvnf')).
    eapply conv_trans. 1: (apply conv_sym ; eassumption).
    eapply conv_trans. 1: eassumption. assumption.
  - intros e. eapply conv_trans. 1: eassumption.
    eapply conv_trans. 1: exact (proj2 (erasure_conv _ _ _ _ _ hvnf hvnf') e).
    apply conv_sym. assumption.
Qed.

End Algorithm.

End Make.
