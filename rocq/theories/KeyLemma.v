(** * Proof of the key lemma (Section 7)

  A term convertible to a weak head normal form [w] at a non-negative type reduces by
  weak head reduction to a weak head normal form related to [w] by head comparison
  (Lemma 4.4, the key lemma). The proof follows the conversion step by step: β-steps are handled by
  weak head factorisation (Section 6, through Lemma 7.2) and by the commutation of [→w]
  with [⇛β] (Lemmas 7.3 and 7.4), and η-steps by the commutation of [→w] with [⇛η]
  (Lemmas 7.6 and 7.9) and by the postponement of [⇛η] after [→w] (Lemmas 7.11 and
  7.15). *)

From Stdlib Require Import Utf8 List Arith Lia Relation_Definitions Relation_Operators
  Operators_Properties.
From DTT Require Import core unscoped Util RAsimpl Levels.
From DTT Require WeakHeadFactorisation.

Module Make (Import L : Levels).

Include WeakHeadFactorisation.Make L.

Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

(** ** Commutation with parallel β-reduction (Lemma 7.3) *)

Notation "t →w= u" := (clos_refl term red_w t u) (at level 70).

Lemma red_w_eq t u u' :
  t →w u →
  u = u' →
  t →w u'.
Proof.
  intros h ->. assumption.
Qed.

Lemma red_w_refl_star t u :
  t →w= u →
  t →w* u.
Proof.
  intros []. 1: apply rt_step ; assumption. apply rt_refl.
Qed.

Lemma red_w_refl_ctx (f : term → term) t t' :
  (∀ t t', t →w t' → f t →w f t') →
  t →w= t' →
  f t →w= f t'.
Proof.
  intros hf []. 1: apply r_step ; auto. apply r_refl.
Qed.

Lemma lam_no_red_w i j A B t u :
  ¬ lam i j A B t →w u.
Proof.
  intros h. inversion h.
Qed.

Lemma pair_no_red_w i j A B a b u :
  ¬ pair i j A B a b →w u.
Proof.
  intros h. inversion h.
Qed.

(** Lemma 7.3, one step. *)
Lemma w_pbeta a a' t :
  a →w a' →
  a ⇛β t →
  ∃ t', a' ⇛β t' ∧ t →w= t'.
Proof.
  intros h. induction h in t |- *. all: intros ht.
  - (* functional β *)
    inversion ht. all: subst.
    + match goal with h : lam _ _ _ _ _ ⇛β _ |- _ =>
        destruct (pred_beta_lam_inv _ _ _ _ _ _ h) as (A2 & B2 & t2 & -> & _ & _ & ht2) end.
      eexists. split. 2: (apply r_step ; constructor).
      apply pred_beta_subst_one. all: assumption.
    + eexists. split. 2: apply r_refl.
      apply pred_beta_subst_one. all: assumption.
  - (* first projection β *)
    inversion ht. all: subst.
    + match goal with h : pair _ _ _ _ _ _ ⇛β _ |- _ =>
        destruct (pred_beta_pair_inv _ _ _ _ _ _ _ h) as (A2 & B2 & a2 & b2 & -> & _ & _ & ha2 & _) end.
      eexists. split. 2: (apply r_step ; constructor). assumption.
    + eexists. split. 1: eassumption. apply r_refl.
  - (* second projection β *)
    inversion ht. all: subst.
    + match goal with h : pair _ _ _ _ _ _ ⇛β _ |- _ =>
        destruct (pred_beta_pair_inv _ _ _ _ _ _ _ h) as (A2 & B2 & a2 & b2 & -> & _ & _ & _ & hb2) end.
      eexists. split. 2: (apply r_step ; constructor). assumption.
    + eexists. split. 1: eassumption. apply r_refl.
  - (* first recursor β *)
    inversion ht. all: subst.
    + match goal with h : zero ⇛β _ |- _ => pose proof (pred_beta_atom_inv _ _ h) as e ; cbn in e ; subst end.
      eexists. split. 2: (apply r_step ; constructor). assumption.
    + eexists. split. 1: eassumption. apply r_refl.
  - (* second recursor β *)
    inversion ht. all: subst.
    + match goal with h : succ _ ⇛β _ |- _ => destruct (pred_beta_succ_inv _ _ h) as (t2 & -> & ht2) end.
      eexists. split. 2: (apply r_step ; constructor).
      apply pred_beta_subst_two. 1,2: assumption.
      constructor. all: assumption.
    + eexists. split. 2: apply r_refl.
      apply pred_beta_subst_two. 1,2: assumption.
      constructor. all: assumption.
  - (* application *)
    inversion ht. all: subst.
    2: exfalso ; eapply lam_no_red_w ; eassumption.
    match goal with ih : ∀ t, ?a ⇛β t → _, h : ?a ⇛β ?t1 |- _ =>
      destruct (ih _ h) as (t1' & h1 & h2) end.
    eexists. split.
    2: (eapply (red_w_refl_ctx (λ x, app _ _ _ _ x _)) ; [ intros ; constructor ; assumption | exact h2 ]).
    constructor. 3: exact h1. all: assumption.
  - (* first projection *)
    inversion ht. all: subst.
    2: exfalso ; eapply pair_no_red_w ; eassumption.
    match goal with ih : ∀ t, ?a ⇛β t → _, h : ?a ⇛β ?t1 |- _ =>
      destruct (ih _ h) as (t1' & h1 & h2) end.
    eexists. split.
    2: (eapply (red_w_refl_ctx (λ x, pi1 _ _ _ _ x)) ; [ intros ; constructor ; assumption | exact h2 ]).
    constructor. 3: exact h1. all: assumption.
  - (* second projection *)
    inversion ht. all: subst.
    2: exfalso ; eapply pair_no_red_w ; eassumption.
    match goal with ih : ∀ t, ?a ⇛β t → _, h : ?a ⇛β ?t1 |- _ =>
      destruct (ih _ h) as (t1' & h1 & h2) end.
    eexists. split.
    2: (eapply (red_w_refl_ctx (λ x, pi2 _ _ _ _ x)) ; [ intros ; constructor ; assumption | exact h2 ]).
    constructor. 3: exact h1. all: assumption.
  - (* recursor *)
    inversion ht. all: subst.
    2,3: exfalso ; match goal with h : _ →w _ |- _ => inversion h end.
    match goal with ih : ∀ t, ?a ⇛β t → _, h : ?a ⇛β ?t1 |- _ =>
      destruct (ih _ h) as (t1' & h1 & h2) end.
    eexists. split.
    2: (eapply (red_w_refl_ctx (λ x, rec _ _ x _ _)) ; [ intros ; constructor ; assumption | exact h2 ]).
    constructor. 2: exact h1. all: assumption.
Qed.

(** Lemma 7.3, along a weak head reduction. *)
Lemma w_pbeta_star a s t :
  a →w* s →
  a ⇛β t →
  ∃ t', s ⇛β t' ∧ t →w* t'.
Proof.
  intros h. apply clos_rt_rt1n_iff in h.
  induction h as [| a a1 s h _ ih] in t |- *. all: intros ht.
  - exists t. split. 1: assumption. apply rt_refl.
  - destruct (w_pbeta _ _ _ h ht) as (t1 & h1 & h2).
    destruct (ih _ h1) as (t' & h3 & h4).
    exists t'. split. 1: assumption.
    eapply rt_trans. 2: eassumption. apply red_w_refl_star. assumption.
Qed.

Section Injectivity.

Context `{HI : Injectivity}.

Lemma neg_sort Γ T h k :
  neg Γ T h →
  Γ ⊢< lsucc (lsucc k) > T ≡ Sort k : Sort (lsucc k) →
  False.
Proof.
  intros hh hT.
  eapply neg_conv in hh. 2: eassumption.
  destruct hh as [hh hN].
  eapply injectivity in hN.
  - destruct hh. all: inversion hN.
  - constructor.
  - destruct hh. all: constructor.
Qed.

(** Weak head normal forms at non-negative types are canonical types, [zero],
  successors and spines. *)
Lemma whnf_nonneg Γ l V T :
  (∀ h, ¬ neg Γ T h) →
  Γ ⊢< l > V : T →
  whnf V →
  canonical V ∨ V = zero ∨ (∃ u, V = succ u) ∨ spine V.
Proof.
  intros hT hV hw. destruct hw as [C hC | i j A B t | i j A B a b | k | | u | t hs].
  - auto.
  - exfalso. apply type_inv in hV. inversion hV. subst.
    apply (hT (Pi i j A B)). split. 1: constructor. cbn. eassumption.
  - exfalso. apply type_inv in hV. inversion hV. subst.
    apply (hT (Sigma i j A B)). split. 1: constructor. cbn. eassumption.
  - exfalso. apply type_inv in hV. inversion hV. subst.
    apply (hT (Unit k)). split. 1: constructor. cbn. eassumption.
  - auto.
  - eauto.
  - auto.
Qed.

(** ** Head comparison of reducts (Lemmas 7.1, 7.8 and 7.12) *)

Lemma pbeta_spine_cmp Γ l t u T :
  spine t →
  Γ ⊢< l > t : T →
  t ⇛β u →
  Γ ⊢ t ∼ne u.
Proof.
  intros hs. induction hs in l, T, u |- *. all: intros ht hu.
  all: apply type_inv in ht. all: inversion ht. all: subst.
  all: inversion hu. all: subst.
  all: try solve [ match goal with h : spine _ |- _ => inversion h end ].
  - constructor.
  - constructor. 3: eauto.
    all: eapply pred_beta_conv. all: eassumption.
  - constructor. 3: eauto.
    all: eapply pred_beta_conv. all: eassumption.
  - constructor. 3: eauto.
    all: eapply pred_beta_conv. all: eassumption.
  - constructor. 2: eauto.
    all: eapply pred_beta_conv. all: eassumption.
Qed.

(** The parallel β-reducts of a weak head normal form are weak head normal forms related
  to it by head comparison. *)
Lemma pbeta_head_cmp Γ l t u T :
  whnf t →
  Γ ⊢< l > t : T →
  t ⇛β u →
  Γ ⊢ t ∼ u.
Proof.
  intros hw. destruct hw as [C hC | | | | | | t hs].
  7:{ intros ht hu. apply hc_ne. eapply pbeta_spine_cmp. all: eassumption. }
  1: (destruct hC ; intros ht hu ; apply type_inv in ht ; inversion ht ; subst ;
        inversion hu ; subst ; apply hc_can).
  all: try (intros ht hu ; apply type_inv in ht ; inversion ht ; subst ; inversion hu ; subst).
  all: constructor. all: eapply pred_beta_conv. all: eassumption.
Qed.

(** Lemma 7.1, along a sequence of steps *)
Lemma pbeta_star_head_cmp Γ l t u T :
  whnf t →
  Γ ⊢< l > t : T →
  t ⇛β* u →
  Γ ⊢ t ∼ u.
Proof.
  intros hw ht h. apply clos_rt_rt1n_iff in h.
  induction h as [t | t a u h _ ih] in hw, ht |- *.
  - eapply pbeta_head_cmp. 1,2: eassumption. apply pred_beta_refl.
  - pose proof (pbeta_head_cmp _ _ _ _ _ hw ht h) as c.
    assert (ha : Γ ⊢< l > a : T).
    { eapply validity_conv_right. eapply pred_beta_conv. all: eassumption. }
    eapply head_cmp_trans. 1: exact c.
    apply ih. 2: exact ha. exact (proj2 (head_cmp_whnf _ _ _ c)).
Qed.

(** The claim in the proof of Lemma 7.12: a step of [⇛η] towards a spine, at any type, is related by spine comparison. *)
Lemma peta_spine_cmp Γ l v S T :
  spine S →
  Γ ⊢< l > v ⇛η S : T →
  Γ ⊢ v ∼ne S.
Proof.
  intros hS. induction hS in l, v, T |- *. all: intros h.
  all: apply peta_nointro in h ; [ | reflexivity ].
  all: inversion h ; subst.
  all: econstructor.
  all: first [ eapply IHhS ; eassumption | eassumption | eapply peta_conv_sound ; eassumption ].
Qed.

(** At a non-negative type, every step of [⇛η] is given by a congruence rule followed by
  conversions. *)
Lemma peta_nonneg_pcong Γ l T t u :
  (∀ h, ¬ neg Γ T h) →
  Γ ⊢< l > t ⇛η u : T →
  pcong Γ l t u T.
Proof.
  intros hT h. destruct (peta_inv _ _ _ _ _ h) as (H & c & -> & hH & hc).
  destruct hH as [| h' H hh _].
  - assumption.
  - exfalso. eapply hT. exact hh.
Qed.

(** The non-spine cases of Lemmas 7.8 and 7.12: at a non-negative type, a step of [⇛η] from or towards a canonical type,
  [zero] or a successor relates the two terms by head comparison. *)
Lemma peta_head_cmp_l Γ l w u T :
  (∀ h, ¬ neg Γ T h) →
  canonical w ∨ w = zero ∨ (∃ m, w = succ m) →
  Γ ⊢< l > w ⇛η u : T →
  Γ ⊢ w ∼ u.
Proof.
  intros hT hw h. apply (peta_nonneg_pcong _ _ _ _ _ hT) in h. destruct hw as [hC | [-> | (m & ->)]].
  1: destruct hC.
  all: inversion h ; subst.
  all: first [ apply hc_can ; econstructor | econstructor ].
  all: first [ eassumption | eapply peta_conv_sound ; eassumption ].
Qed.

Lemma peta_head_cmp_r Γ l v w T :
  (∀ h, ¬ neg Γ T h) →
  canonical w ∨ w = zero ∨ (∃ m, w = succ m) →
  Γ ⊢< l > v ⇛η w : T →
  Γ ⊢ v ∼ w.
Proof.
  intros hT hw h. apply (peta_nonneg_pcong _ _ _ _ _ hT) in h. destruct hw as [hC | [-> | (m & ->)]].
  1: destruct hC.
  all: inversion h ; subst.
  all: first [ apply hc_can ; econstructor | econstructor ].
  all: first [ eassumption | eapply peta_conv_sound ; eassumption ].
Qed.

(** ** Commutation with parallel η-expansion (Lemmas 7.5 to 7.9) *)



Lemma peta_nonneg_shape Γ l T t u s :
  (∀ h, ¬ neg Γ T h) →
  Γ ⊢< l > t ⇛η u : T →
  shape t = Some s →
  shape u = Some s.
Proof.
  intros hT h e.
  destruct (peta_inv _ _ _ _ _ h) as (H & c & -> & hH & hc).
  destruct hH as [| h' H hh _].
  - cbn [etas]. rewrite (pcong_shape_eq _ _ _ _ _ hc). assumption.
  - exfalso. eapply hT. exact hh.
Qed.

(** Lemma 4.6 (subject reduction for weak head reduction), for one step; the typing of
  the reduct follows by validity. *)
Lemma red_w_conv Γ l t t' T :
  Γ ⊢< l > t : T →
  t →w t' →
  Γ ⊢< l > t ≡ t' : T.
Proof.
  intros ht h. eapply pred_beta_conv. 1: eassumption. apply red_w_pred_beta. assumption.
Qed.

(** Composition of conversions between annotations, the second one in the context
  extended with the intermediate annotation. *)
Lemma conv_annot_trans Γ i j A B A1 B1 A2 B2 :
  Γ ⊢< lsucc i > A ≡ A1 : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B1 : Sort j →
  Γ ⊢< lsucc i > A1 ≡ A2 : Sort i →
  Γ ,, (i , A1) ⊢< lsucc j > B1 ≡ B2 : Sort j →
  Γ ⊢< lsucc i > A ≡ A2 : Sort i ∧ Γ ,, (i , A) ⊢< lsucc j > B ≡ B2 : Sort j.
Proof.
  intros hA hB hA' hB'. split. 1: (eapply conv_trans ; eassumption).
  eapply conv_trans. 1: eassumption.
  eapply conv_in_ctx_conv. 2: exact hB'.
  econstructor. 2: (apply conv_sym ; assumption).
  apply ctx_conv_refl. eapply validity_ty_ctx. eapply validity_conv_left. exact hA.
Qed.

(** ** Eliminations of iterated expansions (Lemma 7.5)

  A well-typed application of an iterated expansion reduces by weak head reduction to
  an application of the expanded term, with annotations convertible to the original
  ones: by typing and Hypothesis 2.9, each element of the list is a Π-type whose
  components are convertible to the annotations, and the redex it creates is
  contracted by one step at the root. Elements of the list that are not negative
  canonical types do not expand. Similarly for projections and Σ-types. *)

Ltac etas_absurd h :=
  apply type_inv in h ; inversion h ; subst ;
  match goal with e : _ ⊢< _ > _ ≡ _ : _ |- _ => inj e end.

Lemma app_etas_w Γ l i j A B H X u T :
  Γ ⊢< l > app i j A B (etas H X) u : T →
  ∃ A' B', app i j A B (etas H X) u →w* app i j A' B' X u ∧
    Γ ⊢< lsucc i > A ≡ A' : Sort i ∧ Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j.
Proof.
  induction H as [| h H ih] in A, B, l, T |- *. all: intros ht.
  - pose proof ht as ht'. apply type_inv in ht'. inversion ht'. subst.
    exists A, B. split. 1: apply rt_refl. split. all: apply conv_refl. all: assumption.
  - pose proof ht as ht'. apply type_inv in ht'. inversion ht'. subst.
    destruct h. all: cbn [etas eta_exp] in *.
    all: try solve [ eapply ih ; eassumption ].
    all: try solve [ exfalso ; etas_absurd t_Wt ].
    destruct (lam_pi_inv _ _ _ _ _ _ _ _ _ _ t_Wt) as (<- & <- & hA1 & hB1 & _).
    assert (hr : app i j A B (lam i j h1 h2 (app i j (S ⋅ h1) (up_ren S ⋅ h2) (S ⋅ etas H X) (var 0))) u
      →w app i j h1 h2 (etas H X) u).
    { eapply red_w_eq. 1: constructor. rasimpl. rewrite subst_var0_shift. reflexivity. }
    pose proof (validity_conv_right _ _ _ _ _ (red_w_conv _ _ _ _ _ ht hr)) as hr'.
    destruct (ih _ _ _ _ hr') as (A' & B' & hr2 & hA' & hB').
    exists A', B'. split. 1: (eapply rt_trans ; [ apply rt_step ; exact hr | exact hr2 ]).
    eapply conv_annot_trans. all: eassumption.
Qed.

Lemma pi1_etas_w Γ l i j A B H X T :
  Γ ⊢< l > pi1 i j A B (etas H X) : T →
  ∃ A' B', pi1 i j A B (etas H X) →w* pi1 i j A' B' X ∧
    Γ ⊢< lsucc i > A ≡ A' : Sort i ∧ Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j.
Proof.
  induction H as [| h H ih] in A, B, l, T |- *. all: intros ht.
  - pose proof ht as ht'. apply type_inv in ht'. inversion ht'. subst.
    exists A, B. split. 1: apply rt_refl. split. all: apply conv_refl. all: assumption.
  - pose proof ht as ht'. apply type_inv in ht'. inversion ht'. subst.
    destruct h. all: cbn [etas eta_exp] in *.
    all: try solve [ eapply ih ; eassumption ].
    all: try solve [ exfalso ; etas_absurd t_Wt ].
    destruct (pair_sigma_inv _ _ _ _ _ _ _ _ _ _ _ t_Wt) as (<- & <- & hA1 & hB1 & _).
    assert (hr : pi1 i j A B (pair i j h1 h2 (pi1 i j h1 h2 (etas H X)) (pi2 i j h1 h2 (etas H X)))
      →w pi1 i j h1 h2 (etas H X)).
    { constructor. }
    pose proof (validity_conv_right _ _ _ _ _ (red_w_conv _ _ _ _ _ ht hr)) as hr'.
    destruct (ih _ _ _ _ hr') as (A' & B' & hr2 & hA' & hB').
    exists A', B'. split. 1: (eapply rt_trans ; [ apply rt_step ; exact hr | exact hr2 ]).
    eapply conv_annot_trans. all: eassumption.
Qed.

Lemma pi2_etas_w Γ l i j A B H X T :
  Γ ⊢< l > pi2 i j A B (etas H X) : T →
  ∃ A' B', pi2 i j A B (etas H X) →w* pi2 i j A' B' X ∧
    Γ ⊢< lsucc i > A ≡ A' : Sort i ∧ Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j.
Proof.
  induction H as [| h H ih] in A, B, l, T |- *. all: intros ht.
  - pose proof ht as ht'. apply type_inv in ht'. inversion ht'. subst.
    exists A, B. split. 1: apply rt_refl. split. all: apply conv_refl. all: assumption.
  - pose proof ht as ht'. apply type_inv in ht'. inversion ht'. subst.
    destruct h. all: cbn [etas eta_exp] in *.
    all: try solve [ eapply ih ; eassumption ].
    all: try solve [ exfalso ; etas_absurd t_Wt ].
    destruct (pair_sigma_inv _ _ _ _ _ _ _ _ _ _ _ t_Wt) as (<- & <- & hA1 & hB1 & _).
    assert (hr : pi2 i j A B (pair i j h1 h2 (pi1 i j h1 h2 (etas H X)) (pi2 i j h1 h2 (etas H X)))
      →w pi2 i j h1 h2 (etas H X)).
    { constructor. }
    pose proof (validity_conv_right _ _ _ _ _ (red_w_conv _ _ _ _ _ ht hr)) as hr'.
    destruct (ih _ _ _ _ hr') as (A' & B' & hr2 & hA' & hB').
    exists A', B'. split. 1: (eapply rt_trans ; [ apply rt_step ; exact hr | exact hr2 ]).
    eapply conv_annot_trans. all: eassumption.
Qed.

Lemma nat_refl Γ :
  ⊢ Γ →
  Γ ⊢< lsucc lzero > Nat ≡ Nat : Sort lzero.
Proof.
  intros hΓ. apply conv_refl. constructor. assumption.
Qed.

(** Lemma 7.6 *)
Lemma peta_w Γ l a a' c T :
  a →w a' →
  pcong Γ l a c T →
  ∃ c', c →w* c' ∧ Γ ⊢< l > a' ⇛η c' : T.
Proof.
  intros h. induction h in l, c, T |- *. all: intros hc.
  all: pose proof (pcong_peta _ _ _ _ _ hc) as hac.
  all: pose proof (peta_typing_l _ _ _ _ _ hac) as ha.
  - (* functional β *)
    destruct (pc_app_inv _ _ _ _ _ _ _ _ _ _ hc) as (A1 & B1 & v & u1 & -> & hA1 & hB1 & hv & hu1 & -> & hT).
    pose proof (peta_typing_l _ _ _ _ _ hv) as hlam.
    destruct (lam_pi_inv _ _ _ _ _ _ _ _ _ _ hlam) as (<- & <- & hAA & hBB & hs).
    destruct (peta_inv _ _ _ _ _ hv) as (Hs & c0 & -> & hHs & hc0).
    destruct (pc_lam_inv _ _ _ _ _ _ _ _ _ hc0) as (A'' & B'' & t1 & -> & _ & _ & ht1 & _ & _).
    destruct (app_etas_w _ _ _ _ _ _ _ _ _ _ (peta_typing_r _ _ _ _ _ hac)) as (A2 & B2 & hr & _ & _).
    exists (t1 <[ u1 .. ]). split.
    + eapply rt_trans. 1: exact hr. apply rt_step. constructor.
    + eapply peta_conv_ty_sym. 2: eassumption.
      eapply peta_conv_ty.
      * eapply peta_subst. 1: eassumption.
        -- eauto using peta_ctx.
        -- apply PSubst_one. eapply peta_conv_ty. 1: eassumption. assumption.
      * eapply conv_subst1.
        -- apply conv_sym. eassumption.
        -- apply conv_refl. eauto using peta_typing_l.
  - (* first projection β *)
    destruct (pc_pi1_inv _ _ _ _ _ _ _ _ _ hc) as (A1 & B1 & v & -> & hA1 & hB1 & hv & -> & hT).
    pose proof (peta_typing_l _ _ _ _ _ hv) as hpair.
    destruct (pair_sigma_inv _ _ _ _ _ _ _ _ _ _ _ hpair) as (<- & <- & hAA & hBB & _ & _).
    destruct (peta_inv _ _ _ _ _ hv) as (Hs & c0 & -> & hHs & hc0).
    destruct (pc_pair_inv _ _ _ _ _ _ _ _ _ _ hc0) as (A'' & B'' & a1 & b1 & -> & _ & _ & ha1 & _ & _ & _).
    destruct (pi1_etas_w _ _ _ _ _ _ _ _ _ (peta_typing_r _ _ _ _ _ hac)) as (A2 & B2 & hr & _ & _).
    exists a1. split.
    + eapply rt_trans. 1: exact hr. apply rt_step. constructor.
    + eapply peta_conv_ty_sym. 2: eassumption.
      eapply peta_conv_ty. 1: eassumption. apply conv_sym. assumption.
  - (* second projection β *)
    destruct (pc_pi2_inv _ _ _ _ _ _ _ _ _ hc) as (A1 & B1 & v & -> & hA1 & hB1 & hv & -> & hT).
    pose proof (peta_typing_l _ _ _ _ _ hv) as hpair.
    destruct (pi2_pair_typing _ _ _ _ _ _ _ _ _ _ _ _ _ ha) as (_ & _ & hT2 & _).
    destruct (pair_sigma_inv _ _ _ _ _ _ _ _ _ _ _ hpair) as (<- & <- & hAA & hBB & ha1t & _).
    destruct (peta_inv _ _ _ _ _ hv) as (Hs & c0 & -> & hHs & hc0).
    destruct (pc_pair_inv _ _ _ _ _ _ _ _ _ _ hc0) as (A'' & B'' & a1 & b1 & -> & _ & _ & _ & hb1 & _ & _).
    destruct (pi2_etas_w _ _ _ _ _ _ _ _ _ (peta_typing_r _ _ _ _ _ hac)) as (A2 & B2 & hr & _ & _).
    exists b1. split.
    + eapply rt_trans. 1: exact hr. apply rt_step. constructor.
    + eapply peta_conv_ty_sym. 2: exact hT2.
      eapply peta_conv_ty. 1: eassumption.
      apply conv_sym. eapply conv_subst1. 1: eassumption.
      apply conv_refl. assumption.
  - (* first recursor β *)
    destruct (pc_rec_inv _ _ _ _ _ _ _ _ _ hc) as (P1 & n1 & a1 & b1 & -> & hP1 & hn1 & ha1 & hb1 & -> & hT).
    rewrite (peta_zero_inv _ _ _ _ hn1).
    exists a1. split.
    + apply rt_step. constructor.
    + eapply peta_conv_ty_sym. all: eassumption.
  - (* second recursor β *)
    destruct (pc_rec_inv _ _ _ _ _ _ _ _ _ hc) as (P1 & n1 & a1 & b1 & -> & hP1 & hn1 & ha1 & hb1 & -> & hT).
    destruct (peta_succ_inv _ _ _ _ _ hn1) as (m1 & -> & hm1).
    assert (hrec : Γ ⊢< l0 > rec l0 P t a b ⇛η rec l0 P1 m1 a1 b1 : P <[ t .. ]).
    { econstructor. all: eassumption. }
    exists (b1 <[ (rec l0 P1 m1 a1 b1) .: m1 .. ]). split.
    + apply rt_step. constructor.
    + eapply peta_conv_ty_sym. 2: eassumption.
      eapply meta_conv_peta.
      * eapply peta_subst. 1: eassumption.
        -- eauto using peta_ctx.
        -- eapply PSubst_two. all: eassumption.
      * unfold psucc. rasimpl. reflexivity.
  - (* application *)
    destruct (pc_app_inv _ _ _ _ _ _ _ _ _ _ hc) as (A1 & B1 & v1 & u1 & -> & hA1 & hB1 & hv1 & hu1 & -> & hT).
    destruct (peta_inv _ _ _ _ _ hv1) as (Hs & c1 & -> & hHs & hc1).
    destruct (IHh _ _ _ hc1) as (c1' & hr1 & h1').
    destruct (app_etas_w _ _ _ _ _ _ _ _ _ _ (peta_typing_r _ _ _ _ _ hac)) as (A2 & B2 & hr & hA2' & hB2').
    destruct (conv_annot_trans _ _ _ _ _ _ _ _ _ hA1 hB1 hA2' hB2') as [hA2 hB2].
    exists (app i j A2 B2 c1' u1). split.
    + eapply rt_trans. 1: exact hr.
      apply (red_w_star_ctx (λ x, app i j A2 B2 x u1)). 2: assumption.
      intros. constructor. assumption.
    + eapply peta_conv_ty_sym. 2: eassumption.
      econstructor. all: eassumption.
  - (* first projection *)
    destruct (pc_pi1_inv _ _ _ _ _ _ _ _ _ hc) as (A1 & B1 & v1 & -> & hA1 & hB1 & hv1 & -> & hT).
    destruct (peta_inv _ _ _ _ _ hv1) as (Hs & c1 & -> & hHs & hc1).
    destruct (IHh _ _ _ hc1) as (c1' & hr1 & h1').
    destruct (pi1_etas_w _ _ _ _ _ _ _ _ _ (peta_typing_r _ _ _ _ _ hac)) as (A2 & B2 & hr & hA2' & hB2').
    destruct (conv_annot_trans _ _ _ _ _ _ _ _ _ hA1 hB1 hA2' hB2') as [hA2 hB2].
    exists (pi1 i j A2 B2 c1'). split.
    + eapply rt_trans. 1: exact hr.
      apply (red_w_star_ctx (λ x, pi1 i j A2 B2 x)). 2: assumption.
      intros. constructor. assumption.
    + eapply peta_conv_ty_sym. 2: eassumption.
      econstructor. all: eassumption.
  - (* second projection *)
    destruct (pc_pi2_inv _ _ _ _ _ _ _ _ _ hc) as (A1 & B1 & v1 & -> & hA1 & hB1 & hv1 & -> & hT).
    destruct (peta_inv _ _ _ _ _ hv1) as (Hs & c1 & -> & hHs & hc1).
    destruct (IHh _ _ _ hc1) as (c1' & hr1 & h1').
    destruct (pi2_etas_w _ _ _ _ _ _ _ _ _ (peta_typing_r _ _ _ _ _ hac)) as (A2 & B2 & hr & hA2' & hB2').
    destruct (conv_annot_trans _ _ _ _ _ _ _ _ _ hA1 hB1 hA2' hB2') as [hA2 hB2].
    exists (pi2 i j A2 B2 c1'). split.
    + eapply rt_trans. 1: exact hr.
      apply (red_w_star_ctx (λ x, pi2 i j A2 B2 x)). 2: assumption.
      intros. constructor. assumption.
    + eapply peta_conv_ty_sym.
      * econstructor. all: eassumption.
      * eapply conv_trans. 1: exact hT.
        eapply conv_sort_refl_subst1. 1: eauto using validity_conv_left.
        econstructor. 1-3: eauto using conv_refl, validity_conv_left.
        eapply red_w_conv. 2: eassumption. eauto using peta_typing_l.
  - (* recursor *)
    destruct (pc_rec_inv _ _ _ _ _ _ _ _ _ hc) as (P1 & n1 & a1 & b1 & -> & hP1 & hn1 & ha1 & hb1 & -> & hT).
    pose proof (peta_nat_cong _ _ _ _ _ hn1 (nat_refl _ (peta_ctx _ _ _ _ _ hn1))) as hc1.
    destruct (IHh _ _ _ hc1) as (n1' & hr1 & h1').
    exists (rec l0 P1 n1' a1 b1). split.
    + apply (red_w_star_ctx (λ x, rec l0 P1 x a1 b1)). 2: assumption.
      intros. constructor. assumption.
    + eapply peta_conv_ty_sym.
      * econstructor. all: eassumption.
      * eapply conv_trans. 1: exact hT.
        eapply conv_sort_refl_subst1. 1: eauto using peta_typing_l.
        eapply red_w_conv. 2: eassumption. eauto using peta_typing_l.
Qed.

(** The claim in the proof of Lemma 7.8, for any step from a spine. *)
Lemma spine_expansions Γ k S u U :
  spine S →
  Γ ⊢< k > S ⇛η u : U →
  ∃ H c S', u = etas H c ∧ neg_forms Γ U H ∧ c →w* S' ∧ spine S' ∧ Γ ⊢ S ∼ne S'.
Proof.
  intros hS. induction hS in k, u, U |- *. all: intros h.
  all: destruct (peta_inv _ _ _ _ _ h) as (H & c & -> & hH & hc).
  all: exists H, c.
  - pose proof (pc_atom_inv _ _ _ _ _ hc) as e. cbn in e. subst.
    exists (var x). split. 1: reflexivity. split. 1: assumption. split. 1: apply rt_refl.
    split. all: constructor.
  - destruct (pc_app_inv _ _ _ _ _ _ _ _ _ _ hc) as (A1 & B1 & v1 & u1 & -> & hA1 & hB1 & hv1 & hu1 & _ & _).
    destruct (IHhS _ _ _ hv1) as (H1 & c1 & S1 & -> & hH1 & hr1 & hS1 & hc1).
    destruct (app_etas_w _ _ _ _ _ _ _ _ _ _ (peta_typing_r _ _ _ _ _ (pcong_peta _ _ _ _ _ hc))) as (A2 & B2 & hr & hA2' & hB2').
    destruct (conv_annot_trans _ _ _ _ _ _ _ _ _ hA1 hB1 hA2' hB2') as [hA2 hB2].
    exists (app i j A2 B2 S1 u1). split. 1: reflexivity. split. 1: assumption. split.
    + eapply rt_trans. 1: exact hr.
      apply (red_w_star_ctx (λ x, app i j A2 B2 x u1)). 2: assumption.
      intros. constructor. assumption.
    + split. 1: (constructor ; assumption).
      constructor. 1-3: assumption. eapply peta_conv_sound. eassumption.
  - destruct (pc_pi1_inv _ _ _ _ _ _ _ _ _ hc) as (A1 & B1 & v1 & -> & hA1 & hB1 & hv1 & _ & _).
    destruct (IHhS _ _ _ hv1) as (H1 & c1 & S1 & -> & hH1 & hr1 & hS1 & hc1).
    destruct (pi1_etas_w _ _ _ _ _ _ _ _ _ (peta_typing_r _ _ _ _ _ (pcong_peta _ _ _ _ _ hc))) as (A2 & B2 & hr & hA2' & hB2').
    destruct (conv_annot_trans _ _ _ _ _ _ _ _ _ hA1 hB1 hA2' hB2') as [hA2 hB2].
    exists (pi1 i j A2 B2 S1). split. 1: reflexivity. split. 1: assumption. split.
    + eapply rt_trans. 1: exact hr.
      apply (red_w_star_ctx (λ x, pi1 i j A2 B2 x)). 2: assumption.
      intros. constructor. assumption.
    + split. 1: (constructor ; assumption).
      constructor. all: assumption.
  - destruct (pc_pi2_inv _ _ _ _ _ _ _ _ _ hc) as (A1 & B1 & v1 & -> & hA1 & hB1 & hv1 & _ & _).
    destruct (IHhS _ _ _ hv1) as (H1 & c1 & S1 & -> & hH1 & hr1 & hS1 & hc1).
    destruct (pi2_etas_w _ _ _ _ _ _ _ _ _ (peta_typing_r _ _ _ _ _ (pcong_peta _ _ _ _ _ hc))) as (A2 & B2 & hr & hA2' & hB2').
    destruct (conv_annot_trans _ _ _ _ _ _ _ _ _ hA1 hB1 hA2' hB2') as [hA2 hB2].
    exists (pi2 i j A2 B2 S1). split. 1: reflexivity. split. 1: assumption. split.
    + eapply rt_trans. 1: exact hr.
      apply (red_w_star_ctx (λ x, pi2 i j A2 B2 x)). 2: assumption.
      intros. constructor. assumption.
    + split. 1: (constructor ; assumption).
      constructor. all: assumption.
  - destruct (pc_rec_inv _ _ _ _ _ _ _ _ _ hc) as (P1 & n1 & a1 & b1 & -> & hP1 & hn1 & ha1 & hb1 & _ & _).
    destruct (IHhS _ _ _ hn1) as (H1 & c1 & S1 & -> & hH1 & hr1 & hS1 & hc1).
    destruct hH1 as [| h1 H1 hh1 _].
    2:{ exfalso. eapply neg_nat. 1: exact hh1. apply nat_refl. eauto using peta_ctx. }
    exists (rec l P1 S1 a1 b1). split. 1: reflexivity. split. 1: assumption. split.
    + apply (red_w_star_ctx (λ x, rec l P1 x a1 b1)). 2: assumption.
      intros. constructor. assumption.
    + split. 1: (constructor ; assumption).
      constructor. 2: assumption. all: eapply peta_conv_sound ; eassumption.
Qed.

(** Lemma 7.6 along a weak head reduction, at a non-negative type (proof of Lemma 7.9). *)
Lemma peta_w_star Γ l T a a' c :
  (∀ h, ¬ neg Γ T h) →
  a →w* a' →
  Γ ⊢< l > a ⇛η c : T →
  ∃ c', c →w* c' ∧ Γ ⊢< l > a' ⇛η c' : T.
Proof.
  intros hT h. apply clos_rt_rt1n_iff in h.
  induction h as [a | a a1 a' h1 _ ih] in c |- *. all: intros hc.
  - exists c. split. 1: apply rt_refl. assumption.
  - destruct (peta_w _ _ _ _ _ _ h1 (peta_nonneg_pcong _ _ _ _ _ hT hc)) as (c1 & hcc1 & hc1).
    destruct (ih _ hc1) as (c' & hc1c' & hc').
    exists c'. split. 2: assumption. eapply rt_trans. all: eassumption.
Qed.

(** Lemma 7.8 (expansions of weak head normal forms) *)
Lemma peta_whnf_expansions Γ l T s c :
  (∀ h, ¬ neg Γ T h) →
  whnf s →
  Γ ⊢< l > s ⇛η c : T →
  ∃ s', c →w* s' ∧ whnf s' ∧ Γ ⊢ s ∼ s'.
Proof.
  intros hT hs hsc'.
  pose proof (peta_typing_l _ _ _ _ _ hsc') as hst.
  destruct (whnf_nonneg _ _ _ _ hT hst hs) as [hC | [-> | [(m & ->) | hsp]]].
  1-3: (exists c ; split ; [ apply rt_refl | ] ;
        assert (hcmp : Γ ⊢ _ ∼ c) by (eapply peta_head_cmp_l ; [ exact hT | | exact hsc' ] ; eauto) ;
        split ; [ exact (proj2 (head_cmp_whnf _ _ _ hcmp)) | exact hcmp ]).
  - destruct (spine_expansions _ _ _ _ _ hsp hsc') as (H & c0 & S' & -> & hH & hr & hS' & hc0).
    destruct hH as [| h' H hh _]. 2: (exfalso ; eapply hT ; exact hh).
    exists S'. split. 1: assumption. split. 1: (apply whnf_ne ; assumption).
    apply hc_ne. assumption.
Qed.

(** Lemma 7.9 (transport across forward η-steps) *)
Lemma w_eta_comm Γ l T a t s :
  (∀ h, ¬ neg Γ T h) →
  whnf s →
  Γ ⊢< l > a ⇛η t : T →
  a →w* s →
  ∃ s', t →w* s' ∧ whnf s' ∧ Γ ⊢ s ∼ s'.
Proof.
  intros hT hs hat h.
  destruct (peta_w_star _ _ _ _ _ _ hT h hat) as (c & htc & hsc).
  destruct (peta_whnf_expansions _ _ _ _ _ hT hs hsc) as (s' & hcs' & hs' & hss').
  exists s'. split. 2: auto. eapply rt_trans. all: eassumption.
Qed.

(** ** Postponement of parallel η-expansion (Lemmas 7.10 to 7.13) *)

(** Inversion of [pcong] on the target. *)

Lemma pc_lam_inv_r Γ l t i j A B m T :
  pcong Γ l t (lam i j A B m) T →
  ∃ A0 B0 m0, t = lam i j A0 B0 m0 ∧
    Γ ⊢< lsucc i > A0 ≡ A : Sort i ∧
    Γ ,, (i , A0) ⊢< lsucc j > B0 ≡ B : Sort j ∧
    Γ ,, (i , A0) ⊢< j > m0 ⇛η m : B0 ∧
    l = lmax i j ∧
    Γ ⊢< lsucc (lmax i j) > T ≡ Pi i j A0 B0 : Sort (lmax i j).
Proof.
  intros h. inversion h. subst. eauto 15.
Qed.

Lemma pc_pair_inv_r Γ l t i j A B a b T :
  pcong Γ l t (pair i j A B a b) T →
  ∃ A0 B0 a0 b0, t = pair i j A0 B0 a0 b0 ∧
    Γ ⊢< lsucc i > A0 ≡ A : Sort i ∧
    Γ ,, (i , A0) ⊢< lsucc j > B0 ≡ B : Sort j ∧
    Γ ⊢< i > a0 ⇛η a : A0 ∧
    Γ ⊢< j > b0 ⇛η b : B0 <[ a0 .. ] ∧
    l = lmax i j ∧
    Γ ⊢< lsucc (lmax i j) > T ≡ Sigma i j A0 B0 : Sort (lmax i j).
Proof.
  intros h. inversion h. subst. eauto 15.
Qed.

Lemma pc_app_inv_r Γ l t i j A B a u T :
  pcong Γ l t (app i j A B a u) T →
  ∃ A0 B0 t1 q, t = app i j A0 B0 t1 q ∧
    Γ ⊢< lsucc i > A0 ≡ A : Sort i ∧
    Γ ,, (i , A0) ⊢< lsucc j > B0 ≡ B : Sort j ∧
    Γ ⊢< lmax i j > t1 ⇛η a : Pi i j A0 B0 ∧
    Γ ⊢< i > q ⇛η u : A0 ∧
    l = j ∧
    Γ ⊢< lsucc j > T ≡ B0 <[ q .. ] : Sort j.
Proof.
  intros h. inversion h. subst. eauto 15.
Qed.

Lemma pc_pi1_inv_r Γ l t i j A B a T :
  pcong Γ l t (pi1 i j A B a) T →
  ∃ A0 B0 t1, t = pi1 i j A0 B0 t1 ∧
    Γ ⊢< lsucc i > A0 ≡ A : Sort i ∧
    Γ ,, (i , A0) ⊢< lsucc j > B0 ≡ B : Sort j ∧
    Γ ⊢< lmax i j > t1 ⇛η a : Sigma i j A0 B0 ∧
    l = i ∧
    Γ ⊢< lsucc i > T ≡ A0 : Sort i.
Proof.
  intros h. inversion h. subst. eauto 15.
Qed.

Lemma pc_pi2_inv_r Γ l t i j A B a T :
  pcong Γ l t (pi2 i j A B a) T →
  ∃ A0 B0 t1, t = pi2 i j A0 B0 t1 ∧
    Γ ⊢< lsucc i > A0 ≡ A : Sort i ∧
    Γ ,, (i , A0) ⊢< lsucc j > B0 ≡ B : Sort j ∧
    Γ ⊢< lmax i j > t1 ⇛η a : Sigma i j A0 B0 ∧
    l = j ∧
    Γ ⊢< lsucc j > T ≡ B0 <[ (pi1 i j A0 B0 t1) .. ] : Sort j.
Proof.
  intros h. inversion h. subst. eauto 15.
Qed.

Lemma pc_rec_inv_r Γ l t k P n a b T :
  pcong Γ l t (rec k P n a b) T →
  ∃ P0 n0 a0 b0, t = rec k P0 n0 a0 b0 ∧
    Γ ,, (lzero , Nat) ⊢< lsucc k > P0 ⇛η P : Sort k ∧
    Γ ⊢< lzero > n0 ⇛η n : Nat ∧
    Γ ⊢< k > a0 ⇛η a : P0 <[ zero .. ] ∧
    Γ ,, (lzero , Nat) ,, (k , P0) ⊢< k > b0 ⇛η b : P0 <[ psucc ] ∧
    l = k ∧
    Γ ⊢< lsucc k > T ≡ P0 <[ n0 .. ] : Sort k.
Proof.
  intros h. inversion h. subst. eauto 15.
Qed.

Lemma pc_zero_inv_r Γ l t T :
  pcong Γ l t zero T →
  t = zero.
Proof.
  intros h. inversion h. reflexivity.
Qed.

Lemma pc_succ_inv_r Γ l t m T :
  pcong Γ l t (succ m) T →
  ∃ m0, t = succ m0 ∧ Γ ⊢< lzero > m0 ⇛η m : Nat.
Proof.
  intros h. inversion h. subst. eauto.
Qed.

(** A term with a [→w]-step is not an introduction. *)
Lemma red_w_is_intro a a' :
  a →w a' →
  is_intro a = false.
Proof.
  intros h. destruct h. all: reflexivity.
Qed.

Lemma red_w_refl_conv Γ l t t' T :
  Γ ⊢< l > t : T →
  t →w= t' →
  Γ ⊢< l > t ≡ t' : T.
Proof.
  intros ht []. 1: (eapply red_w_conv ; eassumption). apply conv_refl. assumption.
Qed.

(** Lemma 4.6, along a weak head reduction. *)
Lemma red_w_star_conv Γ l t u T :
  Γ ⊢< l > t : T →
  t →w* u →
  Γ ⊢< l > t ≡ u : T.
Proof.
  intros ht h. eapply pred_beta_star_conv. 1: eassumption.
  apply red_w_star_pred_beta_star. assumption.
Qed.

(** Lemma 7.10 (eliminations of expansions of introductions): eliminating a term that
  expands to an introduction is, up to at most one weak head step, an expansion of the
  corresponding β-reduct. Either the step is a congruence step, and the term is itself
  an introduction, whose β-redex is contracted, or the introduction comes from an
  expansion at the root, and the term does not move. *)
Lemma peta_lam_w Γ i j A B t i' j' A' B' u q q1 :
  Γ ⊢< lmax i j > t ⇛η lam i' j' A' B' u : Pi i j A B →
  Γ ⊢< i > q ⇛η q1 : A →
  ∃ t', app i j A B t q →w= t' ∧ Γ ⊢< j > t' ⇛η u <[ q1 .. ] : B <[ q .. ].
Proof.
  intros hv1 hq.
  pose proof (peta_typing_r _ _ _ _ _ hv1) as hlam.
  destruct (lam_pi_inv _ _ _ _ _ _ _ _ _ _ hlam) as (<- & <- & hAA & hBB & hu).
  destruct (peta_inv _ _ _ _ _ hv1) as (Hs & c1 & e & hHs & hc1).
  destruct Hs as [| h0 Hs].
  - cbn in e. subst c1.
    destruct (pc_lam_inv_r _ _ _ _ _ _ _ _ _ hc1) as (A3 & B3 & m & -> & hA3 & hB3 & hm & _ & hT3).
    destruct (lam_pi_inv _ _ _ _ _ _ _ _ _ _ (peta_typing_l _ _ _ _ _ hv1)) as (_ & _ & hA0 & hB0 & _).
    exists (m <[ q .. ]). split. 1: (apply r_step ; constructor).
    eapply peta_conv_ty.
    + eapply peta_subst. 1: eassumption.
      * eauto using peta_ctx.
      * apply PSubst_one. eapply peta_conv_ty. 1: eassumption. assumption.
    + eapply conv_subst1. 1: (apply conv_sym ; eassumption).
      apply conv_refl. eauto using peta_typing_l.
  - inversion hHs as [| ? ? hh0 hHs']. subst.
    destruct hh0 as [hn0 hc0].
    destruct hn0 as [i0 j0 A4 B4 | i0 j0 A4 B4 | k0]. all: cbn in e. all: try discriminate.
    inversion e. subst. cbn in hc0.
    destruct (pi_inj _ _ _ _ _ _ _ _ _ _ hc0) as (_ & _ & hA4 & hB4).
    eexists. split. 1: apply r_refl.
    match goal with |- _ ⊢< _ > _ ⇛η ?x : _ =>
      replace x with (app i0 j0 A4 B4 (etas Hs c1) q1) by (rasimpl ; rewrite subst_var0_shift ; reflexivity) end.
    econstructor. 1,2,4: eassumption.
    apply peta_stack_r. 2: assumption. apply pcong_peta. assumption.
Qed.

Lemma peta_pair_pi1_w Γ i j A B t i' j' A' B' a b :
  Γ ⊢< lmax i j > t ⇛η pair i' j' A' B' a b : Sigma i j A B →
  ∃ t', pi1 i j A B t →w= t' ∧ Γ ⊢< i > t' ⇛η a : A.
Proof.
  intros hv1.
  pose proof (peta_typing_r _ _ _ _ _ hv1) as hpair.
  destruct (pair_sigma_inv _ _ _ _ _ _ _ _ _ _ _ hpair) as (<- & <- & hAA & hBB & _ & _).
  destruct (peta_inv _ _ _ _ _ hv1) as (Hs & c1 & e & hHs & hc1).
  destruct Hs as [| h0 Hs].
  - cbn in e. subst c1.
    destruct (pc_pair_inv_r _ _ _ _ _ _ _ _ _ _ hc1) as (A3 & B3 & a3 & b3 & -> & _ & _ & ha3 & _ & _ & _).
    destruct (pair_sigma_inv _ _ _ _ _ _ _ _ _ _ _ (peta_typing_l _ _ _ _ _ hv1)) as (_ & _ & hA0 & _ & _ & _).
    exists a3. split. 1: (apply r_step ; constructor).
    eapply peta_conv_ty. 1: eassumption. apply conv_sym. assumption.
  - inversion hHs as [| ? ? hh0 hHs']. subst.
    destruct hh0 as [hn0 hc0].
    destruct hn0 as [i0 j0 A4 B4 | i0 j0 A4 B4 | k0]. all: cbn in e. all: try discriminate.
    inversion e. subst. cbn in hc0.
    destruct (sigma_inj _ _ _ _ _ _ _ _ _ _ hc0) as (_ & _ & hA4 & hB4).
    eexists. split. 1: apply r_refl.
    econstructor. 1,2: eassumption.
    apply peta_stack_r. 2: assumption. apply pcong_peta. assumption.
Qed.

Lemma peta_pair_pi2_w Γ i j A B t i' j' A' B' a b :
  Γ ⊢< lmax i j > t ⇛η pair i' j' A' B' a b : Sigma i j A B →
  ∃ t', pi2 i j A B t →w= t' ∧ Γ ⊢< j > t' ⇛η b : B <[ (pi1 i j A B t) .. ].
Proof.
  intros hv1.
  pose proof (peta_typing_r _ _ _ _ _ hv1) as hpair.
  destruct (pair_sigma_inv _ _ _ _ _ _ _ _ _ _ _ hpair) as (<- & <- & hAA & hBB & _ & _).
  destruct (peta_inv _ _ _ _ _ hv1) as (Hs & c1 & e & hHs & hc1).
  destruct Hs as [| h0 Hs].
  - cbn in e. subst c1.
    destruct (pc_pair_inv_r _ _ _ _ _ _ _ _ _ _ hc1) as (A3 & B3 & a3 & b3 & -> & _ & _ & _ & hb3 & _ & _).
    pose proof (peta_typing_l _ _ _ _ _ hv1) as hp.
    destruct (pair_sigma_inv _ _ _ _ _ _ _ _ _ _ _ hp) as (_ & _ & hA0 & hB0 & ha3 & _).
    assert (ht2 : Γ ⊢< j > pi2 i j A B (pair i j A3 B3 a3 b3) : B <[ (pi1 i j A B (pair i j A3 B3 a3 b3)) .. ]).
    { econstructor. all: eauto using validity_conv_left. }
    destruct (pi2_pair_typing _ _ _ _ _ _ _ _ _ _ _ _ _ ht2) as (_ & _ & hT2 & _).
    exists b3. split. 1: (apply r_step ; constructor).
    eapply peta_conv_ty_sym. 2: exact hT2.
    eapply peta_conv_ty. 1: eassumption.
    eapply conv_subst1. 1: (apply conv_sym ; eassumption).
    apply conv_refl. assumption.
  - inversion hHs as [| ? ? hh0 hHs']. subst.
    destruct hh0 as [hn0 hc0].
    destruct hn0 as [i0 j0 A4 B4 | i0 j0 A4 B4 | k0]. all: cbn in e. all: try discriminate.
    inversion e. subst. cbn in hc0.
    destruct (sigma_inj _ _ _ _ _ _ _ _ _ _ hc0) as (_ & _ & hA4 & hB4).
    eexists. split. 1: apply r_refl.
    econstructor. 1,2: eassumption.
    apply peta_stack_r. 2: assumption. apply pcong_peta. assumption.
Qed.

(** Lemma 7.11, for a congruence step; the general case follows below. *)
Lemma w_peta_cong Γ l v a a' T :
  a →w a' →
  pcong Γ l v a T →
  ∃ v', v →w= v' ∧ Γ ⊢< l > v' ⇛η a' : T.
Proof.
  intros h. induction h in l, v, T |- *. all: intros hc.
  all: pose proof (pcong_peta _ _ _ _ _ hc) as hva.
  all: pose proof (peta_typing_l _ _ _ _ _ hva) as hv.
  - (* functional β *)
    destruct (pc_app_inv_r _ _ _ _ _ _ _ _ _ _ hc) as (A0 & B0 & v1 & q & -> & hA0 & hB0 & hv1 & hq & -> & hT).
    destruct (peta_lam_w _ _ _ _ _ _ _ _ _ _ _ _ _ hv1 hq) as (v' & hv' & hv'a).
    exists v'. split. 1: assumption.
    eapply peta_conv_ty_sym. all: eassumption.
  - (* first projection β *)
    destruct (pc_pi1_inv_r _ _ _ _ _ _ _ _ _ hc) as (A0 & B0 & v1 & -> & hA0 & hB0 & hv1 & -> & hT).
    destruct (peta_pair_pi1_w _ _ _ _ _ _ _ _ _ _ _ _ hv1) as (v' & hv' & hv'a).
    exists v'. split. 1: assumption.
    eapply peta_conv_ty_sym. all: eassumption.
  - (* second projection β *)
    destruct (pc_pi2_inv_r _ _ _ _ _ _ _ _ _ hc) as (A0 & B0 & v1 & -> & hA0 & hB0 & hv1 & -> & hT).
    destruct (peta_pair_pi2_w _ _ _ _ _ _ _ _ _ _ _ _ hv1) as (v' & hv' & hv'a).
    exists v'. split. 1: assumption.
    eapply peta_conv_ty_sym. all: eassumption.
  - (* first recursor β *)
    destruct (pc_rec_inv_r _ _ _ _ _ _ _ _ _ hc) as (P0 & n0 & p0 & b0 & -> & hP0 & hn0 & hp0 & hb0 & -> & hT).
    pose proof (peta_nat_cong _ _ _ _ _ hn0 (nat_refl _ (peta_ctx _ _ _ _ _ hn0))) as hc0.
    rewrite (pc_zero_inv_r _ _ _ _ hc0) in *.
    exists p0. split. 1: (apply r_step ; constructor).
    eapply peta_conv_ty_sym. all: eassumption.
  - (* second recursor β *)
    destruct (pc_rec_inv_r _ _ _ _ _ _ _ _ _ hc) as (P0 & n0 & p0 & b0 & -> & hP0 & hn0 & hp0 & hb0 & -> & hT).
    pose proof (peta_nat_cong _ _ _ _ _ hn0 (nat_refl _ (peta_ctx _ _ _ _ _ hn0))) as hc0.
    destruct (pc_succ_inv_r _ _ _ _ _ hc0) as (m0 & -> & hm0).
    assert (hrec : Γ ⊢< l0 > rec l0 P0 m0 p0 b0 ⇛η rec l0 P t a b : P0 <[ m0 .. ]).
    { econstructor. all: eassumption. }
    exists (b0 <[ (rec l0 P0 m0 p0 b0) .: m0 .. ]). split. 1: (apply r_step ; constructor).
    eapply peta_conv_ty_sym. 2: eassumption.
    eapply meta_conv_peta.
    + eapply peta_subst. 1: eassumption.
      * eauto using peta_ctx.
      * eapply PSubst_two. all: eassumption.
    + unfold psucc. rasimpl. reflexivity.
  - (* application *)
    destruct (pc_app_inv_r _ _ _ _ _ _ _ _ _ _ hc) as (A0 & B0 & v1 & q & -> & hA0 & hB0 & hv1 & hq & -> & hT).
    pose proof (peta_nointro _ _ _ _ _ hv1 (red_w_is_intro _ _ h)) as hc1.
    destruct (IHh _ _ _ hc1) as (v1' & hr1 & h1').
    exists (app i j A0 B0 v1' q). split.
    + eapply (red_w_refl_ctx (λ x, app i j A0 B0 x q)). 2: assumption.
      intros. constructor. assumption.
    + eapply peta_conv_ty_sym. 2: eassumption.
      econstructor. all: eassumption.
  - (* first projection *)
    destruct (pc_pi1_inv_r _ _ _ _ _ _ _ _ _ hc) as (A0 & B0 & v1 & -> & hA0 & hB0 & hv1 & -> & hT).
    pose proof (peta_nointro _ _ _ _ _ hv1 (red_w_is_intro _ _ h)) as hc1.
    destruct (IHh _ _ _ hc1) as (v1' & hr1 & h1').
    exists (pi1 i j A0 B0 v1'). split.
    + eapply (red_w_refl_ctx (λ x, pi1 i j A0 B0 x)). 2: assumption.
      intros. constructor. assumption.
    + eapply peta_conv_ty_sym. 2: eassumption.
      econstructor. all: eassumption.
  - (* second projection *)
    destruct (pc_pi2_inv_r _ _ _ _ _ _ _ _ _ hc) as (A0 & B0 & v1 & -> & hA0 & hB0 & hv1 & -> & hT).
    pose proof (peta_nointro _ _ _ _ _ hv1 (red_w_is_intro _ _ h)) as hc1.
    destruct (IHh _ _ _ hc1) as (v1' & hr1 & h1').
    exists (pi2 i j A0 B0 v1'). split.
    + eapply (red_w_refl_ctx (λ x, pi2 i j A0 B0 x)). 2: assumption.
      intros. constructor. assumption.
    + eapply peta_conv_ty_sym.
      * econstructor. all: eassumption.
      * eapply conv_trans. 1: exact hT.
        eapply conv_sort_refl_subst1. 1: eauto using validity_conv_left.
        econstructor. 1-3: eauto using conv_refl, validity_conv_left.
        eapply red_w_refl_conv. 2: eassumption. eauto using peta_typing_l.
  - (* recursor *)
    destruct (pc_rec_inv_r _ _ _ _ _ _ _ _ _ hc) as (P0 & n0 & p0 & b0 & -> & hP0 & hn0 & hp0 & hb0 & -> & hT).
    pose proof (peta_nat_cong _ _ _ _ _ hn0 (nat_refl _ (peta_ctx _ _ _ _ _ hn0))) as hc1.
    destruct (IHh _ _ _ hc1) as (n0' & hr1 & h1').
    exists (rec l0 P0 n0' p0 b0). split.
    + eapply (red_w_refl_ctx (λ x, rec l0 P0 x p0 b0)). 2: assumption.
      intros. constructor. assumption.
    + eapply peta_conv_ty_sym.
      * econstructor. all: eassumption.
      * eapply conv_trans. 1: exact hT.
        eapply conv_sort_refl_subst1. 1: eauto using peta_typing_l.
        eapply red_w_refl_conv. 2: eassumption. eauto using peta_typing_l.
Qed.

(** Lemma 7.11: a term with a [→w]-step is not an introduction, so every step of
  [⇛η] towards it is a congruence step. *)
Lemma w_peta Γ l v a a' T :
  a →w a' →
  Γ ⊢< l > v ⇛η a : T →
  ∃ v', v →w= v' ∧ Γ ⊢< l > v' ⇛η a' : T.
Proof.
  intros h hva. eapply w_peta_cong. 1: exact h.
  exact (peta_nointro _ _ _ _ _ hva (red_w_is_intro _ _ h)).
Qed.

(** Lemma 7.11 along a weak head reduction (proof of Lemma 7.13). *)
Lemma w_peta_star Γ l T t a a' :
  a →w* a' →
  Γ ⊢< l > t ⇛η a : T →
  ∃ t', t →w* t' ∧ Γ ⊢< l > t' ⇛η a' : T.
Proof.
  intros h. apply clos_rt_rt1n_iff in h.
  induction h as [a | a a1 a' h1 _ ih] in t |- *. all: intros ht.
  - exists t. split. 1: apply rt_refl. assumption.
  - destruct (w_peta _ _ _ _ _ _ h1 ht) as (t1 & htt1 & ht1).
    destruct (ih _ ht1) as (t' & ht1t' & ht').
    exists t'. split. 2: assumption.
    eapply rt_trans. 2: eassumption. apply red_w_refl_star. assumption.
Qed.

(** Lemma 7.12 (expansions to weak head normal forms) *)
Lemma peta_whnf_head_cmp Γ l T t s :
  (∀ h, ¬ neg Γ T h) →
  whnf s →
  Γ ⊢< l > t ⇛η s : T →
  Γ ⊢ t ∼ s.
Proof.
  intros hT hs ht.
  destruct (whnf_nonneg _ _ _ _ hT (peta_typing_r _ _ _ _ _ ht) hs) as [hC | [-> | [(m & ->) | hsp]]].
  4: (apply hc_ne ; eapply peta_spine_cmp ; eassumption).
  all: eapply peta_head_cmp_r ; [ exact hT | | exact ht ] ; eauto.
Qed.

(** Lemma 7.13 (transport across backward η-steps) *)
Lemma w_eta_post Γ l T t a s :
  (∀ h, ¬ neg Γ T h) →
  whnf s →
  Γ ⊢< l > t ⇛η a : T →
  a →w* s →
  ∃ s', t →w* s' ∧ whnf s' ∧ Γ ⊢ s' ∼ s.
Proof.
  intros hT hs hta h.
  destruct (w_peta_star _ _ _ _ _ _ h hta) as (t' & htt' & ht's).
  pose proof (peta_whnf_head_cmp _ _ _ _ _ hT hs ht's) as c.
  exists t'. split. 1: assumption. split. 2: assumption.
  exact (proj1 (head_cmp_whnf _ _ _ c)).
Qed.

(** Lemma 7.2 (transport across backward β-steps) *)
Lemma w_factorisation_whnf Γ l T t a s :
  whnf s →
  Γ ⊢< l > t : T →
  t ⇛β a →
  a →w* s →
  ∃ s', t →w* s' ∧ whnf s' ∧ Γ ⊢ s' ∼ s.
Proof.
  intros hs ht hb has.
  assert (hts : t ⇛β* s).
  { eapply rt_trans. 1: apply rt_step ; exact hb. apply red_w_star_pred_beta_star. assumption. }
  destruct (w_factorisation _ _ hts) as (s' & hts' & hs's).
  destruct (pred_iota_star_whnf _ _ hs's hs) as [hs' hs's'].
  exists s'. split. 1: assumption. split. 1: assumption.
  eapply pbeta_star_head_cmp. 1: assumption. 2: eassumption.
  eapply validity_conv_right. eapply (red_w_star_conv _ _ t). all: eassumption.
Qed.

(** Lemma 7.4 (transport across forward β-steps) *)
Lemma w_pbeta_whnf Γ l T a t s :
  whnf s →
  Γ ⊢< l > a : T →
  a ⇛β t →
  a →w* s →
  ∃ s', t →w* s' ∧ whnf s' ∧ Γ ⊢ s ∼ s'.
Proof.
  intros hs ha hat has.
  destruct (w_pbeta_star _ _ _ has hat) as (s' & hss' & hts').
  assert (hst : Γ ⊢< l > s : T).
  { eapply validity_conv_right. eapply red_w_star_conv. all: eassumption. }
  pose proof (pbeta_head_cmp _ _ _ _ _ hs hst hss') as c.
  exists s'. split. 1: assumption. split. 2: assumption.
  exact (proj2 (head_cmp_whnf _ _ _ c)).
Qed.

(** ** Terms convertible to a weak head normal form (Lemma 4.4, the key lemma) *)

Lemma known_head_whnf Γ l T t w :
  (∀ h, ¬ neg Γ T h) →
  whnf w →
  Γ ⊢< l > t ≡ w : T →
  ∃ s, t ↘w s ∧ Γ ⊢ s ∼ w.
Proof.
  intros hT hw h.
  apply conv_convr in h as [ht h].
  unfold rstc in h. apply clos_rst_rst1n_iff in h.
  assert (hgen : ∃ s, t →w* s ∧ whnf s ∧ Γ ⊢ s ∼ w).
  { induction h as [t | t a w0 hta h ih] in ht, hw |- *.
    - exists t. split. 1: apply rt_refl. split. 1: assumption.
      eapply head_cmp_refl. all: eassumption.
    - assert (ha : Γ ⊢< l > a : T).
      { destruct hta as [hta | hta].
        - eapply validity_conv_right. eapply pred_be_sound. exact hta.
        - eapply validity_conv_left. eapply pred_be_sound. exact hta. }
      destruct (ih hw ha) as (sa & has & hsa & hsaw).
      enough (hs : ∃ s, t →w* s ∧ whnf s ∧ Γ ⊢ s ∼ sa).
      { destruct hs as (s & hts & hs & hssa). exists s. split. 1: assumption. split. 1: assumption.
        eapply head_cmp_trans. all: eassumption. }
      destruct hta as [[[_ hb] | he] | [[_ hb] | he]].
      + (* β-step from t to a: factorisation (Lemma 7.2) *)
        exact (w_factorisation_whnf _ _ _ _ _ _ hsa ht hb has).
      + (* η-step from t to a: postponement (Lemma 7.13) *)
        eapply w_eta_post. all: eassumption.
      + (* β-step from a to t: commutation with ⇛β (Lemma 7.4) *)
        destruct (w_pbeta_whnf _ _ _ _ _ _ hsa ha hb has) as (s & hts & hs & c).
        exists s. split. 1: assumption. split. 1: assumption.
        apply head_cmp_sym. assumption.
      + (* η-step from a to t: commutation with ⇛η (Lemma 7.9) *)
        destruct (w_eta_comm _ _ _ _ _ _ hT hsa he has) as (s & hts & hs & c).
        exists s. split. 1: assumption. split. 1: assumption.
        apply head_cmp_sym. assumption. }
  destruct hgen as (s & hts & hs & hsw).
  exists s. split. 2: assumption.
  split. all: assumption.
Qed.

(** ** Injectivity of weak head normal forms (Corollary 4.5) *)

(** Corollary 4.5 *)
Corollary whnf_injectivity Γ l T w w' :
  (∀ h, ¬ neg Γ T h) →
  whnf w →
  whnf w' →
  Γ ⊢< l > w ≡ w' : T →
  Γ ⊢ w ∼ w'.
Proof.
  intros hT hw hw' h.
  destruct (known_head_whnf _ _ _ _ _ hT hw' h) as (s & [hws _] & hsw').
  pose proof (whnf_refl _ _ (wnf_whnf _ hw) hws). subst.
  exact hsw'.
Qed.

(** Non-confusion of spines and canonical types, a consequence of Corollary 4.5
  (Section 4.2). *)

Lemma nonneg_sort Γ k :
  ⊢ Γ →
  ∀ h, ¬ neg Γ (Sort k) h.
Proof.
  intros hΓ h hh. eapply neg_sort. 1: exact hh. apply conv_refl. constructor. assumption.
Qed.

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

End Injectivity.

End Make.
