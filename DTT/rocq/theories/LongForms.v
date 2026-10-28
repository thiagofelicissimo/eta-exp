(** * Reducts of η-long β-normal forms (Section 11) *)

From Stdlib Require Import Utf8 List Arith Lia Relation_Definitions Relation_Operators
  Operators_Properties.
From DTT Require Import core unscoped Util RAsimpl AbstractRewriting Levels.
From DTT Require Postponement.

Module Make (Import L : Levels).

Include Postponement.Make L.


Import ListNotations.
Import CombineNotations.

Set Default Goal Selector "!".

Arguments cd t : simpl nomatch.

(** ** Shapes of type formers *)

Inductive tshape :=
| ts_sort (k : level)
| ts_pi (i j : level)
| ts_sigma (i j : level)
| ts_unit (k : level)
| ts_nat.

Definition shape (t : term) : option tshape :=
  match t with
  | Sort k => Some (ts_sort k)
  | Pi i j _ _ => Some (ts_pi i j)
  | Sigma i j _ _ => Some (ts_sigma i j)
  | Unit k => Some (ts_unit k)
  | Nat => Some ts_nat
  | _ => None
  end.

Lemma canonical_shape C :
  canonical C →
  ∃ s, shape C = Some s.
Proof.
  intros []. all: eexists. all: reflexivity.
Qed.

Lemma shape_canonical C s :
  shape C = Some s →
  canonical C.
Proof.
  destruct C. all: cbn. all: try discriminate. all: constructor.
Qed.

Lemma pcong_shape_eq Γ l t c T :
  pcong Γ l t c T →
  shape c = shape t.
Proof.
  intros h. destruct h. all: reflexivity.
Qed.

Lemma etas_cons_intro h H c :
  is_head h →
  is_intro (etas (h :: H) c) = true.
Proof.
  intros hh. cbn. apply is_intro_eta. assumption.
Qed.

Lemma intro_shape t :
  is_intro t = true →
  shape t = None.
Proof.
  destruct t. all: cbn. all: congruence.
Qed.

Lemma intro_spine t :
  is_intro t = true →
  spine t →
  False.
Proof.
  intros e h. destruct h. all: discriminate.
Qed.

(** A step of [⇛η] towards a term which is not an introduction is given by a
  congruence rule followed by conversions. *)
Lemma peta_nointro Γ l t u T :
  Γ ⊢< l > t ⇛η u : T →
  is_intro u = false →
  pcong Γ l t u T.
Proof.
  intros h hu.
  destruct (peta_inv _ _ _ _ _ h) as (H & c & -> & hH & hc).
  destruct hH as [| h' H [hh _] _].
  - assumption.
  - rewrite etas_cons_intro in hu. 1: discriminate. assumption.
Qed.

Lemma shape_nointro t s :
  shape t = Some s →
  is_intro t = false.
Proof.
  destruct t. all: cbn. all: congruence.
Qed.

Lemma spine_nointro t :
  spine t →
  is_intro t = false.
Proof.
  intros h. destruct h. all: reflexivity.
Qed.

Lemma peta_star_inv_shape Γ l t u T s :
  Γ ⊢< l > t ⇛η* u : T →
  shape u = Some s →
  shape t = Some s.
Proof.
  intros h. apply clos_rt_rt1n_iff in h.
  induction h as [| t t1 u h1 h ih].
  - auto.
  - intros e. specialize (ih e).
    pose proof (peta_nointro _ _ _ _ _ h1 (shape_nointro _ _ ih)) as hc.
    rewrite <- (pcong_shape_eq _ _ _ _ _ hc). assumption.
Qed.

Lemma pred_beta_shape t u s :
  t ⇛β u →
  shape t = Some s →
  shape u = Some s.
Proof.
  intros h. destruct h. all: cbn. all: congruence.
Qed.

Lemma pred_beta_star_shape t u s :
  t ⇛β* u →
  shape t = Some s →
  shape u = Some s.
Proof.
  intros h. induction h. all: eauto using pred_beta_shape.
Qed.

Lemma annirr_shape Γ l t u T :
  Γ ⊢< l > t ≈ u : T →
  shape t = shape u.
Proof.
  intros h. induction h. all: auto.
Qed.

(** The parallel β-reducts of a spine are spines. *)
Lemma pred_beta_spine t u :
  spine t →
  t ⇛β u →
  spine u.
Proof.
  intros h. induction h in u |- *. all: intros hu. all: inversion hu. all: subst.
  all: try solve [ match goal with h : spine _ |- _ => inversion h end ].
  all: constructor. all: eauto.
Qed.

Lemma pred_beta_star_spine t u :
  spine t →
  t ⇛β* u →
  spine u.
Proof.
  intros h hu. induction hu. all: eauto using pred_beta_spine.
Qed.

Section Canonical.

Context `{HI : Injectivity}.

Lemma red_be_star_pred_be Γ l T t u :
  Γ ⊢< l > t →βη* u : T →
  rtc pred_be Γ l T t u.
Proof.
  intros h. induction h.
  - apply rt_step. apply red_be_pred_be. assumption.
  - apply rt_refl.
  - eapply rt_trans. all: eassumption.
Qed.

Lemma negh_sort Γ T h k :
  Γ ⊢ T ▹ h →
  Γ ⊢< lsucc (lsucc k) > T ≡ Sort k : Sort (lsucc k) →
  False.
Proof.
  intros hh hT.
  eapply negh_conv in hh. 2: eassumption.
  destruct hh as [hh hN].
  eapply injectivity in hN.
  - destruct hh. all: inversion hN.
  - constructor.
  - destruct hh. all: constructor.
Qed.

Lemma peta_star_conv_ty Γ l t u A B :
  Γ ⊢< l > t ⇛η* u : A →
  Γ ⊢< lsucc l > A ≡ B : Sort l →
  Γ ⊢< l > t ⇛η* u : B.
Proof.
  intros h hAB. induction h.
  - apply rt_step. eapply peta_conv_ty. all: eassumption.
  - apply rt_refl.
  - eapply rt_trans. all: eassumption.
Qed.

Lemma peta_star_conv_ctx Γ Δ l t u T :
  Γ ⊢< l > t ⇛η* u : T →
  ⊢ Γ ≡ Δ →
  Δ ⊢< l > t ⇛η* u : T.
Proof.
  intros h hc. induction h.
  - apply rt_step. eapply peta_conv_ctx. all: eassumption.
  - apply rt_refl.
  - eapply rt_trans. all: eassumption.
Qed.

Lemma peta_star_ext Γ i A A' l t u T :
  Γ ,, (i , A) ⊢< l > t ⇛η* u : T →
  Γ ⊢< lsucc i > A ≡ A' : Sort i →
  Γ ,, (i , A') ⊢< l > t ⇛η* u : T.
Proof.
  intros h hA. eapply peta_star_conv_ctx. 1: eassumption. apply ctx_conv_ext. assumption.
Qed.

Lemma red_eta_star_peta_star Γ l T t u :
  Γ ⊢< l > t →η* u : T →
  Γ ⊢< l > t ⇛η* u : T.
Proof.
  intros h. induction h.
  - apply rt_step. apply red_eta_peta. assumption.
  - apply rt_refl.
  - eapply rt_trans. all: eassumption.
Qed.

Lemma peta_star_typing_l Γ l t u T :
  Γ ⊢< l > u : T →
  Γ ⊢< l > t ⇛η* u : T →
  Γ ⊢< l > t : T.
Proof.
  intros hu h. induction h.
  - eapply peta_typing_l. eassumption.
  - assumption.
  - auto.
Qed.

(** ** Inversion of [⇛η*] towards terms which are not introductions (Lemma 11.2)

  Part (2) for each of the constructors concerned, and part (1) for type formers
  ([peta_star_inv_shape], below) and part (3) ([peta_star_spine]). *)

Lemma peta_star_inv_var Γ l v x T :
  Γ ⊢< l > v ⇛η* var x : T →
  v = var x.
Proof.
  intros h. apply clos_rt_rtn1_iff in h.
  remember (var x) as u eqn:e. induction h as [| y z h1 h ih].
  - reflexivity.
  - subst. pose proof (peta_nointro _ _ _ _ _ h1 eq_refl) as hc.
    inversion hc. subst. auto.
Qed.

Lemma peta_star_inv_zero Γ l v T :
  Γ ⊢< l > v ⇛η* zero : T →
  v = zero.
Proof.
  intros h. apply clos_rt_rtn1_iff in h.
  remember zero as u eqn:e. induction h as [| y z h1 h ih].
  - reflexivity.
  - subst. pose proof (peta_nointro _ _ _ _ _ h1 eq_refl) as hc.
    inversion hc. subst. auto.
Qed.

Lemma peta_star_inv_succ Γ l v w T :
  Γ ⊢< l > v ⇛η* succ w : T →
  ∃ v', v = succ v' ∧ Γ ⊢< lzero > v' ⇛η* w : Nat.
Proof.
  intros h. apply clos_rt_rt1n_iff in h.
  remember (succ w) as u eqn:e. induction h as [| v v1 u h1 h ih] in w, e |- *.
  - subst. eexists. split. 1: reflexivity. apply rt_refl.
  - subst. destruct (ih _ eq_refl) as (v' & -> & hv').
    pose proof (peta_nointro _ _ _ _ _ h1 eq_refl) as hc.
    inversion hc. subst.
    eexists. split. 1: reflexivity.
    eapply rt_trans. 2: eassumption. apply rt_step. assumption.
Qed.

Lemma peta_star_inv_app Γ l v i j A B t u T :
  Γ ⊢< l > v ⇛η* app i j A B t u : T →
  ∃ A0 B0 t0 u0, v = app i j A0 B0 t0 u0 ∧
    Γ ⊢< lsucc i > A0 ⇛η* A : Sort i ∧
    Γ ,, (i , A0) ⊢< lsucc j > B0 ⇛η* B : Sort j ∧
    Γ ⊢< lmax i j > t0 ⇛η* t : Pi i j A0 B0 ∧
    Γ ⊢< i > u0 ⇛η* u : A0.
Proof.
  intros h. apply clos_rt_rt1n_iff in h.
  remember (app i j A B t u) as w eqn:e. induction h as [| v v1 w h1 h ih] in A, B, t, u, e |- *.
  - subst. do 4 eexists. split. 1: reflexivity. repeat split. all: apply rt_refl.
  - subst. destruct (ih _ _ _ _ eq_refl) as (A1 & B1 & t1 & u1 & -> & hA & hB & ht & hu).
    pose proof (peta_nointro _ _ _ _ _ h1 eq_refl) as hc.
    inversion hc. subst.
    rename A0 into A0', B0 into B0'.
    match goal with
    | hA0 : _ ⊢< _ > ?A0 ⇛η A1 : _, hB0 : _ ⊢< _ > ?B0 ⇛η B1 : _,
      ht0 : _ ⊢< _ > ?t0 ⇛η t1 : _, hu0 : _ ⊢< _ > ?u0 ⇛η u1 : _ |- _ =>
      assert (hAA : Γ ⊢< lsucc i > A0 ≡ A1 : Sort i) by (apply peta_conv_sound ; exact hA0) ;
      assert (hBB : Γ ,, (i , A0) ⊢< lsucc j > B0 ≡ B1 : Sort j) by (apply peta_conv_sound ; exact hB0) ;
      exists A0, B0, t0, u0
    end.
    split. 1: reflexivity. split. 2: split. 3: split.
    + eapply rt_trans. 2: eassumption. apply rt_step. assumption.
    + eapply rt_trans. 1: (apply rt_step ; eassumption).
      eapply peta_star_ext. 1: eassumption. apply conv_sym. assumption.
    + eapply rt_trans. 1: (apply rt_step ; eassumption).
      eapply peta_star_conv_ty. 1: eassumption.
      apply conv_sym. apply conv_pi'. all: assumption.
    + eapply rt_trans. 1: (apply rt_step ; eassumption).
      eapply peta_star_conv_ty. 1: eassumption. apply conv_sym. assumption.
Qed.

Lemma peta_star_inv_pi1 Γ l v i j A B t T :
  Γ ⊢< l > v ⇛η* pi1 i j A B t : T →
  ∃ A0 B0 t0, v = pi1 i j A0 B0 t0 ∧
    Γ ⊢< lsucc i > A0 ⇛η* A : Sort i ∧
    Γ ,, (i , A0) ⊢< lsucc j > B0 ⇛η* B : Sort j ∧
    Γ ⊢< lmax i j > t0 ⇛η* t : Sigma i j A0 B0.
Proof.
  intros h. apply clos_rt_rt1n_iff in h.
  remember (pi1 i j A B t) as w eqn:e. induction h as [| v v1 w h1 h ih] in A, B, t, e |- *.
  - subst. do 3 eexists. split. 1: reflexivity. repeat split. all: apply rt_refl.
  - subst. destruct (ih _ _ _ eq_refl) as (A1 & B1 & t1 & -> & hA & hB & ht).
    pose proof (peta_nointro _ _ _ _ _ h1 eq_refl) as hc.
    inversion hc. subst.
    match goal with
    | hA0 : _ ⊢< _ > ?A0 ⇛η A1 : _, hB0 : _ ⊢< _ > ?B0 ⇛η B1 : _,
      ht0 : _ ⊢< _ > ?t0 ⇛η t1 : _ |- _ =>
      assert (hAA : Γ ⊢< lsucc i > A0 ≡ A1 : Sort i) by (apply peta_conv_sound ; exact hA0) ;
      assert (hBB : Γ ,, (i , A0) ⊢< lsucc j > B0 ≡ B1 : Sort j) by (apply peta_conv_sound ; exact hB0) ;
      exists A0, B0, t0
    end.
    split. 1: reflexivity. split. 2: split.
    + eapply rt_trans. 2: eassumption. apply rt_step. assumption.
    + eapply rt_trans. 1: (apply rt_step ; eassumption).
      eapply peta_star_ext. 1: eassumption. apply conv_sym. assumption.
    + eapply rt_trans. 1: (apply rt_step ; eassumption).
      eapply peta_star_conv_ty. 1: eassumption.
      apply conv_sym. apply conv_sigma'. all: assumption.
Qed.

Lemma peta_star_inv_pi2 Γ l v i j A B t T :
  Γ ⊢< l > v ⇛η* pi2 i j A B t : T →
  ∃ A0 B0 t0, v = pi2 i j A0 B0 t0 ∧
    Γ ⊢< lsucc i > A0 ⇛η* A : Sort i ∧
    Γ ,, (i , A0) ⊢< lsucc j > B0 ⇛η* B : Sort j ∧
    Γ ⊢< lmax i j > t0 ⇛η* t : Sigma i j A0 B0.
Proof.
  intros h. apply clos_rt_rt1n_iff in h.
  remember (pi2 i j A B t) as w eqn:e. induction h as [| v v1 w h1 h ih] in A, B, t, e |- *.
  - subst. do 3 eexists. split. 1: reflexivity. repeat split. all: apply rt_refl.
  - subst. destruct (ih _ _ _ eq_refl) as (A1 & B1 & t1 & -> & hA & hB & ht).
    pose proof (peta_nointro _ _ _ _ _ h1 eq_refl) as hc.
    inversion hc. subst.
    match goal with
    | hA0 : _ ⊢< _ > ?A0 ⇛η A1 : _, hB0 : _ ⊢< _ > ?B0 ⇛η B1 : _,
      ht0 : _ ⊢< _ > ?t0 ⇛η t1 : _ |- _ =>
      assert (hAA : Γ ⊢< lsucc i > A0 ≡ A1 : Sort i) by (apply peta_conv_sound ; exact hA0) ;
      assert (hBB : Γ ,, (i , A0) ⊢< lsucc j > B0 ≡ B1 : Sort j) by (apply peta_conv_sound ; exact hB0) ;
      exists A0, B0, t0
    end.
    split. 1: reflexivity. split. 2: split.
    + eapply rt_trans. 2: eassumption. apply rt_step. assumption.
    + eapply rt_trans. 1: (apply rt_step ; eassumption).
      eapply peta_star_ext. 1: eassumption. apply conv_sym. assumption.
    + eapply rt_trans. 1: (apply rt_step ; eassumption).
      eapply peta_star_conv_ty. 1: eassumption.
      apply conv_sym. apply conv_sigma'. all: assumption.
Qed.

Lemma peta_star_inv_rec Γ l v k P t a b T :
  Γ ⊢< l > v ⇛η* rec k P t a b : T →
  ∃ P0 t0 a0 b0, v = rec k P0 t0 a0 b0 ∧
    Γ ,, (lzero , Nat) ⊢< lsucc k > P0 ⇛η* P : Sort k ∧
    Γ ⊢< lzero > t0 ⇛η* t : Nat ∧
    Γ ⊢< k > a0 ⇛η* a : P0 <[ zero .. ] ∧
    Γ ,, (lzero , Nat) ,, (k , P0) ⊢< k > b0 ⇛η* b : P0 <[ psucc ].
Proof.
  intros h. apply clos_rt_rt1n_iff in h.
  remember (rec k P t a b) as w eqn:e. induction h as [| v v1 w h1 h ih] in P, t, a, b, e |- *.
  - subst. do 4 eexists. split. 1: reflexivity. repeat split. all: apply rt_refl.
  - subst. destruct (ih _ _ _ _ eq_refl) as (P1 & t1 & a1 & b1 & -> & hP & ht & ha & hb).
    pose proof (peta_nointro _ _ _ _ _ h1 eq_refl) as hc.
    inversion hc. subst.
    match goal with
    | hP0 : _ ⊢< _ > ?P0 ⇛η P1 : _, ht0 : _ ⊢< _ > ?t0 ⇛η t1 : _,
      ha0 : _ ⊢< _ > ?a0 ⇛η a1 : _, hb0 : _ ⊢< _ > ?b0 ⇛η b1 : _ |- _ =>
      assert (hPP : Γ ,, (lzero , Nat) ⊢< lsucc k > P0 ≡ P1 : Sort k) by (apply peta_conv_sound ; exact hP0) ;
      exists P0, t0, a0, b0
    end.
    split. 1: reflexivity. split. 2: split. 3: split.
    + eapply rt_trans. 2: eassumption. apply rt_step. assumption.
    + eapply rt_trans. 2: eassumption. apply rt_step. assumption.
    + eapply rt_trans. 1: (apply rt_step ; eassumption).
      eapply peta_star_conv_ty. 1: eassumption.
      apply conv_sym. eapply conv_subst1. 1: eassumption.
      apply conv_refl. constructor. eapply validity_ty_ctx. eapply peta_typing_l. eassumption.
    + eapply rt_trans. 1: (apply rt_step ; eassumption).
      eapply peta_star_conv_ty.
      * eapply peta_star_ext. 1: eassumption. apply conv_sym. assumption.
      * apply conv_sym. apply conv_psucc. assumption.
Qed.

(** If the target is a spine, so is the source. *)
Lemma peta_spine Γ l v w T :
  Γ ⊢< l > v ⇛η w : T →
  spine w →
  spine v.
Proof.
  intros h hw. induction hw in Γ, l, v, T, h |- *.
  all: pose proof (peta_nointro _ _ _ _ _ h eq_refl) as hc.
  all: inversion hc ; subst.
  all: constructor.
  all: eapply IHhw ; eassumption.
Qed.

Lemma peta_star_spine Γ l v w T :
  Γ ⊢< l > v ⇛η* w : T →
  spine w →
  spine v.
Proof.
  intros h. induction h. all: eauto using peta_spine.
Qed.

(** ** Types convertible to canonical types (Lemma 11.3) *)

Lemma peta_sort_shape Γ l t u s :
  Γ ⊢< lsucc l > t ⇛η u : Sort l →
  shape t = Some s →
  shape u = Some s.
Proof.
  intros h e.
  destruct (peta_inv _ _ _ _ _ h) as (H & c & -> & hH & hc).
  destruct hH as [| h' H hh _].
  - cbn [etas]. rewrite (pcong_shape_eq _ _ _ _ _ hc). assumption.
  - exfalso. eapply negh_sort. 1: exact hh.
    apply conv_refl. constructor. eapply validity_ty_ctx. eapply peta_typing_l. eassumption.
Qed.

Lemma red_be_star_sort_shape Γ l t u s :
  Γ ⊢< lsucc l > t →βη* u : Sort l →
  shape t = Some s →
  shape u = Some s.
Proof.
  intros h. induction h as [t u h | | ].
  - destruct h as [[_ h] | h].
    + apply pred_beta_shape. apply red_beta_pred_beta. assumption.
    + eapply peta_sort_shape. apply red_eta_peta. eassumption.
  - auto.
  - auto.
Qed.

Lemma pred_be_star_shape Γ l T t w s :
  rtc pred_be Γ l T t w →
  shape w = Some s →
  ∃ C, t ⇛β* C ∧ shape C = Some s.
Proof.
  intros h hw. apply clos_rt_rt1n_iff in h.
  induction h as [t | t t1 w h1 h ih].
  - exists t. split. 1: apply rt_refl. assumption.
  - destruct (ih hw) as (C1 & ht1 & hC1).
    destruct h1 as [[_ h1] | h1].
    + exists C1. split. 2: assumption.
      eapply rt_trans. 2: eassumption. apply rt_step. assumption.
    + destruct (postpone_normal _ _ _ _ _ C1 _ h1 ht1 (rt_refl _ _ _))
        as (v & s1 & s2 & htv & hvs1 & hs2 & hs12).
      exists v. split. 1: assumption.
      eapply peta_star_inv_shape. 1: eassumption.
      rewrite (annirr_shape _ _ _ _ _ hs12).
      eapply pred_beta_star_shape. all: eassumption.
Qed.

(** Lemma 11.3 *)
Lemma canonical_pred_beta Γ l T C :
  Γ ⊢< lsucc l > T ≡ C : Sort l →
  canonical C →
  ∃ s C'', shape C = Some s ∧ T ⇛β* C'' ∧ shape C'' = Some s.
Proof.
  intros h hC.
  destruct (canonical_shape _ hC) as (s & hs).
  destruct (church_rosser _ _ _ _ _ h) as (w & hTw & hCw).
  pose proof (red_be_star_sort_shape _ _ _ _ _ hCw hs) as hws.
  destruct (pred_be_star_shape _ _ _ _ _ _ (red_be_star_pred_be _ _ _ _ _ hTw) hws)
    as (C'' & hTC'' & hC'').
  exists s, C''. auto.
Qed.

Lemma nf_sort_shape :
  (∀ Γ l v T, Γ ⊢nf< l > v : T → ∀ k, Γ ⊢< lsucc l > T ≡ Sort k : Sort l →
    (∃ s, shape v = Some s) ∨ spine v) ∧
  (∀ Γ l n T, Γ ⊢ne< l > n : T → True).
Proof.
  apply nf_mutind.
  all: intros.
  all: try solve [ left ; eexists ; reflexivity ].
  all: try solve [ exact I ].
  all: try solve [ exfalso ; match goal with h : _ ⊢< _ > _ ≡ Sort _ : _ |- _ => inj h end ].
  - right. eapply ne_spine. eassumption.
  - eapply H. eapply conv_trans. 2: eassumption. assumption.
Qed.



(** Spines are not convertible to canonical types (Corollary 11.4). *)
Lemma spine_canonical_conv Γ l S C :
  Γ ⊢< lsucc l > S ≡ C : Sort l →
  spine S →
  canonical C →
  False.
Proof.
  intros h hS hC.
  destruct (canonical_pred_beta _ _ _ _ h hC) as (s & C'' & _ & hSC'' & hC'').
  pose proof (pred_beta_star_spine _ _ hS hSC'') as hs.
  destruct hs. all: discriminate.
Qed.

(** A type convertible to a long normal form which is not a Π-type, a Σ-type or a unit
  type has no negative head (Lemma 11.5). *)
Lemma nf_no_head_negh Γ l T V h :
  Γ ⊢< lsucc l > T ≡ V : Sort l →
  Γ ⊢nf< lsucc l > V : Sort l →
  ¬ is_head V →
  Γ ⊢ T ▹ h →
  False.
Proof.
  intros hTV hV hneg [hh hTh].
  assert (hT : Γ ⊢< lsucc l > T : Sort l) by (eapply validity_conv_left ; eassumption).
  assert (e : hlvl h = l).
  { eapply validity_conv_left in hTh. eapply sort_unique in hTh. 2: exact hT. lvl. }
  subst.
  assert (hVh : Γ ⊢< lsucc (hlvl h) > V ≡ h : Sort (hlvl h)).
  { eapply conv_trans. 2: eassumption. apply conv_sym. assumption. }
  assert (hcan : canonical h) by (destruct hh ; constructor).
  destruct (proj1 nf_sort_shape _ _ _ _ hV (hlvl h)
    (conv_refl _ _ _ _ (validity_ty_ty _ _ _ _ (nf_typing _ _ _ _ hV)))) as [(s & hs) | hs].
  - eapply injectivity in hVh. 2: eapply shape_canonical ; eassumption. 2: assumption.
    destruct hh. all: inversion hVh. all: subst. all: apply hneg. all: constructor.
  - eapply spine_canonical_conv. all: eassumption.
Qed.

End Canonical.

(** ** Auxiliary lemmas *)

Lemma last_heads_intro H m :
  is_intro m = true →
  last_heads H m = [].
Proof.
  intros e. induction H as [| h [| h' H] ih].
  - reflexivity.
  - cbn. rewrite e. reflexivity.
  - exact ih.
Qed.

Lemma is_intro_false t :
  is_intro t = false →
  is_lam t = false ∧ is_pair t = false.
Proof.
  destruct t. all: cbn. all: auto. all: discriminate.
Qed.

Section Long.

Context `{HI : Injectivity}.

Lemma peta_cd Γ l t c T :
  Γ ⊢< l > t ⇛η c : T →
  Γ ⊢< l > t ≡ cd c : T.
Proof.
  intros h. eapply conv_trans. 1: apply peta_conv_sound ; eassumption.
  apply cd_conv. eapply peta_typing_r. eassumption.
Qed.

Ltac no_heads hH :=
  destruct hH as [| ? ? ?hh0 ?] ;
  [ | exfalso ; first [ eapply negh_sort ; eassumption | eapply negh_nat ; eassumption ] ].

(** Lemma 11.6, together with the statement (2) about neutral forms of its proof. *)
Lemma long_cd_gen :
  (∀ Γ l v T, Γ ⊢nf< l > v : T → ∀ u, Γ ⊢< l > v ⇛η u : T → Γ ⊢< l > cd u ≈ v : T) ∧
  (∀ Γ l n T, Γ ⊢ne< l > n : T → ∀ u, Γ ⊢< l > n ⇛η u : T →
    ∃ H c, u = etas H c ∧ neghs Γ T H ∧ pcong Γ l n c T ∧ is_intro c = false ∧
      Γ ⊢< l > cd c ≈ n : T).
Proof.
  apply nf_mutind.
  - (* universe *)
    intros Γ l hΓ u hu.
    destruct (peta_inv _ _ _ _ _ hu) as (H & c & -> & hH & hc).
    inversion hc. subst. no_heads hH.
    cbn. apply annirr_refl. constructor. assumption.
  - (* Π *)
    intros Γ i j A B hA ihA hB ihB u hu.
    destruct (peta_inv _ _ _ _ _ hu) as (H & c & -> & hH & hc).
    destruct (pc_pi_inv _ _ _ _ _ _ _ _ hc) as (A1 & B1 & -> & hA1 & hB1 & _ & hT).
    no_heads hH. cbn [etas].
    change (cd (Pi i j A1 B1)) with (Pi i j (cd A1) (cd B1)).
    eapply ai_pi_at.
    + apply peta_cd. eassumption.
    + apply ihA. assumption.
    + apply ihB. assumption.
  - (* Σ *)
    intros Γ i j A B hA ihA hB ihB u hu.
    destruct (peta_inv _ _ _ _ _ hu) as (H & c & -> & hH & hc).
    destruct (pc_sigma_inv _ _ _ _ _ _ _ _ hc) as (A1 & B1 & -> & hA1 & hB1 & _ & hT).
    no_heads hH. cbn [etas].
    change (cd (Sigma i j A1 B1)) with (Sigma i j (cd A1) (cd B1)).
    eapply ai_sigma_at.
    + apply peta_cd. eassumption.
    + apply ihA. assumption.
    + apply ihB. assumption.
  - (* unit type *)
    intros Γ l hΓ u hu.
    destruct (peta_inv _ _ _ _ _ hu) as (H & c & -> & hH & hc).
    inversion hc. subst. no_heads hH.
    cbn. apply annirr_refl. constructor. assumption.
  - (* natural numbers *)
    intros Γ hΓ u hu.
    destruct (peta_inv _ _ _ _ _ hu) as (H & c & -> & hH & hc).
    inversion hc. subst. no_heads hH.
    cbn. apply annirr_refl. constructor. assumption.
  - (* unit *)
    intros Γ l hΓ u hu.
    destruct (peta_inv _ _ _ _ _ hu) as (H & c & -> & hH & hc).
    pose proof (pc_atom_inv _ _ _ _ _ hc) as e. cbn in e. subst.
    eapply annirr_trans.
    1:{ eapply cd_etas. 2: eassumption. constructor. assumption. }
    rewrite last_heads_intro by reflexivity.
    cbn. apply annirr_refl. constructor. assumption.
  - (* zero *)
    intros Γ hΓ u hu.
    rewrite (peta_zero_inv _ _ _ _ hu).
    cbn. apply annirr_refl. constructor. assumption.
  - (* successor *)
    intros Γ v hv ih u hu.
    destruct (peta_succ_inv _ _ _ _ _ hu) as (v' & -> & hvv).
    change (cd (succ v')) with (succ (cd v')).
    constructor. apply ih. assumption.
  - (* λ *)
    intros Γ i j A B v hA hB hv ih u hu.
    destruct (peta_inv _ _ _ _ _ hu) as (H & c & -> & hH & hc).
    pose proof (peta_typing_r _ _ _ _ _ (pcong_peta _ _ _ _ _ hc)) as hct.
    destruct (pc_lam_inv _ _ _ _ _ _ _ _ _ hc) as (A1 & B1 & v1 & -> & hA1 & hB1 & hv1 & _ & hT).
    eapply annirr_trans. 1: (eapply cd_etas ; eassumption).
    rewrite last_heads_intro by reflexivity. cbn [etas].
    change (cd (lam i j A1 B1 v1)) with (lam i j (cd A1) (cd B1) (cd v1)).
    eapply ai_lam_at.
    + apply peta_cd. eassumption.
    + apply peta_cd. eassumption.
    + apply conv_refl. assumption.
    + apply conv_refl. assumption.
    + apply ih. assumption.
  - (* pair *)
    intros Γ i j A B a b hA hB ha iha hb ihb u hu.
    destruct (peta_inv _ _ _ _ _ hu) as (H & c & -> & hH & hc).
    pose proof (peta_typing_r _ _ _ _ _ (pcong_peta _ _ _ _ _ hc)) as hct.
    destruct (pc_pair_inv _ _ _ _ _ _ _ _ _ _ hc) as (A1 & B1 & a1 & b1 & -> & hA1 & hB1 & ha1 & hb1 & _ & hT).
    eapply annirr_trans. 1: (eapply cd_etas ; eassumption).
    rewrite last_heads_intro by reflexivity. cbn [etas].
    change (cd (pair i j A1 B1 a1 b1)) with (pair i j (cd A1) (cd B1) (cd a1) (cd b1)).
    eapply ai_pair_at.
    + apply peta_cd. eassumption.
    + apply peta_cd. eassumption.
    + apply conv_refl. assumption.
    + apply conv_refl. assumption.
    + apply peta_cd. eassumption.
    + apply iha. assumption.
    + apply ihb. assumption.
  - (* neutral *)
    intros Γ l n T V hn ihn hV ihV hTV hno u hu.
    destruct (ihn _ hu) as (H & c & -> & hH & hc & hi & hcn).
    destruct hH as [| h H hh _].
    2:{ exfalso. eapply nf_no_head_negh. all: eassumption. }
    exact hcn.
  - (* conversion *)
    intros Γ l v T T' hv ih hTT u hu.
    eapply annirr_conv_ty. 2: eassumption.
    apply ih. eapply peta_conv_ty_sym. all: eassumption.
  - (* variable *)
    intros Γ x l A hΓ hx u hu.
    destruct (peta_inv _ _ _ _ _ hu) as (H & c & -> & hH & hc).
    pose proof (pc_atom_inv _ _ _ _ _ hc) as e. cbn in e. subst.
    exists H, (var x). split. 1: reflexivity.
    split. 1: assumption. split. 1: assumption. split. 1: reflexivity.
    cbn. apply annirr_refl. constructor. all: assumption.
  - (* application *)
    intros Γ i j A B n v hA hB hn ihn hv ihv u hu.
    destruct (peta_inv _ _ _ _ _ hu) as (H & c & -> & hH & hc).
    pose proof hc as hc'.
    destruct (pc_app_inv _ _ _ _ _ _ _ _ _ _ hc') as (A1 & B1 & m1 & v1 & -> & hA1 & hB1 & hm1 & hv1 & _ & hT).
    exists H, (app i j A1 B1 m1 v1). split. 1: reflexivity.
    split. 1: assumption. split. 1: assumption. split. 1: reflexivity.
    destruct (ihn _ hm1) as (K & d & -> & hK & hd & hdi & hdn).
    pose proof (pcong_peta _ _ _ _ _ hd) as hd'.
    assert (hAA : Γ ⊢< lsucc i > A ≡ A1 : Sort i) by (apply peta_conv_sound ; assumption).
    assert (hBB : Γ ,, (i , A) ⊢< lsucc j > B ≡ B1 : Sort j) by (apply peta_conv_sound ; assumption).
    assert (hPi : Γ ⊢< lsucc (lmax i j) > Pi i j A B ≡ Pi i j A1 B1 : Sort (lmax i j))
      by (apply conv_pi' ; assumption).
    assert (hd1 : Γ ⊢< lmax i j > d : Pi i j A1 B1).
    { eapply type_conv. 2: exact hPi. eapply peta_typing_r. exact hd'. }
    assert (hv1' : Γ ⊢< i > v1 : A1).
    { eapply type_conv. 2: exact hAA. eapply peta_typing_r. eassumption. }
    destruct (cd_app_etas _ _ _ _ _ _ d v1 hd1 (neghs_conv _ _ _ _ _ hK hPi) hv1') as [h1 _].
    eapply annirr_trans.
    1:{ eapply annirr_conv_ty_sym. 1: exact h1.
        eapply conv_subst1. 1: exact hBB. apply peta_conv_sound. assumption. }
    rewrite cd_app_nolam by (apply is_intro_false ; assumption).
    eapply (ai_app_at _ _ _ A B v).
    + apply peta_cd. eassumption.
    + apply peta_cd. eassumption.
    + apply conv_refl. assumption.
    + apply conv_refl. assumption.
    + apply peta_cd. eassumption.
    + exact hdn.
    + apply ihv. assumption.
  - (* first projection *)
    intros Γ i j A B n hA hB hn ihn u hu.
    destruct (peta_inv _ _ _ _ _ hu) as (H & c & -> & hH & hc).
    pose proof hc as hc'.
    destruct (pc_pi1_inv _ _ _ _ _ _ _ _ _ hc') as (A1 & B1 & m1 & -> & hA1 & hB1 & hm1 & _ & hT).
    exists H, (pi1 i j A1 B1 m1). split. 1: reflexivity.
    split. 1: assumption. split. 1: assumption. split. 1: reflexivity.
    destruct (ihn _ hm1) as (K & d & -> & hK & hd & hdi & hdn).
    pose proof (pcong_peta _ _ _ _ _ hd) as hd'.
    assert (hAA : Γ ⊢< lsucc i > A ≡ A1 : Sort i) by (apply peta_conv_sound ; assumption).
    assert (hBB : Γ ,, (i , A) ⊢< lsucc j > B ≡ B1 : Sort j) by (apply peta_conv_sound ; assumption).
    assert (hSig : Γ ⊢< lsucc (lmax i j) > Sigma i j A B ≡ Sigma i j A1 B1 : Sort (lmax i j))
      by (apply conv_sigma' ; assumption).
    assert (hd1 : Γ ⊢< lmax i j > d : Sigma i j A1 B1).
    { eapply type_conv. 2: exact hSig. eapply peta_typing_r. exact hd'. }
    destruct (cd_pi1_etas _ _ _ _ _ _ d hd1 (neghs_conv _ _ _ _ _ hK hSig)) as [h1 _].
    eapply annirr_trans.
    1:{ eapply annirr_conv_ty_sym. 1: exact h1. exact hAA. }
    rewrite cd_pi1_nopair by (apply is_intro_false ; assumption).
    eapply ai_pi1_at.
    + apply peta_cd. eassumption.
    + apply peta_cd. eassumption.
    + apply conv_refl. assumption.
    + apply conv_refl. assumption.
    + exact hdn.
  - (* second projection *)
    intros Γ i j A B n hA hB hn ihn u hu.
    destruct (peta_inv _ _ _ _ _ hu) as (H & c & -> & hH & hc).
    pose proof hc as hc'.
    destruct (pc_pi2_inv _ _ _ _ _ _ _ _ _ hc') as (A1 & B1 & m1 & -> & hA1 & hB1 & hm1 & _ & hT).
    exists H, (pi2 i j A1 B1 m1). split. 1: reflexivity.
    split. 1: assumption. split. 1: assumption. split. 1: reflexivity.
    destruct (ihn _ hm1) as (K & d & -> & hK & hd & hdi & hdn).
    pose proof (pcong_peta _ _ _ _ _ hd) as hd'.
    assert (hAA : Γ ⊢< lsucc i > A ≡ A1 : Sort i) by (apply peta_conv_sound ; assumption).
    assert (hBB : Γ ,, (i , A) ⊢< lsucc j > B ≡ B1 : Sort j) by (apply peta_conv_sound ; assumption).
    assert (hSig : Γ ⊢< lsucc (lmax i j) > Sigma i j A B ≡ Sigma i j A1 B1 : Sort (lmax i j))
      by (apply conv_sigma' ; assumption).
    assert (hd1 : Γ ⊢< lmax i j > d : Sigma i j A1 B1).
    { eapply type_conv. 2: exact hSig. eapply peta_typing_r. exact hd'. }
    assert (hp : Γ ⊢< i > pi1 i j A B n ≡ pi1 i j A1 B1 d : A).
    { econstructor. all: eauto using validity_conv_left, peta_conv_sound. }
    destruct (cd_pi2_etas _ _ _ _ _ _ d hd1 (neghs_conv _ _ _ _ _ hK hSig)) as [h1 _].
    eapply annirr_trans.
    1:{ eapply annirr_conv_ty_sym. 1: exact h1.
        eapply conv_subst1. 1: exact hBB. exact hp. }
    rewrite cd_pi2_nopair by (apply is_intro_false ; assumption).
    eapply (ai_pi2_at _ _ _ A B n).
    + apply peta_cd. eassumption.
    + apply peta_cd. eassumption.
    + apply conv_refl. assumption.
    + apply conv_refl. assumption.
    + apply peta_cd. eassumption.
    + exact hdn.
  - (* recursor *)
    intros Γ l P n v1 v2 hP ihP hn ihn hv1 ihv1 hv2 ihv2 u hu.
    destruct (peta_inv _ _ _ _ _ hu) as (H & c & -> & hH & hc).
    pose proof hc as hc'.
    destruct (pc_rec_inv _ _ _ _ _ _ _ _ _ hc') as (P1 & m1 & a1 & b1 & -> & hP1 & hm1 & ha1 & hb1 & _ & hT).
    exists H, (rec l P1 m1 a1 b1). split. 1: reflexivity.
    split. 1: assumption. split. 1: assumption. split. 1: reflexivity.
    destruct (ihn _ hm1) as (K & d & -> & hK & hd & hdi & hdn).
    destruct hK as [| k K hk _].
    2:{ exfalso. eapply negh_nat. 1: exact hk.
        apply conv_refl. constructor. eapply validity_ty_ctx. eapply ne_typing. eassumption. }
    cbn [etas].
    assert (hnat : is_nat_intro d = false).
    { destruct (pcong_shape _ _ _ _ _ hd) as (_ & _ & ->).
      apply (spine_shape _ (ne_spine _ _ _ _ hn)). }
    rewrite cd_rec_nonat by assumption.
    eapply (ai_rec_at _ _ P n).
    + apply peta_cd. eassumption.
    + apply peta_cd. apply pcong_peta. eassumption.
    + apply ihP. assumption.
    + exact hdn.
    + apply ihv1. assumption.
    + apply ihv2. assumption.
  - (* conversion *)
    intros Γ l n T T' hn ih hTT u hu.
    destruct (ih u (peta_conv_ty_sym _ _ _ _ _ _ hu hTT)) as (H & c & e & hH & hc & hi & hcn).
    exists H, c. split. 1: assumption.
    split. 1: (eapply neghs_conv ; eassumption).
    split. 1: (eapply pcong_conv ; eassumption).
    split. 1: assumption.
    eapply annirr_conv_ty. all: eassumption.
Qed.

(** Lemma 11.6 *)
Lemma long_cd Γ l v u T :
  Γ ⊢nf< l > v : T →
  Γ ⊢< l > v ⇛η u : T →
  Γ ⊢< l > cd u ≈ v : T.
Proof.
  intros. eapply (proj1 long_cd_gen). all: eassumption.
Qed.

Lemma pbeta_star_typed Γ l T a b :
  Γ ⊢< l > a : T →
  a ⇛β* b →
  clos_refl_trans term (λ x y, Γ ⊢< l > x : T ∧ x ⇛β y) a b.
Proof.
  intros ha h. apply clos_rt_rt1n_iff in h.
  induction h as [a | a a1 b h1 h ih].
  - apply rt_refl.
  - eapply rt_trans. 1: (apply rt_step ; split ; eassumption).
    apply ih. eapply pred_beta_typing. all: eassumption.
Qed.

Lemma typed_pbeta_star Γ l T a b :
  clos_refl_trans term (λ x y, Γ ⊢< l > x : T ∧ x ⇛β y) a b →
  a ⇛β* b.
Proof.
  intros h. induction h as [a b [_ h] | | ].
  - apply rt_step. assumption.
  - apply rt_refl.
  - eapply rt_trans. all: eassumption.
Qed.

Lemma pred_be_typing_l Γ l a b T :
  pred_be Γ l a b T →
  Γ ⊢< l > a : T.
Proof.
  intros [[h _] | h]. 1: assumption. eapply peta_typing_l. eassumption.
Qed.

(** Lemma 11.7 *)
Lemma long_back Γ l t u T :
  Γ ⊢nf< l > t : T →
  rtc pred_be Γ l T t u →
  ∃ t', u ⇛β* t' ∧ Γ ⊢< l > t' ≈ t : T.
Proof.
  intros ht h. apply clos_rt_rtn1_iff in h.
  induction h as [| a u hau h ih].
  - exists t. split. 1: apply rt_refl. apply annirr_refl. apply nf_typing. assumption.
  - destruct ih as (t2 & hat2 & ht2).
    pose proof (pred_be_typing_l _ _ _ _ _ hau) as ha.
    destruct hau as [[_ hau] | hau].
    + destruct (strip _ _ (proj1 (diamond_commute _) ltac:(intros ? ? ? ? ? ; eapply pred_beta_diamond ; eassumption))
        _ _ _ hau hat2) as (d & hud & ht2d).
      exists d. split. 1: assumption.
      eapply normal_annirr_star. 2: exact ht2. 1: left ; assumption.
      apply rt_step. assumption.
    + destruct (strip _ _ (commute_sym _ _ (pbeta_peta_commute Γ l T)) _ _ _ hau
        (pbeta_star_typed _ _ _ _ _ ha hat2)) as (d & hud & ht2d).
      exists (cd d). split.
      * eapply rt_trans. 1: (eapply typed_pbeta_star ; eassumption).
        apply rt_step. apply pred_beta_cd.
      * eapply annirr_trans. 2: exact ht2.
        eapply long_cd. 2: eassumption.
        eapply annirr_nf. 1: exact ht. apply annirr_sym. assumption.
Qed.

Lemma long_back_par Γ l t u T :
  Γ ⊢nf< l > t : T →
  Γ ⊢< l > t →βη* u : T →
  ∃ t', u ⇛β* t' ∧ Γ ⊢< l > t' ≈ t : T.
Proof.
  intros ht h. apply long_back. 1: assumption.
  apply red_be_star_pred_be. assumption.
Qed.

(** Theorem 11.8 *)
Theorem long_back_red Γ l t u T :
  Γ ⊢nf< l > t : T →
  Γ ⊢< l > t →βη* u : T →
  ∃ t', u →β* t' ∧ Γ ⊢< l > t' ≈ t : T.
Proof.
  intros ht h. destruct (long_back_par _ _ _ _ _ ht h) as (t' & hut' & ht').
  exists t'. split. 2: assumption. apply pred_beta_star_red_beta_star. assumption.
Qed.

(** Corollary 11.9 *)
Corollary long_unique Γ l v v' T :
  Γ ⊢nf< l > v : T →
  Γ ⊢nf< l > v' : T →
  Γ ⊢< l > v ≡ v' : T →
  Γ ⊢< l > v ≈ v' : T.
Proof.
  intros hv hv' h.
  destruct (church_rosser _ _ _ _ _ h) as (w & hw & hw').
  destruct (long_back_par _ _ _ _ _ hv hw) as (v1 & hv1 & hv1v).
  destruct (long_back_par _ _ _ _ _ hv' hw') as (v1' & hv1' & hv1v').
  destruct (tiling _ (λ a b c hb hc, pred_beta_diamond a b c hb hc) _ _ _ hv1 hv1')
    as (w' & h1 & h2).
  eapply annirr_trans.
  - apply annirr_sym. eapply normal_annirr_star. 2,3: eassumption. left. assumption.
  - eapply normal_annirr_star. 2,3: eassumption. left. assumption.
Qed.

(** Corollary 11.10 *)
Corollary erasure_conv Γ l v v' T :
  Γ ⊢nf< l > v : T →
  Γ ⊢nf< l > v' : T →
  Γ ⊢< l > v ≡ v' : T ↔ erase v = erase v'.
Proof.
  intros hv hv'. split.
  - intros h. apply (annirr_erase Γ l _ _ T). apply long_unique. all: assumption.
  - intros e. apply annirr_conv. apply erase_nf. all: assumption.
Qed.

(** Theorem 11.11 *)
Theorem long_factorisation Γ l t u T :
  Γ ⊢< l > t ≡ u : T →
  Γ ⊢nf< l > u : T →
  ∃ v u', t →β* v ∧ Γ ⊢< l > v →η* u' : T ∧ Γ ⊢< l > u' ≈ u : T.
Proof.
  intros h hu.
  destruct (church_rosser _ _ _ _ _ h) as (w & htw & huw).
  destruct (long_back_par _ _ _ _ _ hu huw) as (u1 & hwu1 & hu1u).
  assert (htu1 : Γ ⊢< l > t →βη* u1 : T).
  { eapply rt_trans. 1: exact htw.
    apply red_beta_red_be.
    - eapply rtc_be_typing. 2: exact huw. eapply validity_conv_right. eassumption.
    - apply pred_beta_star_red_beta_star. assumption. }
  assert (hu1 : Γ ⊢nf< l > u1 : T).
  { eapply annirr_nf. 1: exact hu. apply annirr_sym. assumption. }
  destruct (normal_postponement _ _ _ _ _ hu1 htu1) as (v & u' & htv & hvu' & hu'u1).
  exists v, u'. split. 2: split. 1,2: assumption.
  eapply annirr_trans. all: eassumption.
Qed.

End Long.

End Make.
