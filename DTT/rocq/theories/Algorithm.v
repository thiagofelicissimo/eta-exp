(** * Completeness of type-directed normalisation (Section 13) *)

From Stdlib Require Import Utf8 List Arith Lia Relation_Definitions Relation_Operators
  Operators_Properties.
From DTT Require Import
  core unscoped Util Ast SubstNotations RAsimpl Ast_rasimpl BasicAST Typing BasicMetaTheory
  MetaUtil Injectivity LongNormalForms Heads AnnotIrr Erasure Reduction ParallelEta
  ParallelBeta Commutation AbstractRewriting Congruence Confluence Simulation Postponement
  LongForms WeakHeadFactorisation.

Import ListNotations.
Import CombineNotations.

Set Default Goal Selector "!".

(** ** The algorithm (Definition 13.1)

  [algo Γ t v T] means that [t] normalises to [v] at type [T], [algow Γ t v C] that
  [t] normalises to [v] at the weak head normal type [C], [algo_ne Γ m n T] that the
  spine [m] normalises to [n] and has type [T], and [algo_new Γ m n C] that the spine
  [m] normalises to [n] and has the weak head normal type [C]. The rules have no
  typing premises. In the rule for dependent function types, the fresh variable is
  [var 0], and the term is weakened. *)

Definition whnf_ntype (C : term) : Prop :=
  (∀ C', ¬ C →w C') ∧ ¬ is_head C.

Inductive algo : ctx → term → term → term → Prop :=
| algo_whnf Γ t v T C :
    T →w* C →
    algow Γ t v C →
    algo Γ t v T

with algow : ctx → term → term → term → Prop :=
| algow_pi Γ i j A B t v :
    algo (Γ ,, (i , A)) (app i j (S ⋅ A) (up_ren S ⋅ B) (S ⋅ t) (var 0)) v B →
    algow Γ t (lam i j A B v) (Pi i j A B)
| algow_unit Γ l t :
    algow Γ t (star l) (Unit l)
| algow_sigma Γ i j A B t v1 v2 :
    algo Γ (pi1 i j A B t) v1 A →
    algo Γ (pi2 i j A B t) v2 (B <[ (pi1 i j A B t) .. ]) →
    algow Γ t (pair i j A B v1 v2) (Sigma i j A B)
| algow_zero Γ t :
    t →w* zero →
    algow Γ t zero Nat
| algow_succ Γ t m v :
    t →w* succ m →
    algo Γ m v Nat →
    algow Γ t (succ v) Nat
| algow_sort Γ l t k :
    t →w* Sort k →
    algow Γ t (Sort k) (Sort l)
| algow_unit_ty Γ l t k :
    t →w* Unit k →
    algow Γ t (Unit k) (Sort l)
| algow_nat Γ l t :
    t →w* Nat →
    algow Γ t Nat (Sort l)
| algow_pi_ty Γ l t i j A B vA vB :
    t →w* Pi i j A B →
    algo Γ A vA (Sort i) →
    algo (Γ ,, (i , A)) B vB (Sort j) →
    algow Γ t (Pi i j vA vB) (Sort l)
| algow_sigma_ty Γ l t i j A B vA vB :
    t →w* Sigma i j A B →
    algo Γ A vA (Sort i) →
    algo (Γ ,, (i , A)) B vB (Sort j) →
    algow Γ t (Sigma i j vA vB) (Sort l)
| algow_ne Γ t s n C T :
    whnf_ntype C →
    t →w* s →
    algo_ne Γ s n T →
    algow Γ t n C

with algo_ne : ctx → term → term → term → Prop :=
| algo_var Γ x l A :
    Γ ∋< l > x : A →
    algo_ne Γ (var x) (var x) A
| algo_app Γ i j A B i' j' A' B' m q n v :
    algo_new Γ m n (Pi i j A B) →
    algo Γ q v A →
    algo_ne Γ (app i' j' A' B' m q) (app i j A B n v) (B <[ q .. ])
| algo_pi1 Γ i j A B i' j' A' B' m n :
    algo_new Γ m n (Sigma i j A B) →
    algo_ne Γ (pi1 i' j' A' B' m) (pi1 i j A B n) A
| algo_pi2 Γ i j A B i' j' A' B' m n :
    algo_new Γ m n (Sigma i j A B) →
    algo_ne Γ (pi2 i' j' A' B' m) (pi2 i j A B n) (B <[ (pi1 i j A B m) .. ])
| algo_rec Γ l P m a b n V v1 v2 :
    algo_new Γ m n Nat →
    algo (Γ ,, (0 , Nat)) P V (Sort l) →
    algo Γ a v1 (P <[ zero .. ]) →
    algo (Γ ,, (0 , Nat) ,, (l , P)) b v2 (P <[ psucc ]) →
    algo_ne Γ (rec l P m a b) (rec l V n v1 v2) (P <[ m .. ])

with algo_new : ctx → term → term → term → Prop :=
| algo_new_whnf Γ m n T C :
    algo_ne Γ m n T →
    T →w* C →
    algo_new Γ m n C.

Scheme algo_mut := Induction for algo Sort Prop
with algow_mut := Induction for algow Sort Prop
with algo_ne_mut := Induction for algo_ne Sort Prop
with algo_new_mut := Induction for algo_new Sort Prop.

Combined Scheme algo_mutind from algo_mut, algow_mut, algo_ne_mut, algo_new_mut.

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

Lemma pred_iota_star_shape s u :
  s ⇛ι* u →
  shape s = shape u.
Proof.
  intros h. induction h as [s u h | | ]. 2: reflexivity.
  - destruct h. all: reflexivity.
  - congruence.
Qed.

Lemma annirr_shape Γ l t u T :
  Γ ⊢< l > t ≈ u : T →
  shape t = shape u.
Proof.
  intros h. induction h. all: auto.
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

Section Algorithm.

Context `{HI : Injectivity}.

Lemma peta_star_conv_ty Γ l t u A B :
  Γ ⊢< l > t ⇛η* u : A →
  Γ ⊢< S l > A ≡ B : Sort l →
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
  Γ ⊢< S i > A ≡ A' : Sort i →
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

(** ** Inversion of [⇛η*] towards terms which are not introductions (Lemma 13.2)

  We state it for [⇛η*], which contains [→η*]. *)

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
  ∃ v', v = succ v' ∧ Γ ⊢< 0 > v' ⇛η* w : Nat.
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
    Γ ⊢< S i > A0 ⇛η* A : Sort i ∧
    Γ ,, (i , A0) ⊢< S j > B0 ⇛η* B : Sort j ∧
    Γ ⊢< max i j > t0 ⇛η* t : Pi i j A0 B0 ∧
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
      assert (hAA : Γ ⊢< S i > A0 ≡ A1 : Sort i) by (apply peta_conv_sound ; exact hA0) ;
      assert (hBB : Γ ,, (i , A0) ⊢< S j > B0 ≡ B1 : Sort j) by (apply peta_conv_sound ; exact hB0) ;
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
    Γ ⊢< S i > A0 ⇛η* A : Sort i ∧
    Γ ,, (i , A0) ⊢< S j > B0 ⇛η* B : Sort j ∧
    Γ ⊢< max i j > t0 ⇛η* t : Sigma i j A0 B0.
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
      assert (hAA : Γ ⊢< S i > A0 ≡ A1 : Sort i) by (apply peta_conv_sound ; exact hA0) ;
      assert (hBB : Γ ,, (i , A0) ⊢< S j > B0 ≡ B1 : Sort j) by (apply peta_conv_sound ; exact hB0) ;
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
    Γ ⊢< S i > A0 ⇛η* A : Sort i ∧
    Γ ,, (i , A0) ⊢< S j > B0 ⇛η* B : Sort j ∧
    Γ ⊢< max i j > t0 ⇛η* t : Sigma i j A0 B0.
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
      assert (hAA : Γ ⊢< S i > A0 ≡ A1 : Sort i) by (apply peta_conv_sound ; exact hA0) ;
      assert (hBB : Γ ,, (i , A0) ⊢< S j > B0 ≡ B1 : Sort j) by (apply peta_conv_sound ; exact hB0) ;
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
    Γ ,, (0 , Nat) ⊢< S k > P0 ⇛η* P : Sort k ∧
    Γ ⊢< 0 > t0 ⇛η* t : Nat ∧
    Γ ⊢< k > a0 ⇛η* a : P0 <[ zero .. ] ∧
    Γ ,, (0 , Nat) ,, (k , P0) ⊢< k > b0 ⇛η* b : P0 <[ psucc ].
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
      assert (hPP : Γ ,, (0 , Nat) ⊢< S k > P0 ≡ P1 : Sort k) by (apply peta_conv_sound ; exact hP0) ;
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

(** ** Weak head normal forms of canonical types (Lemma 13.3) *)

Lemma peta_sort_shape Γ l t u s :
  Γ ⊢< S l > t ⇛η u : Sort l →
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
  Γ ⊢< S l > t →βη* u : Sort l →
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

(** Lemma 13.3 *)
Lemma canonical_whnf Γ l T C :
  Γ ⊢< S l > T ≡ C : Sort l →
  canonical C →
  ∃ C', T →w* C' ∧ canonical C' ∧ canonical_conv Γ C' C.
Proof.
  intros h hC.
  destruct (canonical_shape _ hC) as (s & hs).
  destruct (church_rosser _ _ _ _ _ h) as (w & hTw & hCw).
  pose proof (red_be_star_sort_shape _ _ _ _ _ hCw hs) as hws.
  destruct (pred_be_star_shape _ _ _ _ _ _ (red_be_star_pred_be _ _ _ _ _ hTw) hws)
    as (C'' & hTC'' & hC'').
  destruct (w_factorisation _ _ hTC'') as (C' & hTC' & hC'C'').
  assert (hC' : shape C' = Some s) by (rewrite (pred_iota_star_shape _ _ hC'C'') ; assumption).
  exists C'. split. 1: assumption.
  pose proof (shape_canonical _ _ hC') as hcan.
  split. 1: assumption.
  eapply injectivity. 1,2: assumption.
  eapply conv_trans. 2: exact h.
  apply conv_sym. eapply pred_beta_star_conv.
  - eapply validity_conv_left. eassumption.
  - apply red_w_star_pred_beta_star. assumption.
Qed.

(** ** Weak head normal forms of the types of neutral forms (Lemma 13.4) *)

Lemma nf_sort_shape :
  (∀ Γ l v T, Γ ⊢nf< l > v : T → ∀ k, Γ ⊢< S l > T ≡ Sort k : Sort l →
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

(** Lemma 13.4 *)
Lemma neutral_type_whnf Γ l T V :
  Γ ⊢< S l > T ≡ V : Sort l →
  Γ ⊢nf< S l > V : Sort l →
  no_neg Γ l T →
  ∃ C, T →w* C ∧ whnf_ntype C.
Proof.
  intros h hV hno.
  destruct (long_factorisation _ _ _ _ _ h hV) as (v & V' & hTv & hvV' & hV'V).
  destruct (w_factorisation_red _ _ hTv) as (C & hTC & hCv).
  exists C. split. 1: assumption.
  assert (hV' : Γ ⊢nf< S l > V' : Sort l).
  { eapply annirr_nf. 1: exact hV. apply annirr_sym. assumption. }
  apply red_eta_star_peta_star in hvV'.
  assert (hT : Γ ⊢< S l > T : Sort l) by (eapply validity_conv_left ; eassumption).
  split.
  - intros C' hC.
    destruct (proj1 nf_sort_shape _ _ _ _ hV' l (conv_refl _ _ _ _ (validity_ty_ty _ _ _ _ (nf_typing _ _ _ _ hV'))))
      as [(s & hs) | hs].
    + eapply shape_red_w. 2: eassumption.
      rewrite (pred_iota_star_shape _ _ hCv).
      eapply peta_star_inv_shape. all: eassumption.
    + eapply spine_red_w. 2: eassumption.
      eapply pred_iota_star_spine. 1: eassumption.
      eapply peta_star_spine. all: eassumption.
  - intros hh.
    assert (hTC' : Γ ⊢< S l > T ≡ C : Sort l).
    { eapply pred_beta_star_conv. 1: assumption. apply red_w_star_pred_beta_star. assumption. }
    destruct hno as (h1 & h2 & h3).
    destruct hh.
    + eapply h1. eassumption.
    + eapply h2. eassumption.
    + eapply h3. eassumption.
Qed.


(** ** Completeness (Theorem 13.5) *)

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

Lemma pred_iota_star_conv Γ l s u T :
  Γ ⊢< l > s : T →
  s ⇛ι* u →
  Γ ⊢< l > s ≡ u : T.
Proof.
  intros hs h. eapply pred_beta_star_conv. 1: eassumption.
  apply pred_iota_star_pred_beta_star. assumption.
Qed.

Lemma whnf_sort Γ l T k :
  Γ ⊢< S l > T ≡ Sort k : Sort l →
  T →w* Sort k.
Proof.
  intros h. destruct (canonical_whnf _ _ _ _ h ltac:(constructor)) as (C & hw & _ & hcc).
  inversion hcc. subst. assumption.
Qed.

Lemma whnf_unit Γ l T k :
  Γ ⊢< S l > T ≡ Unit k : Sort l →
  T →w* Unit k.
Proof.
  intros h. destruct (canonical_whnf _ _ _ _ h ltac:(constructor)) as (C & hw & _ & hcc).
  inversion hcc. subst. assumption.
Qed.

Lemma whnf_nat Γ l T :
  Γ ⊢< S l > T ≡ Nat : Sort l →
  T →w* Nat.
Proof.
  intros h. destruct (canonical_whnf _ _ _ _ h ltac:(constructor)) as (C & hw & _ & hcc).
  inversion hcc. subst. assumption.
Qed.

Lemma whnf_pi Γ l T i j A0 B0 :
  Γ ⊢< S l > T ≡ Pi i j A0 B0 : Sort l →
  ∃ A B, T →w* Pi i j A B ∧ Γ ⊢< S i > A ≡ A0 : Sort i ∧ Γ ,, (i , A) ⊢< S j > B ≡ B0 : Sort j.
Proof.
  intros h. destruct (canonical_whnf _ _ _ _ h ltac:(constructor)) as (C & hw & _ & hcc).
  inversion hcc. subst. eauto.
Qed.

Lemma whnf_sigma Γ l T i j A0 B0 :
  Γ ⊢< S l > T ≡ Sigma i j A0 B0 : Sort l →
  ∃ A B, T →w* Sigma i j A B ∧ Γ ⊢< S i > A ≡ A0 : Sort i ∧ Γ ,, (i , A) ⊢< S j > B ≡ B0 : Sort j.
Proof.
  intros h. destruct (canonical_whnf _ _ _ _ h ltac:(constructor)) as (C & hw & _ & hcc).
  inversion hcc. subst. eauto.
Qed.

(** The body of the η-expansion of [t] at [Π i j A B]. *)
Definition ebody i j A B t :=
  app i j (S ⋅ A) (up_ren S ⋅ B) (S ⋅ t) (var 0).

Lemma ebody_conv Γ i j A B t u :
  Γ ⊢< max i j > t ≡ u : Pi i j A B →
  Γ ,, (i , A) ⊢< j > ebody i j A B t ≡ ebody i j A B u : B.
Proof.
  intros h.
  assert (hPi : Γ ⊢< S (max i j) > Pi i j A B : Sort (max i j)).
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
    ∀ Δ T t, ⊢ Γ ≡ Δ → Δ ⊢< S l > T ≡ T0 : Sort l → Δ ⊢< l > t ≡ u : T →
    ∃ v, algo Δ t v T ∧ Δ ⊢< l > v ≈ u : T) ∧
  (∀ Γ l n T0, Γ ⊢ne< l > n : T0 →
    ∀ Δ T m w n', ⊢ Γ ≡ Δ → Δ ⊢< S l > T ≡ T0 : Sort l → Δ ⊢< l > m : T →
      m ⇛ι* w → Δ ⊢< l > w ⇛η* n' : T → Δ ⊢< l > n' ≈ n : T →
      ∃ n'' T', algo_ne Δ m n'' T' ∧ Δ ⊢< l > n'' ≈ n : T ∧ Δ ⊢< S l > T' ≡ T : Sort l).
Proof.
  apply nf_mutind.
  - (* universe *)
    intros Γ l hΓ Δ T t hΓΔ hT ht.
    pose proof (whnf_sort _ _ _ _ hT) as hTw.
    assert (ht' : Δ ⊢< S (S l) > t ≡ Sort l : Sort (S l)) by (eapply conv_conv ; eassumption).
    pose proof (whnf_sort _ _ _ _ ht') as htw.
    exists (Sort l). split.
    + econstructor. 1: eassumption. constructor. assumption.
    + apply annirr_refl. eapply validity_conv_right. eassumption.
  - (* Π *)
    intros Γ i j A0 B0 hA0 ihA hB0 ihB Δ T t hΓΔ hT ht.
    pose proof (whnf_sort _ _ _ _ hT) as hTw.
    assert (ht' : Δ ⊢< S (max i j) > t ≡ Pi i j A0 B0 : Sort (max i j)) by (eapply conv_conv ; eassumption).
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
    assert (ht' : Δ ⊢< S (max i j) > t ≡ Sigma i j A0 B0 : Sort (max i j)) by (eapply conv_conv ; eassumption).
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
    assert (ht' : Δ ⊢< S l > t ≡ Unit l : Sort l) by (eapply conv_conv ; eassumption).
    pose proof (whnf_unit _ _ _ _ ht') as htw.
    exists (Unit l). split.
    + econstructor. 1: eassumption. constructor. assumption.
    + apply annirr_refl. eapply validity_conv_right. eassumption.
  - (* natural numbers *)
    intros Γ hΓ Δ T t hΓΔ hT ht.
    pose proof (whnf_sort _ _ _ _ hT) as hTw.
    assert (ht' : Δ ⊢< 1 > t ≡ Nat : Sort 0) by (eapply conv_conv ; eassumption).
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
    + econstructor. 1: eassumption. constructor. assumption.
    + apply annirr_refl. eapply validity_conv_right. eassumption.
  - (* successor *)
    intros Γ v0 hv0 ih Δ T t hΓΔ hT ht.
    pose proof (whnf_nat _ _ _ hT) as hTw.
    assert (hv0' : Δ ⊢nf< 0 > v0 : Nat) by (eapply nf_conv_ctx ; eassumption).
    destruct (factorise _ _ _ _ _ ht) as (s & v & u' & hts & hsv & hvu' & hu').
    { eapply nf_conv. 1: (constructor ; eassumption). apply conv_sym. assumption. }
    destruct (ai_succ_inv _ _ _ _ _ (annirr_sym _ _ _ _ _ hu')) as (u1 & -> & hu1 & _ & _).
    destruct (peta_star_inv_succ _ _ _ _ _ hvu') as (v1 & -> & hv1).
    apply pred_iota_star_inv in hsv. cbn in hsv. destruct hsv as (s1 & -> & hs1).
    assert (hs : Δ ⊢< 0 > succ s1 : T).
    { eapply validity_conv_right. eapply red_w_star_conv. 2: eassumption.
      eapply validity_conv_left. eassumption. }
    assert (hs1t : Δ ⊢< 0 > s1 : Nat).
    { apply type_inv in hs. inversion hs. assumption. }
    destruct (ih Δ Nat s1 hΓΔ) as (v1' & hv1' & hv1'v0).
    { apply conv_refl. constructor. eapply validity_ty_ctx. eassumption. }
    { eapply conv_trans. 1: (eapply pred_beta_star_conv ; eassumption).
      eapply conv_trans.
      - eapply peta_star_conv. 2: eassumption.
        eapply pred_beta_star_typing. all: eassumption.
      - apply conv_sym. apply annirr_conv. assumption. }
    exists (succ v1'). split.
    + econstructor. 1: eassumption. econstructor. all: eassumption.
    + eapply annirr_conv_ty_sym. 2: eassumption. constructor. assumption.
  - (* λ *)
    intros Γ i j A0 B0 v0 hA0 hB0 hv0 ih Δ T t hΓΔ hT ht.
    destruct (whnf_pi _ _ _ _ _ _ _ hT) as (A & B & hTw & hAA & hBB).
    assert (hTC : Δ ⊢< S (max i j) > T ≡ Pi i j A B : Sort (max i j)).
    { eapply red_w_star_conv. 2: eassumption. eapply validity_conv_left. eassumption. }
    assert (ht' : Δ ⊢< max i j > t ≡ lam i j A0 B0 v0 : Pi i j A B) by (eapply conv_conv ; eassumption).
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
    assert (hTC : Δ ⊢< S (max i j) > T ≡ Sigma i j A B : Sort (max i j)).
    { eapply red_w_star_conv. 2: eassumption. eapply validity_conv_left. eassumption. }
    assert (ht' : Δ ⊢< max i j > t ≡ pair i j A0 B0 a b : Sigma i j A B) by (eapply conv_conv ; eassumption).
    assert (hSig : Δ ⊢< S (max i j) > Sigma i j A B : Sort (max i j)).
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
    intros Γ l n T0 V hn ihn hV ihV hT0V hno Δ T t hΓΔ hT ht.
    assert (hTV : Δ ⊢< S l > T ≡ V : Sort l).
    { eapply conv_trans. 1: eassumption. eapply conv_in_ctx_conv. all: eassumption. }
    assert (hV' : Δ ⊢nf< S l > V : Sort l) by (eapply nf_conv_ctx ; eassumption).
    assert (hno' : no_neg Δ l T).
    { eapply no_neg_conv. 1: (apply conv_sym ; exact hT). eapply no_neg_conv_ctx. all: eassumption. }
    destruct (neutral_type_whnf _ _ _ _ hTV hV' hno') as (C & hTC & hC).
    assert (hn' : Δ ⊢ne< l > n : T).
    { eapply ne_conv. 1: (eapply ne_conv_ctx ; eassumption). apply conv_sym. assumption. }
    destruct (factorise _ _ _ _ _ ht) as (s & v & n' & hts & hsv & hvn' & hn'n).
    { eapply nf_ne. all: eassumption. }
    assert (hs : Δ ⊢< l > s : T).
    { eapply validity_conv_right. eapply red_w_star_conv. 2: eassumption.
      eapply validity_conv_left. eassumption. }
    destruct (ihn Δ T s v n' hΓΔ hT hs hsv hvn' hn'n) as (n'' & T' & hs' & hn'' & hT').
    exists n''. split. 2: assumption.
    econstructor. 1: eassumption. econstructor. all: eassumption.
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
    assert (hA0Δ : Δ ⊢< S i > A0 : Sort i) by (eapply conv_in_ctx_ty ; eassumption).
    assert (hB0Δ : Δ ,, (i , A0) ⊢< S j > B0 : Sort j).
    { eapply conv_in_ctx_ty. 2: eassumption. apply ctx_conv_cons. all: assumption. }
    assert (cAmw : Δ ⊢< S i > Am ≡ Aw : Sort i) by (eapply pred_beta_star_conv ; eassumption).
    assert (cAm : Δ ⊢< S i > Am ≡ A0 : Sort i).
    { eapply conv_trans. 1: exact cAmw. eapply conv_trans.
      - eapply peta_star_conv. 2: eassumption. eapply validity_conv_right. exact cAmw.
      - apply conv_sym. assumption. }
    assert (cBmw : Δ ,, (i , Am) ⊢< S j > Bm ≡ Bw : Sort j) by (eapply pred_beta_star_conv ; eassumption).
    assert (cBm : Δ ,, (i , Am) ⊢< S j > Bm ≡ B0 : Sort j).
    { eapply conv_trans. 1: exact cBmw. eapply conv_trans.
      - eapply conv_conv_ext. 2: (apply conv_sym ; exact cAmw).
        eapply peta_star_conv. 2: eassumption.
        eapply ty_conv_ext. 2: exact cAmw. eapply validity_conv_right. exact cBmw.
      - eapply conv_conv_ext. 2: (apply conv_sym ; exact cAm). apply conv_sym. assumption. }
    assert (hPi : Δ ⊢< S (max i j) > Pi i j Am Bm ≡ Pi i j A0 B0 : Sort (max i j))
      by (apply conv_pi' ; assumption).
    assert (hPiw : Δ ⊢< S (max i j) > Pi i j Aw Bw ≡ Pi i j Am Bm : Sort (max i j)).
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
    + assert (cA : Δ ⊢< S i > A0 ≡ A : Sort i).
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
    assert (hA0Δ : Δ ⊢< S i > A0 : Sort i) by (eapply conv_in_ctx_ty ; eassumption).
    assert (hB0Δ : Δ ,, (i , A0) ⊢< S j > B0 : Sort j).
    { eapply conv_in_ctx_ty. 2: eassumption. apply ctx_conv_cons. all: assumption. }
    assert (cAmw : Δ ⊢< S i > Am ≡ Aw : Sort i) by (eapply pred_beta_star_conv ; eassumption).
    assert (cAm : Δ ⊢< S i > Am ≡ A0 : Sort i).
    { eapply conv_trans. 1: exact cAmw. eapply conv_trans.
      - eapply peta_star_conv. 2: eassumption. eapply validity_conv_right. exact cAmw.
      - apply conv_sym. assumption. }
    assert (cBmw : Δ ,, (i , Am) ⊢< S j > Bm ≡ Bw : Sort j) by (eapply pred_beta_star_conv ; eassumption).
    assert (cBm : Δ ,, (i , Am) ⊢< S j > Bm ≡ B0 : Sort j).
    { eapply conv_trans. 1: exact cBmw. eapply conv_trans.
      - eapply conv_conv_ext. 2: (apply conv_sym ; exact cAmw).
        eapply peta_star_conv. 2: eassumption.
        eapply ty_conv_ext. 2: exact cAmw. eapply validity_conv_right. exact cBmw.
      - eapply conv_conv_ext. 2: (apply conv_sym ; exact cAm). apply conv_sym. assumption. }
    assert (hSig : Δ ⊢< S (max i j) > Sigma i j Am Bm ≡ Sigma i j A0 B0 : Sort (max i j))
      by (apply conv_sigma' ; assumption).
    assert (hSigw : Δ ⊢< S (max i j) > Sigma i j Aw Bw ≡ Sigma i j Am Bm : Sort (max i j)).
    { apply conv_sym. apply conv_sigma'. 1: assumption. assumption. }
    destruct (ihn1 Δ (Sigma i j Am Bm) m1 w1 n1' hΓΔ hSig t_Wt rm1) as (n1'' & T1 & hm1a & an1'' & hT1).
    { eapply peta_star_conv_ty. all: eassumption. }
    { eapply annirr_conv_ty_sym. 2: exact hSig. apply annirr_sym. assumption. }
    destruct (whnf_sigma _ _ _ _ _ _ _ hT1) as (A & B & hT1w & hAA & hBB).
    exists (pi1 i j A B n1''), A. split.
    + eapply algo_pi1. eapply algo_new_whnf. all: eassumption.
    + assert (cA : Δ ⊢< S i > A0 ≡ A : Sort i).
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
    assert (hA0Δ : Δ ⊢< S i > A0 : Sort i) by (eapply conv_in_ctx_ty ; eassumption).
    assert (hB0Δ : Δ ,, (i , A0) ⊢< S j > B0 : Sort j).
    { eapply conv_in_ctx_ty. 2: eassumption. apply ctx_conv_cons. all: assumption. }
    assert (cAmw : Δ ⊢< S i > Am ≡ Aw : Sort i) by (eapply pred_beta_star_conv ; eassumption).
    assert (cAm : Δ ⊢< S i > Am ≡ A0 : Sort i).
    { eapply conv_trans. 1: exact cAmw. eapply conv_trans.
      - eapply peta_star_conv. 2: eassumption. eapply validity_conv_right. exact cAmw.
      - apply conv_sym. assumption. }
    assert (cBmw : Δ ,, (i , Am) ⊢< S j > Bm ≡ Bw : Sort j) by (eapply pred_beta_star_conv ; eassumption).
    assert (cBm : Δ ,, (i , Am) ⊢< S j > Bm ≡ B0 : Sort j).
    { eapply conv_trans. 1: exact cBmw. eapply conv_trans.
      - eapply conv_conv_ext. 2: (apply conv_sym ; exact cAmw).
        eapply peta_star_conv. 2: eassumption.
        eapply ty_conv_ext. 2: exact cAmw. eapply validity_conv_right. exact cBmw.
      - eapply conv_conv_ext. 2: (apply conv_sym ; exact cAm). apply conv_sym. assumption. }
    assert (hSig : Δ ⊢< S (max i j) > Sigma i j Am Bm ≡ Sigma i j A0 B0 : Sort (max i j))
      by (apply conv_sigma' ; assumption).
    assert (hSigw : Δ ⊢< S (max i j) > Sigma i j Aw Bw ≡ Sigma i j Am Bm : Sort (max i j)).
    { apply conv_sym. apply conv_sigma'. 1: assumption. assumption. }
    destruct (ihn1 Δ (Sigma i j Am Bm) m1 w1 n1' hΓΔ hSig t_Wt rm1) as (n1'' & T1 & hm1a & an1'' & hT1).
    { eapply peta_star_conv_ty. all: eassumption. }
    { eapply annirr_conv_ty_sym. 2: exact hSig. apply annirr_sym. assumption. }
    destruct (whnf_sigma _ _ _ _ _ _ _ hT1) as (A & B & hT1w & hAA & hBB).
    exists (pi2 i j A B n1''), (B <[ (pi1 i j A B m1) .. ]). split.
    + eapply algo_pi2. eapply algo_new_whnf. all: eassumption.
    + assert (cA : Δ ⊢< S i > A0 ≡ A : Sort i).
      { apply conv_sym. eapply conv_trans. all: eassumption. }
      assert (cB : Δ ,, (i , A0) ⊢< S j > B0 ≡ B : Sort j).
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
      * assert (hAs : Δ ⊢< S i > A : Sort i) by (eapply validity_conv_left ; eassumption).
        assert (hm1 : Δ ⊢< max i j > m1 : Sigma i j A B).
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
    assert (hΓΔN : ⊢ Γ ,, (0 , Nat) ≡ Δ ,, (0 , Nat)).
    { apply ctx_conv_cons. 1: assumption. constructor. assumption. }
    assert (cPmw : Δ ,, (0 , Nat) ⊢< S l > Pm ≡ Pw : Sort l) by (eapply pred_beta_star_conv ; eassumption).
    assert (cPm : Δ ,, (0 , Nat) ⊢< S l > Pm ≡ P0 : Sort l).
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
    destruct (ihP (Δ ,, (0 , Nat)) (Sort l) Pm hΓΔN) as (V & hPa & aV).
    { apply conv_refl. constructor. eapply validity_ty_ctx. exact P_Wt. }
    { assumption. }
    assert (cz : ∀ P P', Δ ,, (0 , Nat) ⊢< S l > P ≡ P' : Sort l →
      Δ ⊢< S l > P <[ zero .. ] ≡ P' <[ zero .. ] : Sort l).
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
    assert (cbv : Δ ,, (0 , Nat) ,, (l , Pm) ⊢< l > b ≡ v2 : Pm <[ psucc ]).
    { assert (cbw : Δ ,, (0 , Nat) ,, (l , Pm) ⊢< l > b ≡ bw : Pm <[ psucc ])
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
    destruct (ihv2 (Δ ,, (0 , Nat) ,, (l , Pm)) (Pm <[ psucc ]) b) as (v2'' & hb & av2'').
    { constructor. 1: assumption. apply conv_sym. eapply conv_ctx_back. all: eassumption. }
    { apply conv_psucc. assumption. }
    { assumption. }
    exists (rec l V n1'' v1'' v2''), (Pm <[ m1 .. ]). split.
    + eapply algo_rec. 2-4: eassumption. eapply algo_new_whnf. all: eassumption.
    + split.
      * eapply annirr_conv_ty_sym. 2: exact hT.
        assert (hP0Δ : Δ ,, (0 , Nat) ⊢< S l > P0 : Sort l).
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

(** Theorem 13.5 *)
Theorem algo_complete Γ l t u T :
  Γ ⊢< l > t ≡ u : T →
  Γ ⊢nf< l > u : T →
  ∃ v, algo Γ t v T ∧ Γ ⊢< l > v ≈ u : T.
Proof.
  intros h hu. eapply (proj1 algo_complete_gen). 1,4: eassumption.
  - apply ctx_conv_refl. eapply validity_conv_ctx. eassumption.
  - apply conv_refl. eapply validity_ty_ty. eapply validity_conv_left. eassumption.
Qed.

End Algorithm.
