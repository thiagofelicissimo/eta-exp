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

End Algorithm.
