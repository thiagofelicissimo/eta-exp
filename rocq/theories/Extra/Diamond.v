(** * Diamond properties of the parallel reductions

  Not used by the main development: complete developments and the diamond property of parallel
  β-reduction, and the diamond property of parallel η-expansion. They are used to show
  the confluence of βη-reduction (Confluence.v) and η-postponement (Postponement.v). *)

From Stdlib Require Import Utf8 List Arith Lia Relation_Definitions Relation_Operators.
From DTT Require Import core unscoped Util RAsimpl Levels UnitTypes.
From DTT.Extra Require AnnotIrr.

Module Make (Import L : Levels) (Import U : UnitTypes).

Module Export AnnotIrrL := AnnotIrr.Make L U.


Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

(** Auxiliary lemmas, used only in this part of the development. *)

Lemma ctx_nat_inv Γ :
  ⊢ Γ ,, (lzero , Nat) →
  ⊢ Γ.
Proof.
  intros h. inversion h. assumption.
Qed.

Lemma neg_conv_ctx Γ Δ T h :
  neg Γ T h →
  ⊢ Γ ≡ Δ →
  neg Δ T h.
Proof.
  intros [hh hT] hc. split. 1: assumption.
  eapply conv_in_ctx_conv. all: eassumption.
Qed.

(** Context conversion for parallel η-expansion. *)
Lemma peta_conv_ctx Γ Δ l t u T :
  ⊢ Γ ≡ Δ →
  Γ ⊢< l > t ⇛η u : T →
  Δ ⊢< l > t ⇛η u : T.
Proof.
  intros hc h. induction h in Δ, hc |- *.
  all: peta_typing. all: conv_typing.
  1:{ destruct (varty_conv_ctx _ _ _ _ _ hc (validity_ctx_conv_left _ _ hc) H0) as (A' & hx & hA').
    eapply peta_conv. 2: exact hA'.
    constructor. 2: exact hx. eapply validity_ctx_conv_right. eassumption. }
  all: econstructor.
  all: try (match goal with |- unit_on = true => assumption end).
  all: try (eapply validity_ctx_conv_right ; eassumption).
  all: try (eapply neg_conv_ctx ; eassumption).
  all: try (eapply conv_in_ctx_conv ; eassumption).
  all: first [ match goal with
    | IH : ∀ Δ, _ → Δ ⊢< _ > ?t ⇛η ?u : _ |- _ ⊢< _ > ?t ⇛η ?u : _ => eapply IH
    end | eapply conv_in_ctx_conv ; [ | eassumption ] ].
  all: repeat (apply ctx_conv_cons ; [ | first [ eassumption | constructor ; eauto using validity_ctx_conv_left ] ]).
  all: assumption.
Qed.

Lemma peta_conv_ext Γ i A A' l t u T :
  Γ ,, (i , A) ⊢< l > t ⇛η u : T →
  Γ ⊢< lsucc i > A ≡ A' : Sort i →
  Γ ,, (i , A') ⊢< l > t ⇛η u : T.
Proof.
  intros h hA. eapply peta_conv_ctx. 2: eassumption.
  apply ctx_conv_ext. assumption.
Qed.

(** ** Complete developments *)

Fixpoint cd (t : term) : term :=
  match t with
  | var x => var x
  | Sort l => Sort l
  | Pi i j A B => Pi i j (cd A) (cd B)
  | lam i j A B t => lam i j (cd A) (cd B) (cd t)
  | app i j A B (lam _ _ _ _ s) u => (cd s) <[ (cd u) .. ]
  | app i j A B t u => app i j (cd A) (cd B) (cd t) (cd u)
  | Sigma i j A B => Sigma i j (cd A) (cd B)
  | pair i j A B a b => pair i j (cd A) (cd B) (cd a) (cd b)
  | pi1 i j A B (pair _ _ _ _ a b) => cd a
  | pi1 i j A B t => pi1 i j (cd A) (cd B) (cd t)
  | pi2 i j A B (pair _ _ _ _ a b) => cd b
  | pi2 i j A B t => pi2 i j (cd A) (cd B) (cd t)
  | Unit l => Unit l
  | star l => star l
  | Nat => Nat
  | zero => zero
  | succ t => succ (cd t)
  | rec l P zero a b => cd a
  | rec l P (succ n) a b => (cd b) <[ (rec l (cd P) (cd n) (cd a) (cd b)) .: (cd n) .. ]
  | rec l P n a b => rec l (cd P) (cd n) (cd a) (cd b)
  end.

Arguments cd t : simpl nomatch.

(** ** Triangle property *)

Theorem triangle t t' :
  t ⇛β t' →
  t' ⇛β cd t.
Proof.
  intros h. induction h.
  all: try solve [ cbn ; first [ assumption | constructor ; assumption ] ].
  - (* application *)
    destruct t.
    all: try solve [ cbn ; constructor ; assumption ].
    apply pred_beta_lam_inv in h3 as (? & ? & s' & -> & _).
    apply pred_beta_lam_inv in IHh3 as (? & ? & s'' & e & _ & _ & hs).
    inversion e. subst.
    cbn. constructor. all: assumption.
  - (* first projection *)
    destruct t.
    all: try solve [ cbn ; constructor ; assumption ].
    apply pred_beta_pair_inv in h3 as (? & ? & ? & ? & -> & _).
    apply pred_beta_pair_inv in IHh3 as (? & ? & ? & ? & e & _ & _ & ? & ?).
    inversion e. subst.
    cbn. constructor. assumption.
  - (* second projection *)
    destruct t.
    all: try solve [ cbn ; constructor ; assumption ].
    apply pred_beta_pair_inv in h3 as (? & ? & ? & ? & -> & _).
    apply pred_beta_pair_inv in IHh3 as (? & ? & ? & ? & e & _ & _ & ? & ?).
    inversion e. subst.
    cbn. constructor. assumption.
  - (* recursor *)
    destruct t.
    all: try solve [ cbn ; constructor ; assumption ].
    + apply pred_beta_atom_inv in h2. cbn in h2. subst.
      cbn. constructor. assumption.
    + apply pred_beta_succ_inv in h2 as (? & -> & _).
      apply pred_beta_succ_inv in IHh2 as (? & e & ?).
      inversion e. subst.
      cbn. constructor. all: assumption.
  - (* functional β *)
    cbn. apply pred_beta_subst_one. all: assumption.
  - (* second recursor β *)
    cbn. apply pred_beta_subst_two. 1,2: assumption.
    constructor. all: assumption.
Qed.

Corollary pred_beta_cd t :
  t ⇛β cd t.
Proof.
  apply triangle. apply pred_beta_refl.
Qed.

(** ** Diamond property *)

Theorem pred_beta_diamond t t1 t2 :
  t ⇛β t1 →
  t ⇛β t2 →
  ∃ t3, t1 ⇛β t3 ∧ t2 ⇛β t3.
Proof.
  intros h1 h2.
  exists (cd t). split. all: apply triangle. all: assumption.
Qed.

(** ** Compatibility rules at convertible terms

  The compatibility rules of [⇛η] can be applied to a term whose immediate subterms are
  convertible to the ones of a term [t], with reductions at the premises of [t]. The
  type annotations of abstractions, applications, pairs and projections are only
  required to be convertible to the ones of [t]. *)

Lemma peta_pi_at Γ i j A A1 A3 B1 B3 :
  Γ ⊢< lsucc i > A ≡ A1 : Sort i →
  Γ ⊢< lsucc i > A1 ⇛η A3 : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B1 ⇛η B3 : Sort j →
  Γ ⊢< lsucc (lmax i j) > Pi i j A1 B1 ⇛η Pi i j A3 B3 : Sort (lmax i j).
Proof.
  intros hA hA1 hB1. constructor. 1: assumption.
  eapply peta_conv_ext. all: eassumption.
Qed.
Lemma peta_sigma_at Γ i j A A1 A3 B1 B3 :
  Γ ⊢< lsucc i > A ≡ A1 : Sort i →
  Γ ⊢< lsucc i > A1 ⇛η A3 : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B1 ⇛η B3 : Sort j →
  Γ ⊢< lsucc (lmax i j) > Sigma i j A1 B1 ⇛η Sigma i j A3 B3 : Sort (lmax i j).
Proof.
  intros hA hA1 hB1. constructor. 1: assumption.
  eapply peta_conv_ext. all: eassumption.
Qed.

Lemma peta_lam_at Γ i j A B A1 B1 t1 A3 B3 t3 :
  Γ ⊢< lsucc i > A ≡ A1 : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B1 : Sort j →
  Γ ⊢< lsucc i > A ≡ A3 : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B3 : Sort j →
  Γ ,, (i , A) ⊢< j > t1 ⇛η t3 : B →
  Γ ⊢< lmax i j > lam i j A1 B1 t1 ⇛η lam i j A3 B3 t3 : Pi i j A B.
Proof.
  intros hA hB hA3 hB3 ht1.
  eapply peta_conv_ty_sym. 2: (apply conv_pi' ; [ exact hA | exact hB ]).
  constructor.
  - eauto using conv_trans, conv_sym.
  - eapply conv_conv_ext. 2: eassumption. eauto using conv_trans, conv_sym.
  - eapply peta_conv_ext. 2: eassumption.
    eapply peta_conv_ty. all: eassumption.
Qed.

Lemma peta_app_at Γ i j A B u A1 B1 t1 u1 A3 B3 t3 u3 :
  Γ ⊢< lsucc i > A ≡ A1 : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B1 : Sort j →
  Γ ⊢< i > u ≡ u1 : A →
  Γ ⊢< lsucc i > A ≡ A3 : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B3 : Sort j →
  Γ ⊢< lmax i j > t1 ⇛η t3 : Pi i j A B →
  Γ ⊢< i > u1 ⇛η u3 : A →
  Γ ⊢< j > app i j A1 B1 t1 u1 ⇛η app i j A3 B3 t3 u3 : B <[ u .. ].
Proof.
  intros hA hB hu hA3 hB3 ht1 hu1.
  eapply peta_conv_ty_sym. 2: (eapply conv_subst1 ; [ exact hB | exact hu ]).
  constructor.
  - eauto using conv_trans, conv_sym.
  - eapply conv_conv_ext. 2: eassumption. eauto using conv_trans, conv_sym.
  - eapply peta_conv_ty. 1: eassumption. apply conv_pi'. all: assumption.
  - eapply peta_conv_ty. all: eassumption.
Qed.

Lemma peta_pair_at Γ i j A B a A1 B1 a1 b1 A3 B3 a3 b3 :
  Γ ⊢< lsucc i > A ≡ A1 : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B1 : Sort j →
  Γ ⊢< i > a ≡ a1 : A →
  Γ ⊢< lsucc i > A ≡ A3 : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B3 : Sort j →
  Γ ⊢< i > a1 ⇛η a3 : A →
  Γ ⊢< j > b1 ⇛η b3 : B <[ a .. ] →
  Γ ⊢< lmax i j > pair i j A1 B1 a1 b1 ⇛η pair i j A3 B3 a3 b3 : Sigma i j A B.
Proof.
  intros hA hB ha hA3 hB3 ha1 hb1.
  eapply peta_conv_ty_sym. 2: (apply conv_sigma' ; [ exact hA | exact hB ]).
  constructor.
  - eauto using conv_trans, conv_sym.
  - eapply conv_conv_ext. 2: eassumption. eauto using conv_trans, conv_sym.
  - eapply peta_conv_ty. all: eassumption.
  - eapply peta_conv_ty. 1: eassumption. eapply conv_subst1. all: eassumption.
Qed.

Lemma peta_pi1_at Γ i j A B A1 B1 t1 A3 B3 t3 :
  Γ ⊢< lsucc i > A ≡ A1 : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B1 : Sort j →
  Γ ⊢< lsucc i > A ≡ A3 : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B3 : Sort j →
  Γ ⊢< lmax i j > t1 ⇛η t3 : Sigma i j A B →
  Γ ⊢< i > pi1 i j A1 B1 t1 ⇛η pi1 i j A3 B3 t3 : A.
Proof.
  intros hA hB hA3 hB3 ht1.
  eapply peta_conv_ty_sym. 2: exact hA.
  constructor.
  - eauto using conv_trans, conv_sym.
  - eapply conv_conv_ext. 2: eassumption. eauto using conv_trans, conv_sym.
  - eapply peta_conv_ty. 1: eassumption. apply conv_sigma'. all: assumption.
Qed.

Lemma peta_pi2_at Γ i j A B t A1 B1 t1 A3 B3 t3 :
  Γ ⊢< lsucc i > A ≡ A1 : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B1 : Sort j →
  Γ ⊢< lmax i j > t ≡ t1 : Sigma i j A B →
  Γ ⊢< lsucc i > A ≡ A3 : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B3 : Sort j →
  Γ ⊢< lmax i j > t1 ⇛η t3 : Sigma i j A B →
  Γ ⊢< j > pi2 i j A1 B1 t1 ⇛η pi2 i j A3 B3 t3 : B <[ (pi1 i j A B t) .. ].
Proof.
  intros hA hB ht hA3 hB3 ht1.
  assert (hp : Γ ⊢< i > pi1 i j A B t ≡ pi1 i j A1 B1 t1 : A).
  { econstructor. all: eauto using validity_conv_left. }
  eapply peta_conv_ty_sym. 2: (eapply conv_subst1 ; [ exact hB | exact hp ]).
  constructor.
  - eauto using conv_trans, conv_sym.
  - eapply conv_conv_ext. 2: eassumption. eauto using conv_trans, conv_sym.
  - eapply peta_conv_ty. 1: eassumption. apply conv_sigma'. all: assumption.
Qed.

Lemma peta_rec_at Γ l P t P1 t1 a1 b1 P3 t3 a3 b3 :
  Γ ,, (lzero , Nat) ⊢< lsucc l > P ≡ P1 : Sort l →
  Γ ⊢< lzero > t ≡ t1 : Nat →
  Γ ,, (lzero , Nat) ⊢< lsucc l > P1 ⇛η P3 : Sort l →
  Γ ⊢< lzero > t1 ⇛η t3 : Nat →
  Γ ⊢< l > a1 ⇛η a3 : P <[ zero .. ] →
  Γ ,, (lzero , Nat) ,, (l , P) ⊢< l > b1 ⇛η b3 : P <[ psucc ] →
  Γ ⊢< l > rec l P1 t1 a1 b1 ⇛η rec l P3 t3 a3 b3 : P <[ t .. ].
Proof.
  intros hP ht hP1 ht1 ha1 hb1.
  eapply peta_conv_ty_sym. 2: (eapply conv_subst1 ; eassumption).
  constructor.
  - assumption.
  - assumption.
  - eapply peta_conv_ty. 1: eassumption.
    eapply conv_subst1. 1: eassumption.
    apply conv_refl. constructor. eauto using validity_conv_ctx, ctx_nat_inv.
  - eapply peta_conv_ext. 2: eassumption.
    eapply peta_conv_ty. 1: eassumption. apply conv_psucc. assumption.
Qed.

(** ** The diamond property of parallel η-expansion *)

Lemma pc_pi_inv Γ l i j A B c T :
  pcong Γ l (Pi i j A B) c T →
  ∃ A' B', c = Pi i j A' B' ∧
    Γ ⊢< lsucc i > A ⇛η A' : Sort i ∧
    Γ ,, (i , A) ⊢< lsucc j > B ⇛η B' : Sort j ∧
    l = lsucc (lmax i j) ∧
    Γ ⊢< lsucc (lsucc (lmax i j)) > T ≡ Sort (lmax i j) : Sort (lsucc (lmax i j)).
Proof.
  intros h. inversion h. subst. eauto 10.
Qed.
Lemma pc_sigma_inv Γ l i j A B c T :
  pcong Γ l (Sigma i j A B) c T →
  ∃ A' B', c = Sigma i j A' B' ∧
    Γ ⊢< lsucc i > A ⇛η A' : Sort i ∧
    Γ ,, (i , A) ⊢< lsucc j > B ⇛η B' : Sort j ∧
    l = lsucc (lmax i j) ∧
    Γ ⊢< lsucc (lsucc (lmax i j)) > T ≡ Sort (lmax i j) : Sort (lsucc (lmax i j)).
Proof.
  intros h. inversion h. subst. eauto 10.
Qed.
Lemma pc_succ_inv Γ l t c T :
  pcong Γ l (succ t) c T →
  ∃ t', c = succ t' ∧
    Γ ⊢< lzero > t ⇛η t' : Nat ∧
    l = lzero ∧
    Γ ⊢< lsucc lzero > T ≡ Nat : Sort lzero.
Proof.
  intros h. inversion h. subst. eauto 10.
Qed.

Theorem peta_diamond Γ l t t1 t2 T :
  Γ ⊢< l > t ⇛η t1 : T →
  Γ ⊢< l > t ⇛η t2 : T →
  ∃ t3, Γ ⊢< l > t1 ⇛η t3 : T ∧ Γ ⊢< l > t2 ⇛η t3 : T.
Proof.
  induction t in Γ, l, T, t1, t2 |- * ; intros h1 h2.
  all: destruct (peta_inv _ _ _ _ _ h1) as (H1 & c1 & -> & hH1 & hc1).
  all: destruct (peta_inv _ _ _ _ _ h2) as (H2 & c2 & -> & hH2 & hc2).
  all: enough (hc3 : ∃ c3, Γ ⊢< l > c1 ⇛η c3 : T ∧ Γ ⊢< l > c2 ⇛η c3 : T) by (
    destruct hc3 as (c3 & h13 & h23) ;
    exists (etas H2 (etas H1 c3)) ; split ; [
      apply peta_stack_r ; [ apply peta_stack | ] ; assumption
    | apply peta_stack ; [ apply peta_stack_r | ] ; assumption ]).
  all: try solve [
    pose proof (pc_atom_inv _ _ _ _ _ hc1) as e1 ; pose proof (pc_atom_inv _ _ _ _ _ hc2) as e2 ;
    cbn in e1, e2 ; subst ; eexists ; split ; eapply pcong_peta ; eassumption ].
  - (* Π *)
    destruct (pc_pi_inv _ _ _ _ _ _ _ _ hc1) as (A1 & B1 & -> & hA1 & hB1 & -> & hT).
    destruct (pc_pi_inv _ _ _ _ _ _ _ _ hc2) as (A2 & B2 & -> & hA2 & hB2 & _ & _).
    destruct (IHt1 _ _ _ _ _ hA1 hA2) as (A3 & hA13 & hA23).
    destruct (IHt2 _ _ _ _ _ hB1 hB2) as (B3 & hB13 & hB23).
    eexists. split.
    all: eapply peta_conv_ty_sym ; [ eapply peta_pi_at | eassumption ].
    all: eauto using peta_conv_sound.
  - (* λ *)
    destruct (pc_lam_inv _ _ _ _ _ _ _ _ _ hc1) as (A1 & B1 & s1 & -> & hA1 & hB1 & hs1 & -> & hT).
    destruct (pc_lam_inv _ _ _ _ _ _ _ _ _ hc2) as (A2 & B2 & s2 & -> & hA2 & hB2 & hs2 & _ & _).
    destruct (IHt3 _ _ _ _ _ hs1 hs2) as (s3 & hs13 & hs23).
    eexists (lam _ _ A1 B1 s3). split.
    all: eapply peta_conv_ty_sym ; [ eapply peta_lam_at | eassumption ].
    all: eauto using peta_conv_sound.
  - (* application *)
    destruct (pc_app_inv _ _ _ _ _ _ _ _ _ _ hc1) as (A1 & B1 & s1 & u1 & -> & hA1 & hB1 & hs1 & hu1 & -> & hT).
    destruct (pc_app_inv _ _ _ _ _ _ _ _ _ _ hc2) as (A2 & B2 & s2 & u2 & -> & hA2 & hB2 & hs2 & hu2 & _ & _).
    destruct (IHt3 _ _ _ _ _ hs1 hs2) as (s3 & hs13 & hs23).
    destruct (IHt4 _ _ _ _ _ hu1 hu2) as (u3 & hu13 & hu23).
    eexists (app _ _ A1 B1 s3 u3). split.
    all: eapply peta_conv_ty_sym ; [ eapply peta_app_at | eassumption ].
    all: eauto using peta_conv_sound.
  - (* Σ *)
    destruct (pc_sigma_inv _ _ _ _ _ _ _ _ hc1) as (A1 & B1 & -> & hA1 & hB1 & -> & hT).
    destruct (pc_sigma_inv _ _ _ _ _ _ _ _ hc2) as (A2 & B2 & -> & hA2 & hB2 & _ & _).
    destruct (IHt1 _ _ _ _ _ hA1 hA2) as (A3 & hA13 & hA23).
    destruct (IHt2 _ _ _ _ _ hB1 hB2) as (B3 & hB13 & hB23).
    eexists. split.
    all: eapply peta_conv_ty_sym ; [ eapply peta_sigma_at | eassumption ].
    all: eauto using peta_conv_sound.
  - (* pair *)
    destruct (pc_pair_inv _ _ _ _ _ _ _ _ _ _ hc1) as (A1 & B1 & a1 & b1 & -> & hA1 & hB1 & ha1 & hb1 & -> & hT).
    destruct (pc_pair_inv _ _ _ _ _ _ _ _ _ _ hc2) as (A2 & B2 & a2 & b2 & -> & hA2 & hB2 & ha2 & hb2 & _ & _).
    destruct (IHt3 _ _ _ _ _ ha1 ha2) as (a3 & ha13 & ha23).
    destruct (IHt4 _ _ _ _ _ hb1 hb2) as (b3 & hb13 & hb23).
    eexists (pair _ _ A1 B1 a3 b3). split.
    all: eapply peta_conv_ty_sym ; [ eapply peta_pair_at | eassumption ].
    all: eauto using peta_conv_sound.
  - (* first projection *)
    destruct (pc_pi1_inv _ _ _ _ _ _ _ _ _ hc1) as (A1 & B1 & s1 & -> & hA1 & hB1 & hs1 & -> & hT).
    destruct (pc_pi1_inv _ _ _ _ _ _ _ _ _ hc2) as (A2 & B2 & s2 & -> & hA2 & hB2 & hs2 & _ & _).
    destruct (IHt3 _ _ _ _ _ hs1 hs2) as (s3 & hs13 & hs23).
    eexists (pi1 _ _ A1 B1 s3). split.
    all: eapply peta_conv_ty_sym ; [ eapply peta_pi1_at | eassumption ].
    all: eauto using peta_conv_sound.
  - (* second projection *)
    destruct (pc_pi2_inv _ _ _ _ _ _ _ _ _ hc1) as (A1 & B1 & s1 & -> & hA1 & hB1 & hs1 & -> & hT).
    destruct (pc_pi2_inv _ _ _ _ _ _ _ _ _ hc2) as (A2 & B2 & s2 & -> & hA2 & hB2 & hs2 & _ & _).
    destruct (IHt3 _ _ _ _ _ hs1 hs2) as (s3 & hs13 & hs23).
    eexists (pi2 _ _ A1 B1 s3). split.
    all: eapply peta_conv_ty_sym ; [ eapply peta_pi2_at | eassumption ].
    all: eauto using peta_conv_sound.
  - (* successor *)
    destruct (pc_succ_inv _ _ _ _ _ hc1) as (s1 & -> & hs1 & -> & hT).
    destruct (pc_succ_inv _ _ _ _ _ hc2) as (s2 & -> & hs2 & _ & _).
    destruct (IHt _ _ _ _ _ hs1 hs2) as (s3 & hs13 & hs23).
    eexists. split.
    all: eapply peta_conv_ty_sym ; [ constructor ; eassumption | eassumption ].
  - (* recursor *)
    destruct (pc_rec_inv _ _ _ _ _ _ _ _ _ hc1) as (P1 & n1 & a1 & b1 & -> & hP1 & hn1 & ha1 & hb1 & -> & hT).
    destruct (pc_rec_inv _ _ _ _ _ _ _ _ _ hc2) as (P2 & n2 & a2 & b2 & -> & hP2 & hn2 & ha2 & hb2 & _ & _).
    destruct (IHt1 _ _ _ _ _ hP1 hP2) as (P3 & hP13 & hP23).
    destruct (IHt2 _ _ _ _ _ hn1 hn2) as (n3 & hn13 & hn23).
    destruct (IHt3 _ _ _ _ _ ha1 ha2) as (a3 & ha13 & ha23).
    destruct (IHt4 _ _ _ _ _ hb1 hb2) as (b3 & hb13 & hb23).
    eexists. split.
    all: eapply peta_conv_ty_sym ; [ eapply peta_rec_at | eassumption ].
    all: eauto using peta_conv_sound.
Qed.

End Make.
