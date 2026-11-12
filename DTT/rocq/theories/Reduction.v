(** * Reduction (Section 4): parallel β-reduction and parallel η-expansion *)

From Stdlib Require Import Utf8 List Arith Lia Relation_Definitions Relation_Operators.
From DTT Require Import core unscoped Util RAsimpl Levels.
From DTT Require HeadComparison.

Module Make (Import L : Levels).

Include HeadComparison.Make L.


Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

(** ** Parallel β-reduction (Definition 4.1)

  The β-rules ignore the annotations of the redexes. *)

Reserved Notation "t ⇛β u" (at level 70).

Inductive pred_beta : term → term → Prop :=

(** Congruence rules *)

| pb_var x : var x ⇛β var x
| pb_sort l : Sort l ⇛β Sort l
| pb_pi i j A A' B B' :
    A ⇛β A' → B ⇛β B' → Pi i j A B ⇛β Pi i j A' B'
| pb_lam i j A A' B B' t t' :
    A ⇛β A' → B ⇛β B' → t ⇛β t' → lam i j A B t ⇛β lam i j A' B' t'
| pb_app i j A A' B B' t t' u u' :
    A ⇛β A' → B ⇛β B' → t ⇛β t' → u ⇛β u' → app i j A B t u ⇛β app i j A' B' t' u'
| pb_sigma i j A A' B B' :
    A ⇛β A' → B ⇛β B' → Sigma i j A B ⇛β Sigma i j A' B'
| pb_pair i j A A' B B' a a' b b' :
    A ⇛β A' → B ⇛β B' → a ⇛β a' → b ⇛β b' → pair i j A B a b ⇛β pair i j A' B' a' b'
| pb_pi1 i j A A' B B' t t' :
    A ⇛β A' → B ⇛β B' → t ⇛β t' → pi1 i j A B t ⇛β pi1 i j A' B' t'
| pb_pi2 i j A A' B B' t t' :
    A ⇛β A' → B ⇛β B' → t ⇛β t' → pi2 i j A B t ⇛β pi2 i j A' B' t'
| pb_unit l : Unit l ⇛β Unit l
| pb_star l : star l ⇛β star l
| pb_nat : Nat ⇛β Nat
| pb_zero : zero ⇛β zero
| pb_succ t t' : t ⇛β t' → succ t ⇛β succ t'
| pb_rec l P P' t t' a a' b b' :
    P ⇛β P' → t ⇛β t' → a ⇛β a' → b ⇛β b' → rec l P t a b ⇛β rec l P' t' a' b'

(** β-rules, which ignore the annotations of the redexes *)

| pb_beta_app i j A B i' j' A' B' t t' u u' :
    t ⇛β t' → u ⇛β u' → app i j A B (lam i' j' A' B' t) u ⇛β t' <[ u' .. ]
| pb_beta_pi1 i j A B i' j' A' B' t1 t1' t2 :
    t1 ⇛β t1' → pi1 i j A B (pair i' j' A' B' t1 t2) ⇛β t1'
| pb_beta_pi2 i j A B i' j' A' B' t1 t2 t2' :
    t2 ⇛β t2' → pi2 i j A B (pair i' j' A' B' t1 t2) ⇛β t2'
| pb_beta_rec_zero l P a a' b :
    a ⇛β a' → rec l P zero a b ⇛β a'
| pb_beta_rec_succ l P P' t t' a a' b b' :
    P ⇛β P' → t ⇛β t' → a ⇛β a' → b ⇛β b' →
    rec l P (succ t) a b ⇛β b' <[ (rec l P' t' a' b') .: t' .. ]

where "t ⇛β u" := (pred_beta t u).

Notation "t ⇛β* u" := (clos_refl_trans term pred_beta t u) (at level 70).

Lemma pb_beta_app' i j A B i' j' A' B' t t' u u' v :
  t ⇛β t' → u ⇛β u' → v = t' <[ u' .. ] →
  app i j A B (lam i' j' A' B' t) u ⇛β v.
Proof.
  intros ?? ->. constructor. all: assumption.
Qed.

Lemma pb_beta_rec_succ' l P P' t t' a a' b b' v :
  P ⇛β P' → t ⇛β t' → a ⇛β a' → b ⇛β b' →
  v = b' <[ (rec l P' t' a' b') .: t' .. ] →
  rec l P (succ t) a b ⇛β v.
Proof.
  intros ???? ->. constructor. all: assumption.
Qed.

(** Reflexivity, by induction on terms (Section 4.1) *)
Lemma pred_beta_refl t :
  t ⇛β t.
Proof.
  induction t. all: constructor. all: assumption.
Qed.

(** ** Eliminations of iterated expansions (Lemma 4.8(5))

  An application of an expansion along Π-types β-reduces to an application of the
  expanded term, with one contraction at the root for each element of the list, and
  similarly for projections and Σ-types. *)

Lemma app_etas H X i j A B a :
  Forall (λ h, ∃ i' j' A' B', h = Pi i' j' A' B') H →
  ∃ i' j' A' B', app i j A B (etas H X) a ⇛β* app i' j' A' B' X a.
Proof.
  intros hH. induction hH as [| h H (i1 & j1 & A1 & B1 & ->) _ ih] in i, j, A, B |- *.
  - exists i, j, A, B. apply rt_refl.
  - destruct (ih i1 j1 A1 B1) as (i' & j' & A' & B' & h').
    exists i', j', A', B'. eapply rt_trans. 2: exact h'.
    apply rt_step. cbn. eapply pb_beta_app'. 1,2: apply pred_beta_refl.
    rasimpl. rewrite subst_var0_shift. reflexivity.
Qed.

Lemma pi1_etas H X i j A B :
  Forall (λ h, ∃ i' j' A' B', h = Sigma i' j' A' B') H →
  ∃ i' j' A' B', pi1 i j A B (etas H X) ⇛β* pi1 i' j' A' B' X.
Proof.
  intros hH. induction hH as [| h H (i1 & j1 & A1 & B1 & ->) _ ih] in i, j, A, B |- *.
  - exists i, j, A, B. apply rt_refl.
  - destruct (ih i1 j1 A1 B1) as (i' & j' & A' & B' & h').
    exists i', j', A', B'. eapply rt_trans. 2: exact h'.
    apply rt_step. cbn. constructor. apply pred_beta_refl.
Qed.

Lemma pi2_etas H X i j A B :
  Forall (λ h, ∃ i' j' A' B', h = Sigma i' j' A' B') H →
  ∃ i' j' A' B', pi2 i j A B (etas H X) ⇛β* pi2 i' j' A' B' X.
Proof.
  intros hH. induction hH as [| h H (i1 & j1 & A1 & B1 & ->) _ ih] in i, j, A, B |- *.
  - exists i, j, A, B. apply rt_refl.
  - destruct (ih i1 j1 A1 B1) as (i' & j' & A' & B' & h').
    exists i', j', A', B'. eapply rt_trans. 2: exact h'.
    apply rt_step. cbn. constructor. apply pred_beta_refl.
Qed.

(** ** Parallel η-expansion (Definition 4.9) *)

Reserved Notation "Γ ⊢< l > t ⇛η u : T" (at level 50, l, t, u, T at next level).

(** The congruence rules reduce all the immediate subterms of the source, at its
  premises; the expansion and conversion rules come last, so that [econstructor]
  tries the congruence rules first. *)
Inductive peta : ctx → level → term → term → term → Prop :=

| peta_var Γ x l A :
    ⊢ Γ →
    Γ ∋< l > x : A →
    Γ ⊢< l > var x ⇛η var x : A

| peta_sort Γ l :
    ⊢ Γ →
    Γ ⊢< lsucc (lsucc l) > Sort l ⇛η Sort l : Sort (lsucc l)

| peta_pi Γ i j A B A' B' :
    Γ ⊢< lsucc i > A ⇛η A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ⇛η B' : Sort j →
    Γ ⊢< lsucc (lmax i j) > Pi i j A B ⇛η Pi i j A' B' : Sort (lmax i j)

| peta_lam Γ i j A B t A' B' t' :
    Γ ⊢< lsucc i > A ⇛η A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ⇛η B' : Sort j →
    Γ ,, (i , A) ⊢< j > t ⇛η t' : B →
    Γ ⊢< lmax i j > lam i j A B t ⇛η lam i j A' B' t' : Pi i j A B

| peta_app Γ i j A B t u A' B' t' u' :
    Γ ⊢< lsucc i > A ⇛η A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ⇛η B' : Sort j →
    Γ ⊢< lmax i j > t ⇛η t' : Pi i j A B →
    Γ ⊢< i > u ⇛η u' : A →
    Γ ⊢< j > app i j A B t u ⇛η app i j A' B' t' u' : B <[ u .. ]

| peta_sigma Γ i j A B A' B' :
    Γ ⊢< lsucc i > A ⇛η A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ⇛η B' : Sort j →
    Γ ⊢< lsucc (lmax i j) > Sigma i j A B ⇛η Sigma i j A' B' : Sort (lmax i j)

| peta_pair Γ i j A B a b A' B' a' b' :
    Γ ⊢< lsucc i > A ⇛η A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ⇛η B' : Sort j →
    Γ ⊢< i > a ⇛η a' : A →
    Γ ⊢< j > b ⇛η b' : B <[ a .. ] →
    Γ ⊢< lmax i j > pair i j A B a b ⇛η pair i j A' B' a' b' : Sigma i j A B

| peta_pi1 Γ i j A B t A' B' t' :
    Γ ⊢< lsucc i > A ⇛η A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ⇛η B' : Sort j →
    Γ ⊢< lmax i j > t ⇛η t' : Sigma i j A B →
    Γ ⊢< i > pi1 i j A B t ⇛η pi1 i j A' B' t' : A

| peta_pi2 Γ i j A B t A' B' t' :
    Γ ⊢< lsucc i > A ⇛η A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ⇛η B' : Sort j →
    Γ ⊢< lmax i j > t ⇛η t' : Sigma i j A B →
    Γ ⊢< j > pi2 i j A B t ⇛η pi2 i j A' B' t' : B <[ (pi1 i j A B t) .. ]

| peta_unit Γ l :
    ⊢ Γ →
    Γ ⊢< lsucc l > Unit l ⇛η Unit l : Sort l

| peta_star Γ l :
    ⊢ Γ →
    Γ ⊢< l > star l ⇛η star l : Unit l

| peta_nat Γ :
    ⊢ Γ →
    Γ ⊢< lsucc lzero > Nat ⇛η Nat : Sort lzero

| peta_zero Γ :
    ⊢ Γ →
    Γ ⊢< lzero > zero ⇛η zero : Nat

| peta_succ Γ t t' :
    Γ ⊢< lzero > t ⇛η t' : Nat →
    Γ ⊢< lzero > succ t ⇛η succ t' : Nat

| peta_rec Γ l P t a b P' t' a' b' :
    Γ ,, (lzero , Nat) ⊢< lsucc l > P ⇛η P' : Sort l →
    Γ ⊢< lzero > t ⇛η t' : Nat →
    Γ ⊢< l > a ⇛η a' : P <[ zero .. ] →
    Γ ,, (lzero , Nat) ,, (l , P) ⊢< l > b ⇛η b' : P <[ psucc ] →
    Γ ⊢< l > rec l P t a b ⇛η rec l P' t' a' b' : P <[ t .. ]

| peta_expand Γ l t t' T h :
    Γ ⊢< l > t ⇛η t' : T →
    neg Γ T h →
    Γ ⊢< l > t ⇛η eta_exp h t' : T

| peta_conv Γ l t t' A B :
    Γ ⊢< l > t ⇛η t' : A →
    Γ ⊢< lsucc l > A ≡ B : Sort l →
    Γ ⊢< l > t ⇛η t' : B

where "Γ ⊢< l > t ⇛η u : T" := (peta Γ l t u T).

(** ** Basic properties of parallel η-expansion (Lemma 4.10) *)

(** Lemma 4.10(1) *)
Lemma peta_refl Γ l t T :
  Γ ⊢< l > t : T →
  Γ ⊢< l > t ⇛η t : T.
Proof.
  induction 1.
  all: eauto using peta.
Qed.

(** Lemma 4.10(2) *)
Lemma peta_conv_sound Γ l t u T :
  Γ ⊢< l > t ⇛η u : T →
  Γ ⊢< l > t ≡ u : T.
Proof.
  induction 1.
  all: try solve [ econstructor ; eauto using validity_conv_left, typing ].
  all: try solve [ apply conv_refl ; eauto using typing ].
  eapply conv_trans. 1: eassumption.
  eapply eta_typing. 2: eassumption.
  eapply validity_conv_right. eassumption.
Qed.

Lemma peta_typing_l Γ l t u T :
  Γ ⊢< l > t ⇛η u : T →
  Γ ⊢< l > t : T.
Proof.
  intros h. eapply validity_conv_left. apply peta_conv_sound. eassumption.
Qed.

Lemma peta_typing_r Γ l t u T :
  Γ ⊢< l > t ⇛η u : T →
  Γ ⊢< l > u : T.
Proof.
  intros h. eapply validity_conv_right. apply peta_conv_sound. eassumption.
Qed.

Lemma peta_ctx Γ l t u T :
  Γ ⊢< l > t ⇛η u : T →
  ⊢ Γ.
Proof.
  intros h. eapply validity_ty_ctx. eapply peta_typing_l. eassumption.
Qed.

Lemma meta_conv_peta Γ l t u A B :
  Γ ⊢< l > t ⇛η u : A →
  A = B →
  Γ ⊢< l > t ⇛η u : B.
Proof.
  intros ? ->. assumption.
Qed.

Lemma meta_rhs_peta Γ l t u u' A :
  Γ ⊢< l > t ⇛η u : A →
  u = u' →
  Γ ⊢< l > t ⇛η u' : A.
Proof.
  intros ? ->. assumption.
Qed.

Ltac peta_typing :=
  repeat match goal with
  | h : ?G ⊢< ?l > ?t ⇛η ?u : ?T |- _ =>
    lazymatch goal with
    | _ : G ⊢< l > t : T |- _ => fail
    | _ => pose proof (peta_typing_l _ _ _ _ _ h)
    end
  end.

(** ** Weakening and context conversion (Lemma 4.10(3)) *)

Lemma neg_ren Γ Δ ρ T h :
  neg Γ T h →
  ⊢ Δ →
  Δ ⊢r ρ : Γ →
  neg Δ (ρ ⋅ T) (ρ ⋅ h).
Proof.
  intros [hh hT] hΔ hρ. split.
  - destruct hh. all: constructor.
  - replace (nlvl (ρ ⋅ h)) with (nlvl h) by (destruct hh ; reflexivity).
    eapply conv_ren in hT. 2,3: eassumption. 2: reflexivity. exact hT.
Qed.

Lemma eta_exp_ren h t ρ :
  is_neg_canonical h →
  ρ ⋅ (eta_exp h t) = eta_exp (ρ ⋅ h) (ρ ⋅ t).
Proof.
  intros []. all: cbn. 3: reflexivity.
  - f_equal. f_equal. all: rasimpl. all: reflexivity.
  - reflexivity.
Qed.

Ltac peta_ren_side :=
  solve [ eauto using conv_ren, type_ren with sidecond
        | eapply meta_conv_peta ; [ eauto using conv_ren, type_ren with sidecond | eqtac ] ].

(** Lemma 4.10(3), weakening, as stability under well-typed renamings. *)
Lemma peta_ren Γ l t u T :
  Γ ⊢< l > t ⇛η u : T →
  ∀ Δ ρ,
    ⊢ Δ →
    Δ ⊢r ρ : Γ →
    Δ ⊢< l > ρ ⋅ t ⇛η ρ ⋅ u : ρ ⋅ T.
Proof.
  induction 1 ; intros Δ ρ hΔ hρ ; peta_typing ; cbn.
  all: try solve [ econstructor ; eauto using varty_ren ].
  all: try solve [ eapply meta_conv_peta ; [ econstructor ; peta_ren_side | eqtac ] ].
  - rec_ctx peta_ren_side.
    eapply meta_conv_peta. 1: econstructor. 5: eqtac.
    all: peta_ren_side.
  - rewrite eta_exp_ren. 2: apply H0.
    econstructor. 1: eauto.
    eapply neg_ren. all: eassumption.
Qed.

Lemma peta_weak Γ l t u T i A :
  Γ ⊢< l > t ⇛η u : T →
  Γ ⊢< lsucc i > A : Sort i →
  Γ ,, (i , A) ⊢< l > S ⋅ t ⇛η S ⋅ u : S ⋅ T.
Proof.
  intros h hA. eapply peta_ren. 1: eassumption.
  - econstructor. all: eauto using validity_ty_ctx.
  - apply WellRen_S.
Qed.


(** Lemma 4.10(3), context conversion. *)
Lemma peta_conv_ctx Γ Δ l t u T :
  ⊢ Γ ≡ Δ →
  Γ ⊢< l > t ⇛η u : T →
  Δ ⊢< l > t ⇛η u : T.
Proof.
  intros hc h. induction h in Δ, hc |- *.
  all: peta_typing.
  1:{ destruct (varty_conv_ctx _ _ _ _ _ hc (validity_ctx_conv_left _ _ hc) H0) as (A' & hx & hA').
    eapply peta_conv. 2: exact hA'.
    constructor. 2: exact hx. eapply validity_ctx_conv_right. eassumption. }
  all: econstructor.
  all: try (eapply validity_ctx_conv_right ; eassumption).
  all: try (eapply neg_conv_ctx ; eassumption).
  all: try (eapply conv_in_ctx_conv ; eassumption).
  all: match goal with
    | IH : ∀ Δ, _ → Δ ⊢< _ > ?t ⇛η ?u : _ |- _ ⊢< _ > ?t ⇛η ?u : _ => eapply IH
    end.
  all: repeat (apply ctx_conv_cons ; [ | first [ eassumption | constructor ; eauto using validity_ctx_conv_left ] ]).
  all: assumption.
Qed.

End Make.
