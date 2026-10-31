(** * Reduction (Section 4): β-reduction and the η-expansion relation *)

From Stdlib Require Import Utf8 List Arith Lia Relation_Definitions Relation_Operators.
From DTT Require Import core unscoped Util RAsimpl Levels.
From DTT Require SpineComparison.

Module Make (Import L : Levels).

Include SpineComparison.Make L.


Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

(** ** β-reduction (Definition 4.1)

  The compatible closure of the β-rules, on raw terms. The β-rules ignore the
  annotations of the introduction and of the elimination. *)

Reserved Notation "t →β u" (at level 70).

Inductive red_beta : term → term → Prop :=

| beta_app i j A B i' j' A' B' t u :
    app i j A B (lam i' j' A' B' t) u →β t <[ u .. ]
| beta_pi1 i j A B i' j' A' B' t1 t2 :
    pi1 i j A B (pair i' j' A' B' t1 t2) →β t1
| beta_pi2 i j A B i' j' A' B' t1 t2 :
    pi2 i j A B (pair i' j' A' B' t1 t2) →β t2
| beta_rec_zero l P a b :
    rec l P zero a b →β a
| beta_rec_succ l P t a b :
    rec l P (succ t) a b →β b <[ (rec l P t a b) .: t .. ]

| beta_Pi_1 i j A B A' : A →β A' → Pi i j A B →β Pi i j A' B
| beta_Pi_2 i j A B B' : B →β B' → Pi i j A B →β Pi i j A B'
| beta_lam_1 i j A B t A' : A →β A' → lam i j A B t →β lam i j A' B t
| beta_lam_2 i j A B t B' : B →β B' → lam i j A B t →β lam i j A B' t
| beta_lam_3 i j A B t t' : t →β t' → lam i j A B t →β lam i j A B t'
| beta_app_1 i j A B t u A' : A →β A' → app i j A B t u →β app i j A' B t u
| beta_app_2 i j A B t u B' : B →β B' → app i j A B t u →β app i j A B' t u
| beta_app_3 i j A B t u t' : t →β t' → app i j A B t u →β app i j A B t' u
| beta_app_4 i j A B t u u' : u →β u' → app i j A B t u →β app i j A B t u'
| beta_Sigma_1 i j A B A' : A →β A' → Sigma i j A B →β Sigma i j A' B
| beta_Sigma_2 i j A B B' : B →β B' → Sigma i j A B →β Sigma i j A B'
| beta_pair_1 i j A B a b A' : A →β A' → pair i j A B a b →β pair i j A' B a b
| beta_pair_2 i j A B a b B' : B →β B' → pair i j A B a b →β pair i j A B' a b
| beta_pair_3 i j A B a b a' : a →β a' → pair i j A B a b →β pair i j A B a' b
| beta_pair_4 i j A B a b b' : b →β b' → pair i j A B a b →β pair i j A B a b'
| beta_pi1_1 i j A B t A' : A →β A' → pi1 i j A B t →β pi1 i j A' B t
| beta_pi1_2 i j A B t B' : B →β B' → pi1 i j A B t →β pi1 i j A B' t
| beta_pi1_3 i j A B t t' : t →β t' → pi1 i j A B t →β pi1 i j A B t'
| beta_pi2_1 i j A B t A' : A →β A' → pi2 i j A B t →β pi2 i j A' B t
| beta_pi2_2 i j A B t B' : B →β B' → pi2 i j A B t →β pi2 i j A B' t
| beta_pi2_3 i j A B t t' : t →β t' → pi2 i j A B t →β pi2 i j A B t'
| beta_succ t t' : t →β t' → succ t →β succ t'
| beta_rec_1 l P t a b P' : P →β P' → rec l P t a b →β rec l P' t a b
| beta_rec_2 l P t a b t' : t →β t' → rec l P t a b →β rec l P t' a b
| beta_rec_3 l P t a b a' : a →β a' → rec l P t a b →β rec l P t a' b
| beta_rec_4 l P t a b b' : b →β b' → rec l P t a b →β rec l P t a b'

where "t →β u" := (red_beta t u).

Notation "t →β* u" := (clos_refl_trans term red_beta t u) (at level 70).

(** ** Eliminations of iterated expansions (Lemma 4.8(5))

  An application of an expansion along Π-types β-reduces to an application of the
  expanded term, with one contraction at the root for each element of the list, and
  similarly for projections and Σ-types. *)

Lemma beta_app' i j A B i' j' A' B' t u v :
  v = t <[ u .. ] →
  app i j A B (lam i' j' A' B' t) u →β v.
Proof.
  intros ->. constructor.
Qed.

Lemma app_etas H X i j A B a :
  Forall (λ h, ∃ i' j' A' B', h = Pi i' j' A' B') H →
  ∃ i' j' A' B', app i j A B (etas H X) a →β* app i' j' A' B' X a.
Proof.
  intros hH. induction hH as [| h H (i1 & j1 & A1 & B1 & ->) _ ih] in i, j, A, B |- *.
  - exists i, j, A, B. apply rt_refl.
  - destruct (ih i1 j1 A1 B1) as (i' & j' & A' & B' & h').
    exists i', j', A', B'. eapply rt_trans. 2: exact h'.
    apply rt_step. cbn. eapply beta_app'.
    rasimpl. rewrite subst_var0_shift. reflexivity.
Qed.

Lemma pi1_etas H X i j A B :
  Forall (λ h, ∃ i' j' A' B', h = Sigma i' j' A' B') H →
  ∃ i' j' A' B', pi1 i j A B (etas H X) →β* pi1 i' j' A' B' X.
Proof.
  intros hH. induction hH as [| h H (i1 & j1 & A1 & B1 & ->) _ ih] in i, j, A, B |- *.
  - exists i, j, A, B. apply rt_refl.
  - destruct (ih i1 j1 A1 B1) as (i' & j' & A' & B' & h').
    exists i', j', A', B'. eapply rt_trans. 2: exact h'.
    apply rt_step. cbn. constructor.
Qed.

Lemma pi2_etas H X i j A B :
  Forall (λ h, ∃ i' j' A' B', h = Sigma i' j' A' B') H →
  ∃ i' j' A' B', pi2 i j A B (etas H X) →β* pi2 i' j' A' B' X.
Proof.
  intros hH. induction hH as [| h H (i1 & j1 & A1 & B1 & ->) _ ih] in i, j, A, B |- *.
  - exists i, j, A, B. apply rt_refl.
  - destruct (ih i1 j1 A1 B1) as (i' & j' & A' & B' & h').
    exists i', j', A', B'. eapply rt_trans. 2: exact h'.
    apply rt_step. cbn. constructor.
Qed.

(** ** The η-expansion relation (Definition 4.9)

  The expansion rule, a conversion rule, and, for each typing rule and each premise
  about an immediate subterm, a congruence rule reducing this subterm, whose other
  premises are the typing premises of the source. *)

Reserved Notation "Γ ⊢< l > t →η u : T" (at level 50, l, t, u, T at next level).

Inductive red_eta : ctx → level → term → term → term → Prop :=

| eta_expand Γ l t T h :
    Γ ⊢< l > t : T →
    neg Γ T h →
    Γ ⊢< l > t →η eta_exp h t : T

| eta_Pi_1 Γ i j A B A' :
    Γ ⊢< lsucc i > A →η A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
    Γ ⊢< lsucc (lmax i j) > Pi i j A B →η Pi i j A' B : Sort (lmax i j)
| eta_Pi_2 Γ i j A B B' :
    Γ ⊢< lsucc i > A : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B →η B' : Sort j →
    Γ ⊢< lsucc (lmax i j) > Pi i j A B →η Pi i j A B' : Sort (lmax i j)

| eta_lam_1 Γ i j A B t A' :
    Γ ⊢< lsucc i > A →η A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
    Γ ,, (i , A) ⊢< j > t : B →
    Γ ⊢< lmax i j > lam i j A B t →η lam i j A' B t : Pi i j A B
| eta_lam_2 Γ i j A B t B' :
    Γ ⊢< lsucc i > A : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B →η B' : Sort j →
    Γ ,, (i , A) ⊢< j > t : B →
    Γ ⊢< lmax i j > lam i j A B t →η lam i j A B' t : Pi i j A B
| eta_lam_3 Γ i j A B t t' :
    Γ ⊢< lsucc i > A : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
    Γ ,, (i , A) ⊢< j > t →η t' : B →
    Γ ⊢< lmax i j > lam i j A B t →η lam i j A B t' : Pi i j A B

| eta_app_1 Γ i j A B t u A' :
    Γ ⊢< lsucc i > A →η A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
    Γ ⊢< lmax i j > t : Pi i j A B →
    Γ ⊢< i > u : A →
    Γ ⊢< j > app i j A B t u →η app i j A' B t u : B <[ u .. ]
| eta_app_2 Γ i j A B t u B' :
    Γ ⊢< lsucc i > A : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B →η B' : Sort j →
    Γ ⊢< lmax i j > t : Pi i j A B →
    Γ ⊢< i > u : A →
    Γ ⊢< j > app i j A B t u →η app i j A B' t u : B <[ u .. ]
| eta_app_3 Γ i j A B t u t' :
    Γ ⊢< lsucc i > A : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
    Γ ⊢< lmax i j > t →η t' : Pi i j A B →
    Γ ⊢< i > u : A →
    Γ ⊢< j > app i j A B t u →η app i j A B t' u : B <[ u .. ]
| eta_app_4 Γ i j A B t u u' :
    Γ ⊢< lsucc i > A : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
    Γ ⊢< lmax i j > t : Pi i j A B →
    Γ ⊢< i > u →η u' : A →
    Γ ⊢< j > app i j A B t u →η app i j A B t u' : B <[ u .. ]

| eta_Sigma_1 Γ i j A B A' :
    Γ ⊢< lsucc i > A →η A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
    Γ ⊢< lsucc (lmax i j) > Sigma i j A B →η Sigma i j A' B : Sort (lmax i j)
| eta_Sigma_2 Γ i j A B B' :
    Γ ⊢< lsucc i > A : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B →η B' : Sort j →
    Γ ⊢< lsucc (lmax i j) > Sigma i j A B →η Sigma i j A B' : Sort (lmax i j)

| eta_pair_1 Γ i j A B a b A' :
    Γ ⊢< lsucc i > A →η A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
    Γ ⊢< i > a : A →
    Γ ⊢< j > b : B <[ a .. ] →
    Γ ⊢< lmax i j > pair i j A B a b →η pair i j A' B a b : Sigma i j A B
| eta_pair_2 Γ i j A B a b B' :
    Γ ⊢< lsucc i > A : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B →η B' : Sort j →
    Γ ⊢< i > a : A →
    Γ ⊢< j > b : B <[ a .. ] →
    Γ ⊢< lmax i j > pair i j A B a b →η pair i j A B' a b : Sigma i j A B
| eta_pair_3 Γ i j A B a b a' :
    Γ ⊢< lsucc i > A : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
    Γ ⊢< i > a →η a' : A →
    Γ ⊢< j > b : B <[ a .. ] →
    Γ ⊢< lmax i j > pair i j A B a b →η pair i j A B a' b : Sigma i j A B
| eta_pair_4 Γ i j A B a b b' :
    Γ ⊢< lsucc i > A : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
    Γ ⊢< i > a : A →
    Γ ⊢< j > b →η b' : B <[ a .. ] →
    Γ ⊢< lmax i j > pair i j A B a b →η pair i j A B a b' : Sigma i j A B

| eta_pi1_1 Γ i j A B t A' :
    Γ ⊢< lsucc i > A →η A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
    Γ ⊢< lmax i j > t : Sigma i j A B →
    Γ ⊢< i > pi1 i j A B t →η pi1 i j A' B t : A
| eta_pi1_2 Γ i j A B t B' :
    Γ ⊢< lsucc i > A : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B →η B' : Sort j →
    Γ ⊢< lmax i j > t : Sigma i j A B →
    Γ ⊢< i > pi1 i j A B t →η pi1 i j A B' t : A
| eta_pi1_3 Γ i j A B t t' :
    Γ ⊢< lsucc i > A : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
    Γ ⊢< lmax i j > t →η t' : Sigma i j A B →
    Γ ⊢< i > pi1 i j A B t →η pi1 i j A B t' : A

| eta_pi2_1 Γ i j A B t A' :
    Γ ⊢< lsucc i > A →η A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
    Γ ⊢< lmax i j > t : Sigma i j A B →
    Γ ⊢< j > pi2 i j A B t →η pi2 i j A' B t : B <[ (pi1 i j A B t) .. ]
| eta_pi2_2 Γ i j A B t B' :
    Γ ⊢< lsucc i > A : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B →η B' : Sort j →
    Γ ⊢< lmax i j > t : Sigma i j A B →
    Γ ⊢< j > pi2 i j A B t →η pi2 i j A B' t : B <[ (pi1 i j A B t) .. ]
| eta_pi2_3 Γ i j A B t t' :
    Γ ⊢< lsucc i > A : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
    Γ ⊢< lmax i j > t →η t' : Sigma i j A B →
    Γ ⊢< j > pi2 i j A B t →η pi2 i j A B t' : B <[ (pi1 i j A B t) .. ]

| eta_succ Γ t t' :
    Γ ⊢< lzero > t →η t' : Nat →
    Γ ⊢< lzero > succ t →η succ t' : Nat

| eta_rec_1 Γ l P t a b P' :
    Γ ,, (lzero , Nat) ⊢< lsucc l > P →η P' : Sort l →
    Γ ⊢< lzero > t : Nat →
    Γ ⊢< l > a : P <[ zero .. ] →
    Γ ,, (lzero , Nat) ,, (l , P) ⊢< l > b : P <[ psucc ] →
    Γ ⊢< l > rec l P t a b →η rec l P' t a b : P <[ t .. ]
| eta_rec_2 Γ l P t a b t' :
    Γ ,, (lzero , Nat) ⊢< lsucc l > P : Sort l →
    Γ ⊢< lzero > t →η t' : Nat →
    Γ ⊢< l > a : P <[ zero .. ] →
    Γ ,, (lzero , Nat) ,, (l , P) ⊢< l > b : P <[ psucc ] →
    Γ ⊢< l > rec l P t a b →η rec l P t' a b : P <[ t .. ]
| eta_rec_3 Γ l P t a b a' :
    Γ ,, (lzero , Nat) ⊢< lsucc l > P : Sort l →
    Γ ⊢< lzero > t : Nat →
    Γ ⊢< l > a →η a' : P <[ zero .. ] →
    Γ ,, (lzero , Nat) ,, (l , P) ⊢< l > b : P <[ psucc ] →
    Γ ⊢< l > rec l P t a b →η rec l P t a' b : P <[ t .. ]
| eta_rec_4 Γ l P t a b b' :
    Γ ,, (lzero , Nat) ⊢< lsucc l > P : Sort l →
    Γ ⊢< lzero > t : Nat →
    Γ ⊢< l > a : P <[ zero .. ] →
    Γ ,, (lzero , Nat) ,, (l , P) ⊢< l > b →η b' : P <[ psucc ] →
    Γ ⊢< l > rec l P t a b →η rec l P t a b' : P <[ t .. ]

(** The conversion rule comes last, so that [econstructor] tries the other rules
  first. *)
| eta_conv Γ l t u A B :
    Γ ⊢< l > t →η u : A →
    Γ ⊢< lsucc l > A ≡ B : Sort l →
    Γ ⊢< l > t →η u : B

where "Γ ⊢< l > t →η u : T" := (red_eta Γ l t u T).

(** Lemma 4.10 *)
Lemma red_eta_conv Γ l t u T :
  Γ ⊢< l > t →η u : T →
  Γ ⊢< l > t ≡ u : T.
Proof.
  induction 1.
  1: eapply eta_typing ; eassumption.
  27: eapply conv_conv ; eassumption.
  all: econstructor.
  all: eauto using conv_refl, validity_conv_left.
Qed.

Lemma red_eta_typing_l Γ l t u T :
  Γ ⊢< l > t →η u : T →
  Γ ⊢< l > t : T.
Proof.
  intros h. eapply validity_conv_left. apply red_eta_conv. eassumption.
Qed.

Lemma red_eta_typing_r Γ l t u T :
  Γ ⊢< l > t →η u : T →
  Γ ⊢< l > u : T.
Proof.
  intros h. eapply validity_conv_right. apply red_eta_conv. eassumption.
Qed.

(** Stability of [→η] under context conversion. *)
Lemma red_eta_conv_ctx Γ Δ l t u T :
  Γ ⊢< l > t →η u : T →
  ⊢ Γ ≡ Δ →
  Δ ⊢< l > t →η u : T.
Proof.
  intros h. induction h in Δ |- * ; intros hc.
  1:{ constructor.
    + eapply conv_in_ctx_ty. all: eassumption.
    + eapply neg_conv_ctx. all: eassumption. }
  27:{ econstructor. 1: eauto. eapply conv_in_ctx_conv. all: eassumption. }
  all: econstructor.
  all: try solve [ eauto using conv_in_ctx_ty ].
  all: first [
      match goal with
      | IH : ∀ Δ, ⊢ ?G ≡ Δ → _ |- _ ⊢< ?l > ?t →η ?u : ?T => eapply IH
      end
    | eapply conv_in_ctx_ty ; [ | eassumption ] ].
  all: repeat (apply ctx_conv_cons ; [ | first [ eassumption | eapply red_eta_typing_l ; eassumption | constructor ; eauto using validity_ctx_conv_left ] ]).
  all: assumption.
Qed.

End Make.
