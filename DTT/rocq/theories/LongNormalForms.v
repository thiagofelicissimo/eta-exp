(** * η-long β-normal forms (Section 3.1, Definition 3.1) *)

From Stdlib Require Import Utf8 List Arith Lia.
From DTT Require Import core unscoped Util RAsimpl Levels.
From DTT Require Injectivity.

Module Make (Import L : Levels).

Include Injectivity.Make L.


Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

(** The side condition of the rule from neutral to long normal forms: [T] is not
  convertible to a Π-type, a Σ-type or a unit type, at the universe of level [l]. *)
Definition no_neg Γ l T : Prop :=
  (∀ i j A B, ¬ Γ ⊢< lsucc l > T ≡ Pi i j A B : Sort l) ∧
  (∀ i j A B, ¬ Γ ⊢< lsucc l > T ≡ Sigma i j A B : Sort l) ∧
  (∀ k, ¬ Γ ⊢< lsucc l > T ≡ Unit k : Sort l).

Reserved Notation "Γ ⊢nf< l > v : T" (at level 50, l, v, T at next level).
Reserved Notation "Γ ⊢ne< l > n : T" (at level 50, l, n, T at next level).

Inductive nf : ctx → level → term → term → Prop :=

| nf_sort Γ l :
    ⊢ Γ →
    Γ ⊢nf< lsucc (lsucc l) > Sort l : Sort (lsucc l)

| nf_pi Γ i j A B :
    Γ ⊢nf< lsucc i > A : Sort i →
    Γ ,, (i , A) ⊢nf< lsucc j > B : Sort j →
    Γ ⊢nf< lsucc (lmax i j) > Pi i j A B : Sort (lmax i j)

| nf_sigma Γ i j A B :
    Γ ⊢nf< lsucc i > A : Sort i →
    Γ ,, (i , A) ⊢nf< lsucc j > B : Sort j →
    Γ ⊢nf< lsucc (lmax i j) > Sigma i j A B : Sort (lmax i j)

| nf_unit Γ l :
    ⊢ Γ →
    Γ ⊢nf< lsucc l > Unit l : Sort l

| nf_nat Γ :
    ⊢ Γ →
    Γ ⊢nf< lsucc lzero > Nat : Sort lzero

| nf_star Γ l :
    ⊢ Γ →
    Γ ⊢nf< l > star l : Unit l

| nf_zero Γ :
    ⊢ Γ →
    Γ ⊢nf< lzero > zero : Nat

| nf_succ Γ v :
    Γ ⊢nf< lzero > v : Nat →
    Γ ⊢nf< lzero > succ v : Nat

| nf_lam Γ i j A B v :
    Γ ⊢< lsucc i > A : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
    Γ ,, (i , A) ⊢nf< j > v : B →
    Γ ⊢nf< lmax i j > lam i j A B v : Pi i j A B

| nf_pair Γ i j A B v1 v2 :
    Γ ⊢< lsucc i > A : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
    Γ ⊢nf< i > v1 : A →
    Γ ⊢nf< j > v2 : B <[ v1 .. ] →
    Γ ⊢nf< lmax i j > pair i j A B v1 v2 : Sigma i j A B

| nf_ne Γ l n T V :
    Γ ⊢ne< l > n : T →
    Γ ⊢nf< lsucc l > V : Sort l →
    Γ ⊢< lsucc l > T ≡ V : Sort l →
    no_neg Γ l T →
    Γ ⊢nf< l > n : T

| nf_conv Γ l v T T' :
    Γ ⊢nf< l > v : T →
    Γ ⊢< lsucc l > T ≡ T' : Sort l →
    Γ ⊢nf< l > v : T'

with ne : ctx → level → term → term → Prop :=

| ne_var Γ x l A :
    ⊢ Γ →
    Γ ∋< l > x : A →
    Γ ⊢ne< l > var x : A

| ne_app Γ i j A B n v :
    Γ ⊢< lsucc i > A : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
    Γ ⊢ne< lmax i j > n : Pi i j A B →
    Γ ⊢nf< i > v : A →
    Γ ⊢ne< j > app i j A B n v : B <[ v .. ]

| ne_pi1 Γ i j A B n :
    Γ ⊢< lsucc i > A : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
    Γ ⊢ne< lmax i j > n : Sigma i j A B →
    Γ ⊢ne< i > pi1 i j A B n : A

| ne_pi2 Γ i j A B n :
    Γ ⊢< lsucc i > A : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
    Γ ⊢ne< lmax i j > n : Sigma i j A B →
    Γ ⊢ne< j > pi2 i j A B n : B <[ (pi1 i j A B n) .. ]

| ne_rec Γ l P n v1 v2 :
    Γ ,, (lzero , Nat) ⊢nf< lsucc l > P : Sort l →
    Γ ⊢ne< lzero > n : Nat →
    Γ ⊢nf< l > v1 : P <[ zero .. ] →
    Γ ,, (lzero , Nat) ,, (l , P) ⊢nf< l > v2 : P <[ psucc ] →
    Γ ⊢ne< l > rec l P n v1 v2 : P <[ n .. ]

| ne_conv Γ l n T T' :
    Γ ⊢ne< l > n : T →
    Γ ⊢< lsucc l > T ≡ T' : Sort l →
    Γ ⊢ne< l > n : T'

where "Γ ⊢nf< l > v : T" := (nf Γ l v T)
and "Γ ⊢ne< l > n : T" := (ne Γ l n T).

Scheme nf_mut := Induction for nf Sort Prop
with ne_mut := Induction for ne Sort Prop.
Combined Scheme nf_mutind from nf_mut, ne_mut.

(** Long normal forms and neutral forms are well typed. *)
Lemma nf_ne_typing :
  (∀ Γ l v T, Γ ⊢nf< l > v : T → Γ ⊢< l > v : T) ∧
  (∀ Γ l n T, Γ ⊢ne< l > n : T → Γ ⊢< l > n : T).
Proof.
  apply nf_mutind.
  all: intros ; eauto using typing, nf, ne.
Qed.

Lemma nf_typing Γ l v T :
  Γ ⊢nf< l > v : T →
  Γ ⊢< l > v : T.
Proof.
  apply nf_ne_typing.
Qed.

Lemma ne_typing Γ l n T :
  Γ ⊢ne< l > n : T →
  Γ ⊢< l > n : T.
Proof.
  apply nf_ne_typing.
Qed.

(** ** Stability under context conversion *)

Lemma varty_conv_ctx Γ Δ l x A :
  ⊢ Γ ≡ Δ →
  ⊢ Γ →
  Γ ∋< l > x : A →
  ∃ A', Δ ∋< l > x : A' ∧ Δ ⊢< lsucc l > A' ≡ A : Sort l.
Proof.
  intros hc hΓ hx.
  assert (h : Δ ⊢< l > var x : A).
  { eapply conv_in_ctx_ty. 1: eassumption. constructor. all: assumption. }
  eapply type_inv in h. inversion h. subst.
  eexists. split. 1: eassumption.
  apply conv_sym. assumption.
Qed.

Lemma no_neg_conv_ctx Γ Δ l T :
  ⊢ Γ ≡ Δ →
  no_neg Γ l T →
  no_neg Δ l T.
Proof.
  intros hc (h1 & h2 & h3).
  apply ctx_conv_sym in hc.
  split. 2: split.
  - intros i j A B h. eapply h1. eapply conv_in_ctx_conv. all: eassumption.
  - intros i j A B h. eapply h2. eapply conv_in_ctx_conv. all: eassumption.
  - intros k h. eapply h3. eapply conv_in_ctx_conv. all: eassumption.
Qed.

Lemma no_neg_conv Γ l T T' :
  Γ ⊢< lsucc l > T ≡ T' : Sort l →
  no_neg Γ l T →
  no_neg Γ l T'.
Proof.
  intros hT (h1 & h2 & h3).
  split. 2: split.
  - intros i j A B h. eapply h1. eapply conv_trans. all: eassumption.
  - intros i j A B h. eapply h2. eapply conv_trans. all: eassumption.
  - intros k h. eapply h3. eapply conv_trans. all: eassumption.
Qed.

Lemma nf_ne_conv_ctx :
  (∀ Γ l v T, Γ ⊢nf< l > v : T → ∀ Δ, ⊢ Γ ≡ Δ → Δ ⊢nf< l > v : T) ∧
  (∀ Γ l n T, Γ ⊢ne< l > n : T → ∀ Δ, ⊢ Γ ≡ Δ → Δ ⊢ne< l > n : T).
Proof.
  apply nf_mutind.
  all: intros.
  all: try solve [ econstructor ; eauto using validity_ctx_conv_right, conv_in_ctx_ty, conv_in_ctx_conv ].
  all: try match goal with
    | hc : ⊢ ?G ≡ ?D |- context [ var ?x ] =>
      match goal with
      | hΓ : ⊢ G, hx : G ∋< _ > x : _ |- _ =>
        destruct (varty_conv_ctx _ _ _ _ _ hc hΓ hx) as (? & ? & ?) ;
        econstructor ; [ econstructor ; [ eapply validity_ctx_conv_right ; eassumption | eassumption ] | eassumption ]
      end
    end.
  all: econstructor.
  all: try solve [ eauto using conv_in_ctx_ty, conv_in_ctx_conv, no_neg_conv_ctx ].
  all: first [
      match goal with
      | IH : ∀ Δ, ⊢ ?G ≡ Δ → _ ⊢nf< ?l > ?v : ?T |- _ ⊢nf< ?l > ?v : ?T => eapply IH
      end
    | eapply conv_in_ctx_ty ; [ | eassumption ] ].
  all: repeat (apply ctx_conv_cons ; [ | first [ eapply nf_typing ; eassumption | eassumption | constructor ; eauto using validity_ctx_conv_left ] ]).
  all: assumption.
Qed.

Lemma nf_conv_ctx Γ Δ l v T :
  Γ ⊢nf< l > v : T →
  ⊢ Γ ≡ Δ →
  Δ ⊢nf< l > v : T.
Proof.
  intros. eapply nf_ne_conv_ctx. all: eassumption.
Qed.

Lemma ne_conv_ctx Γ Δ l n T :
  Γ ⊢ne< l > n : T →
  ⊢ Γ ≡ Δ →
  Δ ⊢ne< l > n : T.
Proof.
  intros. eapply nf_ne_conv_ctx. all: eassumption.
Qed.

(** Spines: variables and eliminations whose principal argument is a spine. *)
Inductive spine : term → Prop :=
| spine_var x : spine (var x)
| spine_app i j A B t u : spine t → spine (app i j A B t u)
| spine_pi1 i j A B t : spine t → spine (pi1 i j A B t)
| spine_pi2 i j A B t : spine t → spine (pi2 i j A B t)
| spine_rec l P t a b : spine t → spine (rec l P t a b).

Lemma ne_spine Γ l n T :
  Γ ⊢ne< l > n : T →
  spine n.
Proof.
  induction 1. all: first [ assumption | constructor ; assumption ].
Qed.

(** ** Inversion

  A derivation of a long normal form ends with the rule of its constructor, or with
  the rule from neutral to long normal forms, followed by conversion rules, and
  similarly for neutral forms. *)

Inductive nf_inv_data (Γ : ctx) (l : level) : term → term → Prop :=
| nfi_sort k T :
    ⊢ Γ →
    l = lsucc (lsucc k) →
    Γ ⊢< lsucc (lsucc (lsucc k)) > T ≡ Sort (lsucc k) : Sort (lsucc (lsucc k)) →
    nf_inv_data Γ l (Sort k) T
| nfi_pi i j A B T :
    Γ ⊢nf< lsucc i > A : Sort i →
    Γ ,, (i , A) ⊢nf< lsucc j > B : Sort j →
    l = lsucc (lmax i j) →
    Γ ⊢< lsucc (lsucc (lmax i j)) > T ≡ Sort (lmax i j) : Sort (lsucc (lmax i j)) →
    nf_inv_data Γ l (Pi i j A B) T
| nfi_sigma i j A B T :
    Γ ⊢nf< lsucc i > A : Sort i →
    Γ ,, (i , A) ⊢nf< lsucc j > B : Sort j →
    l = lsucc (lmax i j) →
    Γ ⊢< lsucc (lsucc (lmax i j)) > T ≡ Sort (lmax i j) : Sort (lsucc (lmax i j)) →
    nf_inv_data Γ l (Sigma i j A B) T
| nfi_unit k T :
    ⊢ Γ →
    l = lsucc k →
    Γ ⊢< lsucc (lsucc k) > T ≡ Sort k : Sort (lsucc k) →
    nf_inv_data Γ l (Unit k) T
| nfi_nat T :
    ⊢ Γ →
    l = lsucc lzero →
    Γ ⊢< lsucc (lsucc lzero) > T ≡ Sort lzero : Sort (lsucc lzero) →
    nf_inv_data Γ l Nat T
| nfi_star k T :
    ⊢ Γ →
    l = k →
    Γ ⊢< lsucc k > T ≡ Unit k : Sort k →
    nf_inv_data Γ l (star k) T
| nfi_zero T :
    ⊢ Γ →
    l = lzero →
    Γ ⊢< lsucc lzero > T ≡ Nat : Sort lzero →
    nf_inv_data Γ l zero T
| nfi_succ v T :
    Γ ⊢nf< lzero > v : Nat →
    l = lzero →
    Γ ⊢< lsucc lzero > T ≡ Nat : Sort lzero →
    nf_inv_data Γ l (succ v) T
| nfi_lam i j A B v T :
    Γ ⊢< lsucc i > A : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
    Γ ,, (i , A) ⊢nf< j > v : B →
    l = lmax i j →
    Γ ⊢< lsucc (lmax i j) > T ≡ Pi i j A B : Sort (lmax i j) →
    nf_inv_data Γ l (lam i j A B v) T
| nfi_pair i j A B v1 v2 T :
    Γ ⊢< lsucc i > A : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
    Γ ⊢nf< i > v1 : A →
    Γ ⊢nf< j > v2 : B <[ v1 .. ] →
    l = lmax i j →
    Γ ⊢< lsucc (lmax i j) > T ≡ Sigma i j A B : Sort (lmax i j) →
    nf_inv_data Γ l (pair i j A B v1 v2) T
| nfi_ne n T0 V T :
    Γ ⊢ne< l > n : T0 →
    Γ ⊢nf< lsucc l > V : Sort l →
    Γ ⊢< lsucc l > T0 ≡ V : Sort l →
    no_neg Γ l T0 →
    Γ ⊢< lsucc l > T ≡ T0 : Sort l →
    nf_inv_data Γ l n T.

Lemma nf_inv Γ l v T :
  Γ ⊢nf< l > v : T →
  nf_inv_data Γ l v T.
Proof.
  intros h.
  assert (hT : Γ ⊢< lsucc l > T : Sort l).
  { eapply validity_ty_ty. eapply nf_typing. eassumption. }
  induction h.
  all: try solve [ econstructor ; eauto using conv_refl ].
  assert (hA : Γ ⊢< lsucc l > T : Sort l) by eauto using validity_conv_left.
  specialize (IHh hA).
  inversion IHh ; subst ; econstructor ; eauto using conv_sym, conv_trans.
Qed.

Inductive ne_inv_data (Γ : ctx) (l : level) : term → term → Prop :=
| nei_var x A T :
    ⊢ Γ →
    Γ ∋< l > x : A →
    Γ ⊢< lsucc l > T ≡ A : Sort l →
    ne_inv_data Γ l (var x) T
| nei_app i j A B n v T :
    Γ ⊢< lsucc i > A : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
    Γ ⊢ne< lmax i j > n : Pi i j A B →
    Γ ⊢nf< i > v : A →
    l = j →
    Γ ⊢< lsucc j > T ≡ B <[ v .. ] : Sort j →
    ne_inv_data Γ l (app i j A B n v) T
| nei_pi1 i j A B n T :
    Γ ⊢< lsucc i > A : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
    Γ ⊢ne< lmax i j > n : Sigma i j A B →
    l = i →
    Γ ⊢< lsucc i > T ≡ A : Sort i →
    ne_inv_data Γ l (pi1 i j A B n) T
| nei_pi2 i j A B n T :
    Γ ⊢< lsucc i > A : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B : Sort j →
    Γ ⊢ne< lmax i j > n : Sigma i j A B →
    l = j →
    Γ ⊢< lsucc j > T ≡ B <[ (pi1 i j A B n) .. ] : Sort j →
    ne_inv_data Γ l (pi2 i j A B n) T
| nei_rec k P n v1 v2 T :
    Γ ,, (lzero , Nat) ⊢nf< lsucc k > P : Sort k →
    Γ ⊢ne< lzero > n : Nat →
    Γ ⊢nf< k > v1 : P <[ zero .. ] →
    Γ ,, (lzero , Nat) ,, (k , P) ⊢nf< k > v2 : P <[ psucc ] →
    l = k →
    Γ ⊢< lsucc k > T ≡ P <[ n .. ] : Sort k →
    ne_inv_data Γ l (rec k P n v1 v2) T.

Lemma ne_inv Γ l n T :
  Γ ⊢ne< l > n : T →
  ne_inv_data Γ l n T.
Proof.
  intros h.
  assert (hT : Γ ⊢< lsucc l > T : Sort l).
  { eapply validity_ty_ty. eapply ne_typing. eassumption. }
  induction h.
  all: try solve [ econstructor ; eauto using conv_refl ].
  assert (hA : Γ ⊢< lsucc l > T : Sort l) by eauto using validity_conv_left.
  specialize (IHh hA).
  inversion IHh ; subst ; econstructor ; eauto using conv_sym, conv_trans.
Qed.

(** Neutral forms are spines, and thus not introductions nor type formers. *)
Lemma nf_inv_spine Γ l n T :
  Γ ⊢nf< l > n : T →
  spine n →
  ∃ T0, Γ ⊢ne< l > n : T0 ∧ Γ ⊢< lsucc l > T ≡ T0 : Sort l ∧ no_neg Γ l T0 ∧
    ∃ V, Γ ⊢nf< lsucc l > V : Sort l ∧ Γ ⊢< lsucc l > T0 ≡ V : Sort l.
Proof.
  intros h hs. apply nf_inv in h. inversion h. all: subst. all: try solve [ inversion hs ].
  eauto 10.
Qed.

(** Inverts a long normal form, discarding the neutral case when the term is not a
  spine. *)
Ltac nf_invert h :=
  apply nf_inv in h ; inversion h ; subst ;
  try solve [
    match goal with
    | hn : _ ⊢ne< _ > _ : _ |- _ => apply ne_spine in hn ; inversion hn
    end ].

End Make.
