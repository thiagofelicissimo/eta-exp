(** * Injectivity and non-confusion of type formers (Section 2.4, Definition 2.8 and Hypothesis 2.9)

  The hypothesis is stated as a class, so that the results that rely on it take an
  instance as argument, in the same way as the paper starts them with
  "Assume Hypothesis 2.9". *)

From Stdlib Require Import Utf8 List Arith Lia.
From DTT Require Import core unscoped Util RAsimpl Levels.
From DTT Require BasicMetaTheory.

Module Make (Import L : Levels).

Module Export BasicMetaTheoryL := BasicMetaTheory.Make L.


Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

(** Canonical types: the terms built with a type former. *)
Inductive canonical : term → Prop :=
| canonical_sort l : canonical (Sort l)
| canonical_pi i j A B : canonical (Pi i j A B)
| canonical_sigma i j A B : canonical (Sigma i j A B)
| canonical_unit l : canonical (Unit l)
| canonical_nat : canonical Nat.

#[export] Hint Constructors canonical : core.

(** Negative canonical types: the canonical types built with a negative type former. *)
Inductive is_neg_canonical : term → Prop :=
| negc_pi i j A B : is_neg_canonical (Pi i j A B)
| negc_sigma i j A B : is_neg_canonical (Sigma i j A B)
| negc_unit l : is_neg_canonical (Unit l).

#[export] Hint Constructors is_neg_canonical : core.

(** Componentwise conversion of canonical types (Definition 2.8). *)
Inductive canonical_conv (Γ : ctx) : term → term → Prop :=
| cc_pi i j A B A' B' :
    Γ ⊢< lsucc i > A ≡ A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
    canonical_conv Γ (Pi i j A B) (Pi i j A' B')
| cc_sigma i j A B A' B' :
    Γ ⊢< lsucc i > A ≡ A' : Sort i →
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
    canonical_conv Γ (Sigma i j A B) (Sigma i j A' B')
| cc_sort k : canonical_conv Γ (Sort k) (Sort k)
| cc_unit k : canonical_conv Γ (Unit k) (Unit k)
| cc_nat : canonical_conv Γ Nat Nat.

(** Hypothesis 2.9 *)
Class Injectivity : Prop :=
  injectivity :
    ∀ Γ l C C',
      canonical C →
      canonical C' →
      Γ ⊢< lsucc l > C ≡ C' : Sort l →
      canonical_conv Γ C C'.

(** Applies Hypothesis 2.9 to a conversion between canonical types in the hypothesis
  [h], and inverts the result: contradictory cases are discharged, and the levels are
  identified. *)
Ltac inj h :=
  let h' := fresh "hinj" in
  pose proof h as h' ;
  eapply injectivity in h' ; [ | solve [ constructor ] | solve [ constructor ] ] ;
  inversion h' ; subst ; clear h'.

Section Injectivity.

Context `{Injectivity}.

Lemma pi_inj Γ l i j A B i' j' A' B' :
  Γ ⊢< lsucc l > Pi i j A B ≡ Pi i' j' A' B' : Sort l →
  i = i' ∧ j = j' ∧
  Γ ⊢< lsucc i > A ≡ A' : Sort i ∧
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j.
Proof.
  intros h. inj h. auto.
Qed.

Lemma sigma_inj Γ l i j A B i' j' A' B' :
  Γ ⊢< lsucc l > Sigma i j A B ≡ Sigma i' j' A' B' : Sort l →
  i = i' ∧ j = j' ∧
  Γ ⊢< lsucc i > A ≡ A' : Sort i ∧
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j.
Proof.
  intros h. inj h. auto.
Qed.

End Injectivity.

End Make.
