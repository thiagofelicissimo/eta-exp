(** * Injectivity and non-confusion of type formers, and negative types (Section 2.4)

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

(** ** Negative types (Definition 2.10)

  Canonical forms are negative canonical types ([is_neg_canonical]), so that
  substitution applies to them directly. *)

(** The level [l_ν] of a negative canonical type [h]. *)
Definition nlvl (h : term) : level :=
  match h with
  | Pi i j _ _ | Sigma i j _ _ => lmax i j
  | Unit l => l
  | _ => lzero
  end.

(** [T] is negative in [Γ], with canonical form [h]. *)
Definition neg Γ T h : Prop :=
  is_neg_canonical h ∧ Γ ⊢< lsucc (nlvl h) > T ≡ h : Sort (nlvl h).

Lemma neg_conv Γ T T' h l :
  neg Γ T h →
  Γ ⊢< lsucc l > T ≡ T' : Sort l →
  neg Γ T' h.
Proof.
  intros [hh hT] hTT'. split. 1: assumption.
  assert (l = nlvl h) as ->.
  { eapply validity_conv_left in hT, hTT'.
    eapply sort_unique in hT. 2: exact hTT'. lvl. }
  eauto using conv_trans, conv_sym.
Qed.

(** The components of a canonical form are well typed. *)
Lemma neg_inv Γ T h :
  neg Γ T h →
  match h with
  | Pi i j A B | Sigma i j A B =>
    Γ ⊢< lsucc i > A : Sort i ∧ Γ ,, (i , A) ⊢< lsucc j > B : Sort j
  | _ => True
  end.
Proof.
  intros [hh hT]. apply validity_conv_right in hT.
  destruct hh. 3: auto.
  all: apply type_inv in hT ; inversion hT ; auto.
Qed.

(** The level of a negative type is the level of its canonical forms (stated after
  Definition 2.10). *)
Lemma neg_lvl Γ l t T h :
  Γ ⊢< l > t : T →
  neg Γ T h →
  l = nlvl h.
Proof.
  intros ht [hh hT].
  apply validity_ty_ty in ht. eapply validity_conv_left in hT.
  eapply sort_unique in ht. 2: exact hT. lvl.
Qed.

(** Assuming Hypothesis 2.9, no type convertible to [Nat] or to a universe is negative
  (stated after Definition 2.10). *)

Section NonNegative.

Context `{Injectivity}.

Lemma neg_nat Γ T h :
  neg Γ T h →
  Γ ⊢< lsucc lzero > T ≡ Nat : Sort lzero →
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

Lemma nonneg_sort Γ k :
  ⊢ Γ →
  ∀ h, ¬ neg Γ (Sort k) h.
Proof.
  intros hΓ h hh. eapply neg_sort. 1: exact hh. apply conv_refl. constructor. assumption.
Qed.

End NonNegative.

End Make.
