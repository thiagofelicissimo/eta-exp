(** * η-expansion along negative canonical types (Section 5.2) *)

From Stdlib Require Import Utf8 List Arith Lia.
From DTT Require Import core unscoped Util RAsimpl Levels UnitTypes.
From DTT Require HeadComparison.

Module Make (Import L : Levels) (Import U : UnitTypes).

Module Export HeadComparisonL := HeadComparison.Make L U.

Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

(** ** η-expansion along a negative canonical type (Definition 5.7) *)

Definition eta_exp (h t : term) : term :=
  match h with
  | Pi i j A B => lam i j A B (app i j (S ⋅ A) (up_ren S ⋅ B) (S ⋅ t) (var 0))
  | Sigma i j A B => pair i j A B (pi1 i j A B t) (pi2 i j A B t)
  | Unit l => star l
  | _ => t
  end.

(** Lemma 5.6 *)
Lemma eta_typing Γ l t T h :
  Γ ⊢< l > t : T →
  neg Γ T h →
  Γ ⊢< l > t ≡ eta_exp h t : T.
Proof.
  intros ht hh.
  pose proof (neg_lvl _ _ _ _ _ ht hh) as ->.
  pose proof (neg_inv _ _ _ hh) as hc.
  destruct hh as [hh hT].
  assert (ht' : Γ ⊢< nlvl h > t : h) by eauto using type_conv.
  assert (h1 : Γ ⊢< nlvl h > t ≡ eta_exp h t : h).
  { destruct hh as [i j A B | i j A B | k]. all: cbn in *.
    - destruct hc. eapply conv_eta_pi. all: assumption.
    - destruct hc. eapply conv_eta_sigma. all: assumption.
    - eapply conv_eta_unit. 2: assumption. eapply unit_on_unit_type. eassumption. }
  eauto using conv_conv, conv_sym.
Qed.

(** ** Substitution and iterated expansions (Section 5.2) *)

Lemma is_neg_canonical_subst h σ :
  is_neg_canonical h →
  is_neg_canonical (h <[ σ ]).
Proof.
  intros []. all: cbn. all: constructor.
Qed.

Lemma nlvl_subst h σ :
  is_neg_canonical h →
  nlvl (h <[ σ ]) = nlvl h.
Proof.
  intros []. all: reflexivity.
Qed.

Lemma eta_exp_subst h t σ :
  is_neg_canonical h →
  (eta_exp h t) <[ σ ] = eta_exp (h <[ σ ]) (t <[ σ ]).
Proof.
  intros []. all: cbn. 3: reflexivity.
  - f_equal. f_equal. all: rasimpl. all: reflexivity.
  - reflexivity.
Qed.

(** Iterated expansions (Definition 5.7): [etas [h1 ; … ; hn] t] is
  [η_{h1}(… η_{hn}(t) …)]. *)
Fixpoint etas (H : list term) (t : term) : term :=
  match H with
  | [] => t
  | h :: H => eta_exp h (etas H t)
  end.

Definition neg_forms Γ T (H : list term) : Prop :=
  Forall (neg Γ T) H.

Lemma neg_subst Γ Δ σ T h :
  neg Γ T h →
  ⊢ Δ →
  Δ ⊢s σ : Γ →
  neg Δ (T <[ σ ]) (h <[ σ ]).
Proof.
  intros [hh hT] hΔ hσ. split.
  - apply is_neg_canonical_subst. assumption.
  - rewrite nlvl_subst. 2: assumption.
    eapply typing_conversion_subst in hT. 2,3: eassumption.
    exact hT.
Qed.

Lemma neg_forms_conv Γ T T' H l :
  neg_forms Γ T H →
  Γ ⊢< lsucc l > T ≡ T' : Sort l →
  neg_forms Γ T' H.
Proof.
  intros hH hT. induction hH. all: constructor. 2: assumption.
  eapply neg_conv. all: eassumption.
Qed.

End Make.
