(** * Confluence of βη-reduction

  Not used by the main development. *)

From Stdlib Require Import Utf8 List Arith Lia Relation_Definitions Relation_Operators
  Operators_Properties.
From DTT Require Import core unscoped Util RAsimpl Levels UnitTypes.
From DTT.Extra Require Import AbstractRewriting.
From DTT.Extra Require Commutation.

Module Make (Import L : Levels) (Import U : UnitTypes).

Module Export CommutationL := Commutation.Make L U.


Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

(** ** Sequences of βη-steps

  The reflexive-transitive closures of the typed reductions, at fixed context, level and
  type, which the main development does not use. *)

Definition rtc (R : trel) Γ l T : relation term :=
  clos_refl_trans term (λ t u, R Γ l t u T).

Notation "Γ ⊢< l > t ⇛βη* u : T" := (rtc pred_be Γ l T t u)
  (at level 50, l, t, u, T at next level).

Notation "Γ ⊢< l > t ⇛β* u : T" := (rtc tpbeta Γ l T t u)
  (at level 50, l, t, u, T at next level).

Section Confluence.

Context `{HI : Injectivity}.

(** ** Confluence *)

Theorem confluence Γ l T t t1 t2 :
  Γ ⊢< l > t ⇛βη* t1 : T →
  Γ ⊢< l > t ⇛βη* t2 : T →
  ∃ t3, Γ ⊢< l > t1 ⇛βη* t3 : T ∧ Γ ⊢< l > t2 ⇛βη* t3 : T.
Proof.
  set (R := λ t u, Γ ⊢< l > t ⇛β u : T).
  set (S := λ t u, Γ ⊢< l > t ⇛η u : T).
  assert (hc : confluent (union R S)).
  { apply hindley_rosen.
    - intros a b c [hab hb] [hac hc].
      destruct (pred_beta_diamond _ _ _ hb hc) as (d & hbd & hcd).
      exists d. split. all: split. 2,4: assumption.
      all: eapply pred_beta_conv. 2,4: eassumption.
      all: eapply validity_conv_right. all: eassumption.
    - intros a b c hb hc. eapply peta_diamond. all: eassumption.
    - intros a b c [hab hb] hc.
      destruct (commutation _ _ _ _ _ _ hb hc) as (d & hbd & hcd).
      exists d. split. 1: assumption.
      split. 2: assumption. eapply pred_beta_conv. 2: eassumption.
      eapply peta_typing_r. eassumption. }
  assert (e : ∀ a b, clos_refl_trans term (union R S) a b ↔ Γ ⊢< l > a ⇛βη* b : T).
  { intros a b. split.
    - intros h. induction h as [a b h | | ].
      + apply rt_step. exact h.
      + apply rt_refl.
      + eapply rt_trans. all: eassumption.
    - intros h. induction h as [a b h | | ].
      + apply rt_step. exact h.
      + apply rt_refl.
      + eapply rt_trans. all: eassumption. }
  intros h1 h2. apply e in h1, h2.
  destruct (hc _ _ _ h1 h2) as (t3 & h13 & h23).
  exists t3. split. all: apply e. all: assumption.
Qed.

(** ** Church–Rosser

  Convertible terms are βη-equal, and confluence turns such a sequence of
  steps into a common reduct. *)

Corollary church_rosser Γ l t u T :
  Γ ⊢< l > t ≡ u : T →
  ∃ w, Γ ⊢< l > t ⇛βη* w : T ∧ Γ ⊢< l > u ⇛βη* w : T.
Proof.
  intros h. apply conv_convr, stc_rt1n in h.
  induction h as [t | t v u [h1 | h1] h (w & hvw & huw)].
  - exists t. split. all: apply rt_refl.
  - exists w. split. 2: assumption.
    eapply rt_trans. 2: exact hvw. apply rt_step. assumption.
  - destruct (confluence _ _ _ _ _ _ (rt_step _ (λ t u, Γ ⊢< l > t ⇛βη u : T) _ _ h1) hvw) as (w' & htw' & hww').
    exists w'. split. 1: assumption.
    eapply rt_trans. 1: exact huw. assumption.
Qed.

End Confluence.

End Make.
