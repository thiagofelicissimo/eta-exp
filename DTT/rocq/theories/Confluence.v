(** * Confluence (Section 8) *)

From Stdlib Require Import Utf8 List Arith Lia Relation_Definitions Relation_Operators
  Operators_Properties.
From DTT Require Import core unscoped Util RAsimpl AbstractRewriting Levels.
From DTT Require Commutation.

Module Make (Import L : Levels).

Include Commutation.Make L.


Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

(** Typed parallel β-reduction (Definition 8.4): [t ⇛β u] between convertible terms of type
  [T]. *)
Definition tpbeta Γ l t u T : Prop :=
  Γ ⊢< l > t ≡ u : T ∧ t ⇛β u.

Notation "Γ ⊢< l > t ⇛β u : T" := (tpbeta Γ l t u T)
  (at level 50, l, t, u, T at next level).

(** The union of the two parallel reductions (Definition 8.4). *)
Definition pred_be : trel :=
  λ Γ l t u T, Γ ⊢< l > t ⇛β u : T ∨ Γ ⊢< l > t ⇛η u : T.

Section Confluence.

Context `{HI : Injectivity}.

Lemma red_beta_red_be Γ l t u T :
  Γ ⊢< l > t : T →
  t →β* u →
  Γ ⊢< l > t →βη* u : T.
Proof.
  intros ht h. apply clos_rt_rt1n_iff in h.
  induction h as [| x y z hxy h ih].
  - apply rt_refl.
  - eapply rt_trans.
    + apply rt_step. left. split. 1: exact hxy.
      eapply red_beta_star_conv. 1: exact ht. apply rt_step. assumption.
    + apply ih. eapply pred_beta_typing. 1: exact ht.
      apply red_beta_pred_beta. assumption.
Qed.

Lemma red_eta_red_be Γ l t u T :
  rtc red_eta Γ l T t u →
  Γ ⊢< l > t →βη* u : T.
Proof.
  intros h. induction h.
  - apply rt_step. right. assumption.
  - apply rt_refl.
  - eapply rt_trans. all: eassumption.
Qed.

(** ** Confluence (Theorem 8.5) *)

Lemma pred_be_red_be Γ l t u T :
  pred_be Γ l t u T →
  Γ ⊢< l > t →βη* u : T.
Proof.
  intros [[ht h] | h].
  - apply red_beta_red_be. 1: (eapply validity_conv_left ; eassumption).
    apply pred_beta_red_beta_star. assumption.
  - apply red_eta_red_be. apply peta_red_eta. assumption.
Qed.

Lemma red_be_pred_be Γ l t u T :
  Γ ⊢< l > t →βη u : T →
  pred_be Γ l t u T.
Proof.
  intros [[h ht] | h].
  - apply red_beta_pred_beta in h. left. split. all: assumption.
  - right. apply red_eta_peta. assumption.
Qed.

(** Theorem 8.5 *)
Theorem confluence Γ l T t t1 t2 :
  Γ ⊢< l > t →βη* t1 : T →
  Γ ⊢< l > t →βη* t2 : T →
  ∃ t3, Γ ⊢< l > t1 →βη* t3 : T ∧ Γ ⊢< l > t2 →βη* t3 : T.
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
  assert (e : ∀ a b, clos_refl_trans term (union R S) a b ↔ Γ ⊢< l > a →βη* b : T).
  { intros a b. split.
    - intros h. induction h as [a b [h | h] | | ].
      + apply pred_be_red_be. left. assumption.
      + apply pred_be_red_be. right. assumption.
      + apply rt_refl.
      + eapply rt_trans. all: eassumption.
    - intros h. induction h as [a b h | | ].
      + apply rt_step. destruct (red_be_pred_be _ _ _ _ _ h) as [h' | h'].
        * left. assumption.
        * right. assumption.
      + apply rt_refl.
      + eapply rt_trans. all: eassumption. }
  intros h1 h2. apply e in h1, h2.
  destruct (hc _ _ _ h1 h2) as (t3 & h13 & h23).
  exists t3. split. all: apply e. all: assumption.
Qed.

(** ** Church–Rosser (Corollary 8.6)

  Convertible terms are related by the equivalence closure of [→βη] (Lemma 4.12), and
  confluence turns such a sequence of steps into a common reduct. *)

Corollary church_rosser Γ l t u T :
  Γ ⊢< l > t ≡ u : T →
  ∃ w, Γ ⊢< l > t →βη* w : T ∧ Γ ⊢< l > u →βη* w : T.
Proof.
  intros h. apply conv_convr in h as [_ h].
  apply clos_rst_rst1n_iff in h.
  induction h as [t | t v u [h1 | h1] h (w & hvw & huw)].
  - exists t. split. all: apply rt_refl.
  - exists w. split. 2: assumption.
    eapply rt_trans. 2: exact hvw. apply rt_step. assumption.
  - destruct (confluence _ _ _ _ _ _ (rt_step _ (λ t u, Γ ⊢< l > t →βη u : T) _ _ h1) hvw) as (w' & htw' & hww').
    exists w'. split. 1: assumption.
    eapply rt_trans. 1: exact huw. assumption.
Qed.

End Confluence.

End Make.
