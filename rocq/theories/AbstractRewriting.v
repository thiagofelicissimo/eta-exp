From Stdlib Require Import Utf8 Relation_Definitions Relation_Operators Operators_Properties.

Set Default Goal Selector "!".

(** * Abstract rewriting

  Standard notions on binary relations, following Section 3 of the paper.
  We write [R^*] for [clos_refl_trans X R]. *)

Section AbstractRewriting.

Context {X : Type}.

Definition diamond (R : relation X) : Prop :=
  ∀ a b c, R a b → R a c → ∃ d, R b d ∧ R c d.

Definition confluent (R : relation X) : Prop :=
  diamond (clos_refl_trans X R).

Definition commute (R S : relation X) : Prop :=
  ∀ a b c, R a b → S a c → ∃ d, S b d ∧ R c d.

Definition union (R S : relation X) : relation X :=
  λ a b, R a b ∨ S a b.

Lemma commute_sym R S :
  commute R S → commute S R.
Proof.
  intros h a b c hb hc.
  destruct (h a c b hc hb) as (d & h1 & h2).
  eauto.
Qed.

Lemma diamond_commute R :
  diamond R ↔ commute R R.
Proof.
  split.
  - intros h a b c hb hc. destruct (h a b c hb hc) as (d & h1 & h2). eauto.
  - intros h a b c hb hc. destruct (h a b c hb hc) as (d & h1 & h2). eauto.
Qed.

(** Strip lemma (Lemma 3.2) *)

Lemma strip R S :
  commute R S →
  ∀ a b c,
    R a b →
    clos_refl_trans X S a c →
    ∃ d, clos_refl_trans X S b d ∧ R c d.
Proof.
  intros h a b c hb hc.
  apply clos_rt_rt1n_iff in hc.
  induction hc as [a | a c1 c hc1 hc IH] in b, hb |- *.
  - exists b. split.
    + apply rt_refl.
    + assumption.
  - destruct (h _ _ _ hb hc1) as (d1 & hbd1 & hc1d1).
    destruct (IH _ hc1d1) as (d & hd1d & hcd).
    exists d. split.
    + eapply rt_trans.
      * apply rt_step. eassumption.
      * assumption.
    + assumption.
Qed.

Lemma commute_star_l R S :
  commute R S →
  commute R (clos_refl_trans X S).
Proof.
  intros h a b c hb hc. eapply strip. all: eassumption.
Qed.

Lemma commute_star R S :
  commute R S →
  commute (clos_refl_trans X R) (clos_refl_trans X S).
Proof.
  intros h a b c hb hc.
  apply clos_rt_rt1n_iff in hb.
  induction hb as [a | a b1 b hb1 hb IH] in c, hc |- *.
  - exists c. split.
    + assumption.
    + apply rt_refl.
  - destruct (strip _ _ h _ _ _ hb1 hc) as (d1 & hb1d1 & hcd1).
    destruct (IH _ hb1d1) as (d & hbd & hd1d).
    exists d. split.
    + assumption.
    + eapply rt_trans.
      * apply rt_step. eassumption.
      * assumption.
Qed.

(** Tiling (Lemma 3.3) *)

Lemma tiling R :
  diamond R →
  diamond (clos_refl_trans X R).
Proof.
  intros h. apply diamond_commute. apply commute_star.
  apply diamond_commute. assumption.
Qed.

Lemma star_incl (R S : relation X) :
  inclusion X R S →
  inclusion X (clos_refl_trans X R) (clos_refl_trans X S).
Proof.
  intros h a b hab. induction hab.
  - apply rt_step. eauto.
  - apply rt_refl.
  - eapply rt_trans. all: eassumption.
Qed.

Lemma star_idem (R : relation X) :
  inclusion X (clos_refl_trans X (clos_refl_trans X R)) (clos_refl_trans X R).
Proof.
  intros a b hab. induction hab.
  - assumption.
  - apply rt_refl.
  - eapply rt_trans. all: eassumption.
Qed.

Lemma diamond_ext (R S : relation X) :
  (∀ a b, R a b ↔ S a b) →
  diamond R →
  diamond S.
Proof.
  intros e h a b c hb hc.
  apply e in hb, hc.
  destruct (h _ _ _ hb hc) as (d & h1 & h2).
  exists d. split. all: apply e. all: assumption.
Qed.

(** Corollary 3.4 *)

Corollary diamond_confluent (Red R : relation X) :
  inclusion X Red R →
  inclusion X R (clos_refl_trans X Red) →
  diamond R →
  confluent Red.
Proof.
  intros h1 h2 h. unfold confluent.
  eapply diamond_ext. 2: apply tiling. 2: eassumption.
  intros a b. split.
  - intros hab. apply star_idem. eapply star_incl. 2: eassumption.
    assumption.
  - apply star_incl. assumption.
Qed.

(** A union of commuting relations with the diamond property has the
    diamond property. *)

Lemma diamond_union R S :
  diamond R →
  diamond S →
  commute R S →
  diamond (union R S).
Proof.
  intros hR hS hRS a b c [hb | hb] [hc | hc].
  - destruct (hR _ _ _ hb hc) as (d & h1 & h2).
    exists d. split. all: left. all: assumption.
  - destruct (hRS _ _ _ hb hc) as (d & h1 & h2).
    exists d. split.
    + right. assumption.
    + left. assumption.
  - destruct (hRS _ _ _ hc hb) as (d & h1 & h2).
    exists d. split.
    + left. assumption.
    + right. assumption.
  - destruct (hS _ _ _ hb hc) as (d & h1 & h2).
    exists d. split. all: right. all: assumption.
Qed.

End AbstractRewriting.
