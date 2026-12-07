(** * Weak head reduction (Section 3.1)

  Spines and weak head normal forms, weak head reduction (Definition 3.1), its
  determinism, and its subject reduction (Lemma 3.2). *)

From Stdlib Require Import Utf8 List Arith Lia Relation_Definitions Relation_Operators
  Operators_Properties.
From DTT Require Import core unscoped Util RAsimpl Levels UnitTypes.
From DTT Require Injectivity.

Module Make (Import L : Levels) (Import U : UnitTypes).

Module Export InjectivityL := Injectivity.Make L U.

Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

(** Spines: variables and eliminations whose principal argument is a spine. *)
Inductive spine : term → Prop :=
| spine_var x : spine (var x)
| spine_app i j A B t u : spine t → spine (app i j A B t u)
| spine_pi1 i j A B t : spine t → spine (pi1 i j A B t)
| spine_pi2 i j A B t : spine t → spine (pi2 i j A B t)
| spine_rec l P t a b : spine t → spine (rec l P t a b).

(** The types at which neutral forms are long normal forms: positive canonical types
  and spines. *)
Inductive pos_or_spine : term → Prop :=
| pos_nat : pos_or_spine Nat
| pos_sort l : pos_or_spine (Sort l)
| pos_spine T : spine T → pos_or_spine T.

#[export] Hint Constructors pos_or_spine : core.

(** ** Weak head normal forms

  Weak head normal forms, defined syntactically: canonical types, introductions and
  spines. They have no weak head reduction step ([wnf_whnf]). *)

Inductive whnf : term → Prop :=
| whnf_can C : canonical C → whnf C
| whnf_lam i j A B t : whnf (lam i j A B t)
| whnf_pair i j A B a b : whnf (pair i j A B a b)
| whnf_star l : whnf (star l)
| whnf_zero : whnf zero
| whnf_succ t : whnf (succ t)
| whnf_ne t : spine t → whnf t.

#[export] Hint Constructors whnf : core.

(** ** Weak head reduction (Definition 3.1) *)

Reserved Notation "t →w u" (at level 70).

Inductive red_w : term → term → Prop :=
| w_beta_app i j A B i' j' A' B' t u :
    app i j A B (lam i' j' A' B' t) u →w t <[ u .. ]
| w_beta_pi1 i j A B i' j' A' B' t1 t2 :
    pi1 i j A B (pair i' j' A' B' t1 t2) →w t1
| w_beta_pi2 i j A B i' j' A' B' t1 t2 :
    pi2 i j A B (pair i' j' A' B' t1 t2) →w t2
| w_beta_rec_zero l P a b :
    rec l P zero a b →w a
| w_beta_rec_succ l P t a b :
    rec l P (succ t) a b →w b <[ (rec l P t a b) .: t .. ]
| w_app i j A B t t' u :
    t →w t' →
    app i j A B t u →w app i j A B t' u
| w_pi1 i j A B t t' :
    t →w t' →
    pi1 i j A B t →w pi1 i j A B t'
| w_pi2 i j A B t t' :
    t →w t' →
    pi2 i j A B t →w pi2 i j A B t'
| w_rec l P t t' a b :
    t →w t' →
    rec l P t a b →w rec l P t' a b

where "t →w u" := (red_w t u).

Notation "t →w* u" := (clos_refl_trans term red_w t u) (at level 70).

Lemma red_w_star_ctx (f : term → term) t t' :
  (∀ t t', t →w t' → f t →w f t') →
  t →w* t' →
  f t →w* f t'.
Proof.
  intros hf h. induction h.
  - apply rt_step. auto.
  - apply rt_refl.
  - eapply rt_trans. all: eassumption.
Qed.

(** ** Weak head normalisation (Section 3.1)

  Weak head normal forms have no [→w]-step, and weak head reduction is deterministic.
  Weak head normalisation [t ↘w u] is [t →w* u] where [u] is a weak head normal form, so
  the weak head normal form of a term is unique. *)
Definition wnf (t : term) : Prop :=
  ∀ c, ¬ t →w c.

Definition red_w_nf (t u : term) : Prop :=
  t →w* u ∧ whnf u.

Notation "t ↘w u" := (red_w_nf t u) (at level 70).

Lemma red_w_det t a b :
  t →w a →
  t →w b →
  a = b.
Proof.
  intros h1. induction h1 in b |- *. all: intros h2. all: inversion h2. all: subst.
  all: try reflexivity.
  all: try solve [ match goal with h : _ →w _ |- _ => solve [ inversion h ] end ].
  all: f_equal. all: auto.
Qed.

Lemma whnf_refl C C' :
  (∀ C'', ¬ C →w C'') →
  C →w* C' →
  C' = C.
Proof.
  intros hC h. apply clos_rt_rt1n_iff in h. destruct h as [| y z h1 _].
  - reflexivity.
  - exfalso. eapply hC. eassumption.
Qed.

Lemma whnf_unique t a b :
  t →w* a →
  t →w* b →
  (∀ c, ¬ a →w c) →
  (∀ c, ¬ b →w c) →
  a = b.
Proof.
  intros ha. apply clos_rt_rt1n_iff in ha.
  induction ha as [t | t t1 a h1 h ih] in b |- *. all: intros hb na nb.
  - symmetry. eapply whnf_refl. all: eassumption.
  - apply clos_rt_rt1n_iff in hb. destruct hb as [| t2 b h2 hb].
    + exfalso. eapply nb. eassumption.
    + pose proof (red_w_det _ _ _ h1 h2). subst.
      apply ih. 2,3: assumption. apply clos_rt_rt1n_iff. assumption.
Qed.

Lemma spine_red_w C C' :
  spine C →
  ¬ C →w C'.
Proof.
  intros h. induction h in C' |- *. all: intros hw. all: inversion hw. all: subst.
  all: try solve [ inversion h ].
  all: eapply IHh ; eassumption.
Qed.

Lemma wnf_spine t :
  spine t →
  wnf t.
Proof.
  intros h c. apply spine_red_w. assumption.
Qed.

Lemma wnf_whnf t :
  whnf t →
  wnf t.
Proof.
  intros h. destruct h as [C hC | | | | | | t hs].
  - intros c hc. destruct hC. all: inversion hc.
  - intros c hc. inversion hc.
  - intros c hc. inversion hc.
  - intros c hc. inversion hc.
  - intros c hc. inversion hc.
  - intros c hc. inversion hc.
  - apply wnf_spine. assumption.
Qed.

Lemma red_w_nf_det t a b :
  t ↘w a →
  t ↘w b →
  a = b.
Proof.
  intros [ha na] [hb nb]. eapply whnf_unique. 1,2: eassumption.
  all: apply wnf_whnf. all: assumption.
Qed.

(** ** Subject reduction for weak head reduction (Lemma 3.2)

  Weak head reduction ignores the annotations of the redexes it contracts: on
  well-typed terms, they are convertible by Hypothesis 2.9. *)

Section SubjectReduction.

Context `{HI : Injectivity}.

(** Lemma 3.2, for one step; the typing of the reduct follows by validity. *)
Lemma red_w_conv Γ l t t' T :
  Γ ⊢< l > t : T →
  t →w t' →
  Γ ⊢< l > t ≡ t' : T.
Proof.
  intros ht h. induction h in Γ, l, T, ht |- *.
  (* compatibility rules: by the congruence rules of conversion *)
  6-9: apply type_inv in ht ; inversion ht ; subst ;
    eapply conv_conv ; [ econstructor ; eauto using conv_refl | apply conv_sym ; eassumption ].
  (* β-rules: by inversion, Hypothesis 2.9, the congruence rules and the β-rules of
     conversion *)
  - apply type_inv in ht. inversion ht. subst.
    destruct (lam_pi_inv _ _ _ _ _ _ _ _ _ _ t_Wt) as (<- & <- & hA & hB & hs).
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    eapply conv_trans. 2: (eapply conv_beta ; eassumption).
    econstructor. 1-3: eauto using conv_refl. 2: apply conv_refl ; assumption.
    eapply conv_conv.
    + econstructor. 1: eauto using validity_conv_right.
      * apply conv_sym. eassumption.
      * eapply conv_conv_ext. 2: eassumption. apply conv_sym. assumption.
      * apply conv_refl. eapply ty_conv_ext. 2: eassumption.
        eapply type_conv. 1: eassumption. assumption.
    + apply conv_sym. apply conv_pi'. all: assumption.
  - apply type_inv in ht. inversion ht. subst.
    destruct (pair_sigma_inv _ _ _ _ _ _ _ _ _ _ _ t_Wt) as (<- & <- & hA & hB & ha & hb).
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    eapply pi1_pair_conv. all: assumption.
  - apply type_inv in ht. inversion ht. subst.
    destruct (pair_sigma_inv _ _ _ _ _ _ _ _ _ _ _ t_Wt) as (<- & <- & hA & hB & ha & hb).
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    eapply conv_trans with (u := pi2 i j A B (pair i j A B t1 t2)).
    + econstructor. 1-3: eauto using conv_refl. eapply pair_conv_annot. all: assumption.
    + eapply conv_conv. 1: (eapply conv_pi2pair ; eassumption).
      apply conv_sym. eapply conv_sort_refl_subst1. 1: eassumption.
      eapply pi1_pair_conv. all: assumption.
  - apply type_inv in ht. inversion ht. subst.
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    eapply conv_rec_zero. all: assumption.
  - apply type_inv in ht. inversion ht. subst.
    apply type_inv in t_Wt. inversion t_Wt. subst.
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    eapply conv_rec_succ. all: assumption.
Qed.

(** Lemma 3.2 *)
Lemma red_w_star_conv Γ l t u T :
  Γ ⊢< l > t : T →
  t →w* u →
  Γ ⊢< l > t ≡ u : T.
Proof.
  intros ht h. apply clos_rt_rt1n_iff in h. induction h as [| t t1 u h1 h ih].
  - apply conv_refl. assumption.
  - assert (h1' : Γ ⊢< l > t ≡ t1 : T) by (eapply red_w_conv ; eassumption).
    eapply conv_trans. 1: exact h1'. apply ih. eapply validity_conv_right. exact h1'.
Qed.

End SubjectReduction.

End Make.
