(** * Negative heads and η-expansion (Sections 4.2 and 4.3) *)

From Stdlib Require Import Utf8 List Arith Lia.
From DTT Require Import core unscoped Util RAsimpl Levels.
From DTT Require LongNormalForms.

Module Make (Import L : Levels).

Include LongNormalForms.Make L.


Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

(** ** Negative heads (Definition 4.2)

  Heads are represented by terms, which are the canonical types built with a negative
  type former, so that substitution applies to them directly. *)

Inductive is_head : term → Prop :=
| head_pi i j A B : is_head (Pi i j A B)
| head_sigma i j A B : is_head (Sigma i j A B)
| head_unit l : is_head (Unit l).

#[export] Hint Constructors is_head : core.

(** The level [l_h] of a head [h]. *)
Definition hlvl (h : term) : level :=
  match h with
  | Pi i j _ _ | Sigma i j _ _ => lmax i j
  | Unit l => l
  | _ => lzero
  end.

(** [T] has negative head [h] in [Γ]. *)
Definition negh Γ T h : Prop :=
  is_head h ∧ Γ ⊢< lsucc (hlvl h) > T ≡ h : Sort (hlvl h).

Notation "Γ ⊢ T ▹ h" := (negh Γ T h) (at level 50, T, h at next level).

(** ** η-expansion along a head (Definition 4.3) *)

Definition eta_exp (h t : term) : term :=
  match h with
  | Pi i j A B => lam i j A B (app i j (S ⋅ A) (up_ren S ⋅ B) (S ⋅ t) (var 0))
  | Sigma i j A B => pair i j A B (pi1 i j A B t) (pi2 i j A B t)
  | Unit l => star l
  | _ => t
  end.

Lemma head_typing Γ h :
  is_head h →
  ⊢ Γ →
  (∀ T, Γ ⊢< lsucc (hlvl h) > T ≡ h : Sort (hlvl h) → Γ ⊢< lsucc (hlvl h) > h : Sort (hlvl h)).
Proof.
  intros _ _ T hT. eapply validity_conv_right. eassumption.
Qed.

Lemma negh_conv Γ T T' h l :
  Γ ⊢ T ▹ h →
  Γ ⊢< lsucc l > T ≡ T' : Sort l →
  Γ ⊢ T' ▹ h.
Proof.
  intros [hh hT] hTT'. split. 1: assumption.
  assert (l = hlvl h) as ->.
  { eapply validity_conv_left in hT, hTT'.
    eapply sort_unique in hT. 2: exact hTT'. lvl. }
  eauto using conv_trans, conv_sym.
Qed.

Lemma negh_conv_ctx Γ Δ T h :
  Γ ⊢ T ▹ h →
  ⊢ Γ ≡ Δ →
  Δ ⊢ T ▹ h.
Proof.
  intros [hh hT] hc. split. 1: assumption.
  eapply conv_in_ctx_conv. all: eassumption.
Qed.

(** The components of a head are well typed. *)
Lemma negh_inv Γ T h :
  Γ ⊢ T ▹ h →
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

(** Lemma 4.4 *)
Lemma eta_typing Γ l t T h :
  Γ ⊢< l > t : T →
  Γ ⊢ T ▹ h →
  l = hlvl h ∧
  Γ ⊢< l > eta_exp h t : T ∧
  Γ ⊢< l > t ≡ eta_exp h t : T.
Proof.
  intros ht hh.
  pose proof (negh_inv _ _ _ hh) as hc.
  destruct hh as [hh hT].
  assert (l = hlvl h) as ->.
  { apply validity_ty_ty in ht. eapply validity_conv_left in hT.
    eapply sort_unique in ht. 2: exact hT. lvl. }
  split. 1: reflexivity.
  assert (ht' : Γ ⊢< hlvl h > t : h) by eauto using type_conv.
  assert (h1 : Γ ⊢< hlvl h > t ≡ eta_exp h t : h).
  { destruct hh as [i j A B | i j A B | k]. all: cbn in *.
    - destruct hc. eapply conv_eta_pi. all: assumption.
    - destruct hc. eapply conv_eta_sigma. all: assumption.
    - eapply conv_eta_unit. assumption. }
  assert (h2 : Γ ⊢< hlvl h > t ≡ eta_exp h t : T) by eauto using conv_conv, conv_sym.
  split. 2: assumption.
  eapply validity_conv_right. eassumption.
Qed.

(** ** Substitution and iterated expansions (Section 4.4) *)

Lemma is_head_subst h σ :
  is_head h →
  is_head (h <[ σ ]).
Proof.
  intros []. all: cbn. all: constructor.
Qed.

Lemma hlvl_subst h σ :
  is_head h →
  hlvl (h <[ σ ]) = hlvl h.
Proof.
  intros []. all: reflexivity.
Qed.

Lemma eta_exp_subst h t σ :
  is_head h →
  (eta_exp h t) <[ σ ] = eta_exp (h <[ σ ]) (t <[ σ ]).
Proof.
  intros []. all: cbn. 3: reflexivity.
  - f_equal. f_equal. all: rasimpl. all: reflexivity.
  - reflexivity.
Qed.

(** Iterated expansions (Definition 4.7): [etas [h1 ; … ; hn] t] is
  [η_{h1}(… η_{hn}(t) …)]. *)
Fixpoint etas (H : list term) (t : term) : term :=
  match H with
  | [] => t
  | h :: H => eta_exp h (etas H t)
  end.

Definition neghs Γ T (H : list term) : Prop :=
  Forall (negh Γ T) H.

(** Lemma 4.8 *)

Lemma etas_app H H' t :
  etas H (etas H' t) = etas (H ++ H') t.
Proof.
  induction H as [| h H ih]. 1: reflexivity.
  cbn. rewrite ih. reflexivity.
Qed.

Lemma etas_subst H t σ :
  Forall is_head H →
  (etas H t) <[ σ ] = etas (map (subst_term σ) H) (t <[ σ ]).
Proof.
  intros hH. induction hH as [| h H hh hH ih]. 1: reflexivity.
  cbn. rewrite eta_exp_subst. 2: assumption.
  rewrite ih. reflexivity.
Qed.

Lemma negh_subst Γ Δ σ T h :
  Γ ⊢ T ▹ h →
  ⊢ Δ →
  Δ ⊢s σ : Γ →
  Δ ⊢ T <[ σ ] ▹ h <[ σ ].
Proof.
  intros [hh hT] hΔ hσ. split.
  - apply is_head_subst. assumption.
  - rewrite hlvl_subst. 2: assumption.
    eapply typing_conversion_subst in hT. 2,3: eassumption.
    exact hT.
Qed.

Lemma neghs_subst Γ Δ σ T H :
  neghs Γ T H →
  ⊢ Δ →
  Δ ⊢s σ : Γ →
  neghs Δ (T <[ σ ]) (map (subst_term σ) H).
Proof.
  intros hH hΔ hσ. unfold neghs in *.
  induction hH. all: cbn. all: constructor.
  all: eauto using negh_subst.
Qed.

Lemma neghs_heads Γ T H :
  neghs Γ T H →
  Forall is_head H.
Proof.
  intros h. induction h as [| h H [hh _] _ ih]. all: constructor. all: assumption.
Qed.

Lemma etas_typing Γ l t T H :
  Γ ⊢< l > t : T →
  neghs Γ T H →
  Γ ⊢< l > etas H t : T ∧
  Γ ⊢< l > t ≡ etas H t : T.
Proof.
  intros ht hH. induction hH as [| h H hh hH ih].
  - cbn. split. 1: assumption. apply conv_refl. assumption.
  - cbn. destruct ih as [ih1 ih2].
    destruct (eta_typing _ _ _ _ _ ih1 hh) as (_ & h1 & h2).
    split. 1: assumption.
    eapply conv_trans. all: eassumption.
Qed.

Lemma neghs_conv Γ T T' H l :
  neghs Γ T H →
  Γ ⊢< lsucc l > T ≡ T' : Sort l →
  neghs Γ T' H.
Proof.
  intros hH hT. induction hH. all: constructor. 2: assumption.
  eapply negh_conv. all: eassumption.
Qed.

Lemma neghs_conv_ctx Γ Δ T H :
  neghs Γ T H →
  ⊢ Γ ≡ Δ →
  neghs Δ T H.
Proof.
  intros hH hc. induction hH. all: constructor. 2: assumption.
  eapply negh_conv_ctx. all: eassumption.
Qed.

Lemma neghs_app Γ T H H' :
  neghs Γ T H →
  neghs Γ T H' →
  neghs Γ T (H ++ H').
Proof.
  intros. apply Forall_app. split. all: assumption.
Qed.

(** Assuming Hypothesis 2.8, two heads of the same type have the same type former and
  levels, and convertible components, and no type convertible to [Nat] has a head. *)

Section Injectivity.

Context `{Injectivity}.

Lemma negh_unique Γ T h h' :
  Γ ⊢ T ▹ h →
  Γ ⊢ T ▹ h' →
  canonical_conv Γ h h'.
Proof.
  intros [hh hT] [hh' hT'].
  assert (e : hlvl h = hlvl h').
  { eapply validity_conv_left in hT, hT'. eapply sort_unique in hT. 2: exact hT'. lvl. }
  rewrite e in hT.
  eapply injectivity.
  - destruct hh. all: constructor.
  - destruct hh'. all: constructor.
  - eapply conv_trans. 1: apply conv_sym. all: eassumption.
Qed.

Lemma negh_nat Γ T h :
  Γ ⊢ T ▹ h →
  Γ ⊢< lsucc lzero > T ≡ Nat : Sort lzero →
  False.
Proof.
  intros hh hT.
  eapply negh_conv in hh. 2: eassumption.
  destruct hh as [hh hN].
  eapply injectivity in hN.
  - destruct hh. all: inversion hN.
  - constructor.
  - destruct hh. all: constructor.
Qed.

End Injectivity.

End Make.
