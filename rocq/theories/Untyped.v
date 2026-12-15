(** * The untyped checker (Section 8.3, Definition 8.11, Figure 7)

  The untyped checker, its soundness (Lemma 8.12), and its completeness without unit types
  (Corollary 8.15), derived from that of the term-first checker (Theorem 8.14). *)

From Stdlib Require Import Utf8 List Arith Lia Relation_Definitions Relation_Operators
  Operators_Properties.
From DTT Require Import core unscoped Util RAsimpl Levels UnitTypes.
From DTT Require TermFirst.

Module Make (Import L : Levels) (Import U : UnitTypes).

Module Export TermFirstL := TermFirst.Make L U.

Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

(** ** The untyped checker (Figure 7)

  The judgements [t ≅ t'] and [S ≅ne S'] are [ut t t'] and [ut_ne S S']. A whne compared
  to an abstraction is η-expanded along the annotations of the abstraction, and a whne
  compared to a pair along the annotations of the pair. *)

Reserved Notation "t ≅ u" (at level 70, u at next level).
Reserved Notation "t ≅ne u" (at level 70, u at next level).

Inductive ut : term → term → Prop :=
| ut_lam t t' i j A B m i' j' A' B' m' :
    t ↘w lam i j A B m →
    t' ↘w lam i' j' A' B' m' →
    m ≅ m' →
    t ≅ t'
| ut_lam_ne t t' i j A B m s' :
    t ↘w lam i j A B m →
    t' ↘w s' →
    whne s' →
    m ≅ app i j (S ⋅ A) (up_ren S ⋅ B) (S ⋅ s') (var 0) →
    t ≅ t'
| ut_ne_lam t t' s i' j' A' B' m' :
    t ↘w s →
    whne s →
    t' ↘w lam i' j' A' B' m' →
    app i' j' (S ⋅ A') (up_ren S ⋅ B') (S ⋅ s) (var 0) ≅ m' →
    t ≅ t'
| ut_pair t t' i j A B m1 m2 i' j' A' B' m1' m2' :
    t ↘w pair i j A B m1 m2 →
    t' ↘w pair i' j' A' B' m1' m2' →
    m1 ≅ m1' →
    m2 ≅ m2' →
    t ≅ t'
| ut_pair_ne t t' i j A B m1 m2 s' :
    t ↘w pair i j A B m1 m2 →
    t' ↘w s' →
    whne s' →
    m1 ≅ pi1 i j A B s' →
    m2 ≅ pi2 i j A B s' →
    t ≅ t'
| ut_ne_pair t t' s i' j' A' B' m1' m2' :
    t ↘w s →
    whne s →
    t' ↘w pair i' j' A' B' m1' m2' →
    pi1 i' j' A' B' s ≅ m1' →
    pi2 i' j' A' B' s ≅ m2' →
    t ≅ t'
| ut_star t t' k k' :
    unit_on = true →
    t ↘w star k →
    t' ↘w star k' →
    t ≅ t'
| ut_star_ne t t' k s' :
    unit_on = true →
    t ↘w star k →
    t' ↘w s' →
    whne s' →
    t ≅ t'
| ut_ne_star t t' s k' :
    unit_on = true →
    t ↘w s →
    whne s →
    t' ↘w star k' →
    t ≅ t'
| ut_zero t t' :
    t ↘w zero →
    t' ↘w zero →
    t ≅ t'
| ut_succ t t' m m' :
    t ↘w succ m →
    t' ↘w succ m' →
    m ≅ m' →
    t ≅ t'
| ut_sort t t' k :
    t ↘w Sort k →
    t' ↘w Sort k →
    t ≅ t'
| ut_unit_ty t t' k :
    t ↘w Unit k →
    t' ↘w Unit k →
    t ≅ t'
| ut_nat t t' :
    t ↘w Nat →
    t' ↘w Nat →
    t ≅ t'
| ut_pi_ty t t' i j A B A' B' :
    t ↘w Pi i j A B →
    t' ↘w Pi i j A' B' →
    A ≅ A' →
    B ≅ B' →
    t ≅ t'
| ut_sigma_ty t t' i j A B A' B' :
    t ↘w Sigma i j A B →
    t' ↘w Sigma i j A' B' →
    A ≅ A' →
    B ≅ B' →
    t ≅ t'
| ut_whne t t' s s' :
    t ↘w s →
    t' ↘w s' →
    whne s →
    whne s' →
    s ≅ne s' →
    t ≅ t'

with ut_ne : term → term → Prop :=
| ut_var x :
    var x ≅ne var x
| ut_app i j A B i' j' A' B' m m' q q' :
    m ≅ne m' →
    q ≅ q' →
    app i j A B m q ≅ne app i' j' A' B' m' q'
| ut_pi1 i j A B i' j' A' B' m m' :
    m ≅ne m' →
    pi1 i j A B m ≅ne pi1 i' j' A' B' m'
| ut_pi2 i j A B i' j' A' B' m m' :
    m ≅ne m' →
    pi2 i j A B m ≅ne pi2 i' j' A' B' m'
| ut_rec l P P' m m' a a' b b' :
    m ≅ne m' →
    P ≅ P' →
    a ≅ a' →
    b ≅ b' →
    rec l P m a b ≅ne rec l P' m' a' b'

where "t ≅ u" := (ut t u)
and "t ≅ne u" := (ut_ne t u).

Scheme ut_mut := Induction for ut Sort Prop
  with ut_ne_mut := Induction for ut_ne Sort Prop.
Combined Scheme ut_mutind from ut_mut, ut_ne_mut.

(** ** Inversion for whnes and renamings (Lemma 8.13) *)

Ltac rinv :=
  repeat match goal with
  | e : ?c = ?r ⋅ ?t |- _ =>
    is_var t ; destruct t ; cbn in e ; try discriminate ;
    first [ injection e as ; subst | clear e ]
  end.

Lemma up_ren_inj ρ :
  (∀ x y, ρ x = ρ y → x = y) →
  (∀ x y, up_ren ρ x = up_ren ρ y → x = y).
Proof.
  intros hinj [| x] [| y] e. all: cbn in e. all: unfold funcomp in e. all: try discriminate.
  1: reflexivity. f_equal. apply hinj. injection e. auto.
Qed.

Lemma whne_red_w_eq s w :
  whne s →
  s ↘w w →
  w = s.
Proof.
  intros hs hw. eapply red_w_nf_det. 1: exact hw.
  split. 1: apply rt_refl. apply whnf_ne. assumption.
Qed.

(** On two whnes, only the rule for whnes applies. *)
Lemma ut_whne_inv s s' :
  whne s →
  whne s' →
  s ≅ s' →
  s ≅ne s'.
Proof.
  intros hs hs' h. inversion h. all: subst.
  all: repeat match goal with
    | hn : whne ?a, e : ?a ↘w _ |- _ => apply (whne_red_w_eq _ _ hn) in e
    end.
  all: subst.
  all: try solve [ inversion hs | inversion hs' ].
  assumption.
Qed.

(** The untyped checker reflects injective renamings. *)
Lemma ut_ren_inv :
  (∀ t t', t ≅ t' → ∀ ρ t0 t0', (∀ x y, ρ x = ρ y → x = y) →
    t = ρ ⋅ t0 → t' = ρ ⋅ t0' → t0 ≅ t0') ∧
  (∀ s s', s ≅ne s' → ∀ ρ s0 s0', (∀ x y, ρ x = ρ y → x = y) →
    s = ρ ⋅ s0 → s' = ρ ⋅ s0' → s0 ≅ne s0').
Proof.
  apply ut_mutind.
  all: intros.
  all: subst.
  all: repeat match goal with
    | h : ?r ⋅ ?t ↘w _ |- _ =>
      let s0 := fresh "s" in let e := fresh "e" in let h0 := fresh "h" in
      destruct (red_w_nf_ren_inv _ _ _ h) as (s0 & e & h0) ; clear h
    end.
  all: subst.
  all: rinv.
  all: repeat match goal with
    | h : whne (?r ⋅ ?t) |- _ => apply whne_ren_inv in h
    end.
  all: try match goal with e : ?r _ = ?r _ , h : ∀ x y, _ |- _ => apply h in e ; subst end.
  18-22: constructor.
  17: eapply ut_whne. 16: eapply ut_sigma_ty. 15: eapply ut_pi_ty. 14: eapply ut_nat.
  13: eapply ut_unit_ty. 12: eapply ut_sort. 11: eapply ut_succ. 10: eapply ut_zero.
  9: eapply ut_ne_star. 8: eapply ut_star_ne. 7: eapply ut_star. 6: eapply ut_ne_pair.
  5: eapply ut_pair_ne. 4: eapply ut_pair. 3: eapply ut_ne_lam. 2: eapply ut_lam_ne.
  1: eapply ut_lam.
  all: try eassumption.
  all: match goal with
    | h : ∀ ρ t0 t0', _ → _ → _ → _, hρ : ∀ x y, ?r x = ?r y → x = y |- _ =>
      let tac r' := solve [ eapply (h r') ; [
        repeat apply up_ren_inj ; exact hρ |
        first [ reflexivity | asimpl ; reflexivity ] ..
      ] ] in
      first [ tac r | tac (upRen_term_term r) | tac (upRen_term_term (upRen_term_term r)) ]
    end.
Qed.

(** ** The term-first checker and the untyped checker (Theorem 8.14)

  Without unit types, the untyped checker succeeds whenever the term-first checker does,
  by induction on the derivation of the latter. The rules correspond one to one, except
  for two whnes at a Π-type or a Σ-type, which the term-first checker η-expands: the
  untyped checker then succeeds on the expansions, hence, by inversion, on the whnes,
  using [ut_ren_inv] for the weakenings at Π-types. *)
Lemma ut_of_tm :
  unit_on = false →
  (∀ Ξ t t' L, Ξ ⊢tm t ≅ t' : L → t ≅ t') ∧
  (∀ Ξ S S' L, Ξ ⊢tm S ≅ne S' : L → S ≅ne S').
Proof.
  intros hoff. apply tm_mutind.
  all: intros.
  (* the rules for unit types require them *)
  all: try congruence.
  - eapply ut_lam. all: eassumption.
  - eapply ut_lam_ne. all: eassumption.
  - eapply ut_ne_lam. all: eassumption.
  - eapply ut_pair. all: eassumption.
  - eapply ut_pair_ne. all: eassumption.
  - eapply ut_ne_pair. all: eassumption.
  - eapply ut_zero. all: eassumption.
  - eapply ut_succ. all: eassumption.
  - eapply ut_sort. all: eassumption.
  - eapply ut_nat. all: eassumption.
  - eapply ut_pi_ty. all: eassumption.
  - eapply ut_sigma_ty. all: eassumption.
  - (* whnes at Π-types *)
    eapply ut_whne. 1-4: eassumption.
    match goal with h : (app _ _ _ _ _ _) ≅ (app _ _ _ _ _ _) |- _ =>
      apply ut_whne_inv in h ; [ | constructor ; apply whne_ren ; assumption .. ] ;
      inversion h ; subst
    end.
    eapply (proj2 ut_ren_inv). 1: eassumption. 2,3: reflexivity.
    intros x y e. injection e. auto.
  - (* whnes at Σ-types *)
    eapply ut_whne. 1-4: eassumption.
    match goal with h : (pi1 _ _ _ _ _) ≅ (pi1 _ _ _ _ _) |- _ =>
      apply ut_whne_inv in h ; [ | constructor ; assumption .. ] ;
      inversion h ; subst
    end.
    assumption.
  - eapply ut_whne. all: eassumption.
  - constructor.
  - constructor. all: assumption.
  - constructor. assumption.
  - constructor. assumption.
  - constructor. all: assumption.
Qed.

Section Untyped.

Context `{HI : Injectivity}.

(** ** Soundness (Lemma 8.12) *)

Lemma ut_sound_gen :
  (∀ t t', t ≅ t' → ∀ Γ l T,
    Γ ⊢< l > t : T → Γ ⊢< l > t' : T → Γ ⊢< l > t ≡ t' : T) ∧
  (∀ S S', S ≅ne S' → ∀ Γ l T l' T',
    Γ ⊢< l > S : T → Γ ⊢< l' > S' : T' →
    Γ ⊢< l > S ≡ S' : T).
Proof.
  apply ut_mutind.
  all: try solve [ sound_leaf ].
  - (* abstractions *)
    intros t t' i j A B m i' j' A' B' m' hw hw' h ih Γ l T ht ht'.
    eapply sound_lam. 1-4: eassumption. 1: (left ; reflexivity). 1,2: constructor.
    intros. apply ih. all: assumption.
  - (* abstraction and whne *)
    intros t t' i j A B m s' hw hw' hs' h ih Γ l T ht ht'.
    eapply sound_lam. 1-4: eassumption. 1: (left ; reflexivity). 1,2: constructor. 1: assumption.
    intros. apply ih. all: assumption.
  - (* whne and abstraction *)
    intros t t' s i' j' A' B' m' hw hs hw' h ih Γ l T ht ht'.
    eapply sound_lam. 1-4: eassumption. 1: (right ; reflexivity). 1,2: constructor. 1: assumption.
    intros. apply ih. all: assumption.
  - (* pairs *)
    intros t t' i j A B m1 m2 i' j' A' B' m1' m2' hw hw' h1 ih1 h2 ih2 Γ l T ht ht'.
    eapply sound_pair. 1-4: eassumption. 1: (left ; reflexivity). 1,2: constructor.
    intros. split. 1: apply ih1. apply ih2.
  - (* pair and whne *)
    intros t t' i j A B m1 m2 s' hw hw' hs' h1 ih1 h2 ih2 Γ l T ht ht'.
    eapply sound_pair. 1-4: eassumption. 1: (left ; reflexivity). 1,2: constructor. 1: assumption.
    intros. split. 1: apply ih1. apply ih2.
  - (* whne and pair *)
    intros t t' s i' j' A' B' m1' m2' hw hs hw' h1 ih1 h2 ih2 Γ l T ht ht'.
    eapply sound_pair. 1-4: eassumption. 1: (right ; reflexivity). 1,2: constructor. 1: assumption.
    intros. split. 1: apply ih1. apply ih2.
  - (* successor *)
    intros t t' m m' hw hw' h ih Γ l T ht ht'.
    eapply sound_succ. 1-4: eassumption. apply ih.
  - (* Π types *)
    intros t t' i j A B A' B' hw hw' hA ihA hB ihB Γ l T ht ht'.
    eapply sound_pi_ty. 1-4: eassumption. 1: apply ihA. intros. apply ihB. all: assumption.
  - (* Σ types *)
    intros t t' i j A B A' B' hw hw' hA ihA hB ihB Γ l T ht ht'.
    eapply sound_sigma_ty. 1-4: eassumption. 1: apply ihA. intros. apply ihB. all: assumption.
  - (* whnes *)
    intros t t' s s' hw hw' hs hs' h ih Γ l T ht ht'.
    eapply sound_whne. 1-4: eassumption. apply ih.
  - (* variable *)
    intros x Γ l T l' T' hS hS'. apply conv_refl. assumption.
  - (* application *)
    intros i j A B i' j' A' B' m m' q q' hm ihm hq ihq Γ l T l' T' hS hS'.
    apply type_inv in hS. inversion hS. subst. clear hS.
    apply type_inv in hS'. inversion hS'. subst. clear hS'.
    pose proof (ihm _ _ _ _ _ t_Wt t_Wt0) as hmm'.
    destruct (type_sort_unique _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hmm') t_Wt0) as (hPP & _).
    destruct (pi_inj _ _ _ _ _ _ _ _ _ _ hPP) as (<- & <- & hAA' & hBB').
    assert (hqq : Γ ⊢< i > q ≡ q' : A).
    { eapply ihq. 1: assumption. eapply type_conv. 1: eassumption. apply conv_sym. assumption. }
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    eapply conv_app. all: eassumption.
  - (* first projection *)
    intros i j A B i' j' A' B' m m' hm ihm Γ l T l' T' hS hS'.
    apply type_inv in hS. inversion hS. subst. clear hS.
    apply type_inv in hS'. inversion hS'. subst. clear hS'.
    pose proof (ihm _ _ _ _ _ t_Wt t_Wt0) as hmm'.
    destruct (type_sort_unique _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hmm') t_Wt0) as (hPP & _).
    destruct (sigma_inj _ _ _ _ _ _ _ _ _ _ hPP) as (<- & <- & hAA' & hBB').
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    eapply conv_pi1. all: eassumption.
  - (* second projection *)
    intros i j A B i' j' A' B' m m' hm ihm Γ l T l' T' hS hS'.
    apply type_inv in hS. inversion hS. subst. clear hS.
    apply type_inv in hS'. inversion hS'. subst. clear hS'.
    pose proof (ihm _ _ _ _ _ t_Wt t_Wt0) as hmm'.
    destruct (type_sort_unique _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hmm') t_Wt0) as (hPP & _).
    destruct (sigma_inj _ _ _ _ _ _ _ _ _ _ hPP) as (<- & <- & hAA' & hBB').
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    eapply conv_pi2. all: eassumption.
  - (* recursor *)
    intros k P P' m m' a a' b b' hm ihm hP ihP ha iha hb ihb Γ l T l' T' hS hS'.
    apply type_inv in hS. inversion hS. subst. clear hS.
    apply type_inv in hS'. inversion hS'. subst. clear hS'.
    pose proof (ihm _ _ _ _ _ t_Wt t_Wt0) as hmm'.
    assert (hΓ : ⊢ Γ) by (eapply validity_ty_ctx ; eassumption).
    pose proof (ihP _ _ _ P_Wt P_Wt0) as hPP.
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    econstructor. 1-3: assumption.
    * eapply iha. 1: assumption.
      eapply type_conv. 1: eassumption.
      eapply conv_subst1. 1: (apply conv_sym ; eassumption). apply conv_refl. constructor. assumption.
    * eapply ihb. 1: assumption.
      eapply ty_conv_ext. 2: (apply conv_sym ; exact hPP).
      eapply type_conv. 1: exact b_Wt0. apply conv_psucc. apply conv_sym. assumption.
Qed.

(** Soundness of the untyped checker (Lemma 8.12) *)
Theorem ut_sound Γ l t t' T :
  Γ ⊢< l > t : T →
  Γ ⊢< l > t' : T →
  t ≅ t' →
  Γ ⊢< l > t ≡ t' : T.
Proof.
  intros ht ht' h. eapply (proj1 ut_sound_gen). all: eassumption.
Qed.

(** ** Completeness without unit types (Corollary 8.15)

  Without unit types, the untyped checker is complete on reduction-free normalisable
  terms, since it succeeds whenever the term-first checker does. *)
Theorem ut_complete Γ l t t' T :
  unit_on = false →
  rfn Γ l t T →
  Γ ⊢< l > t ≡ t' : T →
  t ≅ t'.
Proof.
  intros hoff ht h. eapply (proj1 (ut_of_tm hoff)).
  eapply tm_complete_no_unit. all: eassumption.
Qed.

End Untyped.

End Make.
