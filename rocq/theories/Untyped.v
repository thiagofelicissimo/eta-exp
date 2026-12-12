(** * The untyped checker (Section 8.3, Definition 8.13, Figure 7)

  The untyped checker, its soundness (Section 8), and its completeness without unit types
  (Corollary 8.16), derived from that of the term-first checker (Theorem 8.15), and its
  incompleteness with unit types (Example 8.17). *)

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

  [ut t t'] and [ut_ne S S'] are the judgements [t ≈ t'] and [S ≈ne S']. A whne compared
  to an abstraction is η-expanded along the annotations of the abstraction, and a whne
  compared to a pair along the annotations of the pair. *)

Inductive ut : term → term → Prop :=
| ut_lam t t' i j A B m i' j' A' B' m' :
    t ↘w lam i j A B m →
    t' ↘w lam i' j' A' B' m' →
    ut m m' →
    ut t t'
| ut_lam_ne t t' i j A B m s' :
    t ↘w lam i j A B m →
    t' ↘w s' →
    whne s' →
    ut m (app i j (S ⋅ A) (up_ren S ⋅ B) (S ⋅ s') (var 0)) →
    ut t t'
| ut_ne_lam t t' s i' j' A' B' m' :
    t ↘w s →
    whne s →
    t' ↘w lam i' j' A' B' m' →
    ut (app i' j' (S ⋅ A') (up_ren S ⋅ B') (S ⋅ s) (var 0)) m' →
    ut t t'
| ut_pair t t' i j A B m1 m2 i' j' A' B' m1' m2' :
    t ↘w pair i j A B m1 m2 →
    t' ↘w pair i' j' A' B' m1' m2' →
    ut m1 m1' →
    ut m2 m2' →
    ut t t'
| ut_pair_ne t t' i j A B m1 m2 s' :
    t ↘w pair i j A B m1 m2 →
    t' ↘w s' →
    whne s' →
    ut m1 (pi1 i j A B s') →
    ut m2 (pi2 i j A B s') →
    ut t t'
| ut_ne_pair t t' s i' j' A' B' m1' m2' :
    t ↘w s →
    whne s →
    t' ↘w pair i' j' A' B' m1' m2' →
    ut (pi1 i' j' A' B' s) m1' →
    ut (pi2 i' j' A' B' s) m2' →
    ut t t'
| ut_star t t' k k' :
    unit_on = true →
    t ↘w star k →
    t' ↘w star k' →
    ut t t'
| ut_star_ne t t' k s' :
    unit_on = true →
    t ↘w star k →
    t' ↘w s' →
    whne s' →
    ut t t'
| ut_ne_star t t' s k' :
    unit_on = true →
    t ↘w s →
    whne s →
    t' ↘w star k' →
    ut t t'
| ut_zero t t' :
    t ↘w zero →
    t' ↘w zero →
    ut t t'
| ut_succ t t' m m' :
    t ↘w succ m →
    t' ↘w succ m' →
    ut m m' →
    ut t t'
| ut_sort t t' k :
    t ↘w Sort k →
    t' ↘w Sort k →
    ut t t'
| ut_unit_ty t t' k :
    t ↘w Unit k →
    t' ↘w Unit k →
    ut t t'
| ut_nat t t' :
    t ↘w Nat →
    t' ↘w Nat →
    ut t t'
| ut_pi_ty t t' i j A B A' B' :
    t ↘w Pi i j A B →
    t' ↘w Pi i j A' B' →
    ut A A' →
    ut B B' →
    ut t t'
| ut_sigma_ty t t' i j A B A' B' :
    t ↘w Sigma i j A B →
    t' ↘w Sigma i j A' B' →
    ut A A' →
    ut B B' →
    ut t t'
| ut_whne t t' s s' :
    t ↘w s →
    t' ↘w s' →
    whne s →
    whne s' →
    ut_ne s s' →
    ut t t'

with ut_ne : term → term → Prop :=
| ut_var x :
    ut_ne (var x) (var x)
| ut_app i j A B i' j' A' B' m m' q q' :
    ut_ne m m' →
    ut q q' →
    ut_ne (app i j A B m q) (app i' j' A' B' m' q')
| ut_pi1 i j A B i' j' A' B' m m' :
    ut_ne m m' →
    ut_ne (pi1 i j A B m) (pi1 i' j' A' B' m')
| ut_pi2 i j A B i' j' A' B' m m' :
    ut_ne m m' →
    ut_ne (pi2 i j A B m) (pi2 i' j' A' B' m')
| ut_rec l P P' m m' a a' b b' :
    ut_ne m m' →
    ut P P' →
    ut a a' →
    ut b b' →
    ut_ne (rec l P m a b) (rec l P' m' a' b').

Scheme ut_mut := Induction for ut Sort Prop
  with ut_ne_mut := Induction for ut_ne Sort Prop.
Combined Scheme ut_mutind from ut_mut, ut_ne_mut.

(** ** Inversion for whnes and renamings (Lemma 8.14) *)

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
  ut s s' →
  ut_ne s s'.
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
  (∀ t t', ut t t' → ∀ ρ t0 t0', (∀ x y, ρ x = ρ y → x = y) →
    t = ρ ⋅ t0 → t' = ρ ⋅ t0' → ut t0 t0') ∧
  (∀ s s', ut_ne s s' → ∀ ρ s0 s0', (∀ x y, ρ x = ρ y → x = y) →
    s = ρ ⋅ s0 → s' = ρ ⋅ s0' → ut_ne s0 s0').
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

(** ** The term-first checker and the untyped checker (Theorem 8.15)

  Without unit types, the untyped checker succeeds whenever the term-first checker does,
  by induction on the derivation of the latter. The rules correspond one to one, except
  for two whnes at a Π-type or a Σ-type, which the term-first checker η-expands: the
  untyped checker then succeeds on the expansions, hence, by inversion, on the whnes,
  using [ut_ren_inv] for the weakenings at Π-types. *)
Lemma ut_of_lz :
  unit_on = false →
  (∀ Ξ t t' L, Ξ ⊩ t ≈ t' : L → ut t t') ∧
  (∀ Ξ S S' L, Ξ ⊩ S ≈ne S' : L → ut_ne S S').
Proof.
  intros hoff. apply lz_mutind.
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
    match goal with h : ut (app _ _ _ _ _ _) (app _ _ _ _ _ _) |- _ =>
      apply ut_whne_inv in h ; [ | constructor ; apply whne_ren ; assumption .. ] ;
      inversion h ; subst
    end.
    eapply (proj2 ut_ren_inv). 1: eassumption. 2,3: reflexivity.
    intros x y e. injection e. auto.
  - (* whnes at Σ-types *)
    eapply ut_whne. 1-4: eassumption.
    match goal with h : ut (pi1 _ _ _ _ _) (pi1 _ _ _ _ _) |- _ =>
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

(** ** Soundness (Section 8) *)

Lemma ut_sound_gen :
  (∀ t t', ut t t' → ∀ Γ l T,
    Γ ⊢< l > t : T → Γ ⊢< l > t' : T → Γ ⊢< l > t ≡ t' : T) ∧
  (∀ S S', ut_ne S S' → ∀ Γ l T l' T',
    Γ ⊢< l > S : T → Γ ⊢< l' > S' : T' →
    l = l' ∧ Γ ⊢< lsucc l > T ≡ T' : Sort l ∧ Γ ⊢< l > S ≡ S' : T).
Proof.
  apply ut_mutind.
  - (* abstractions *)
    intros t t' i j A B m i' j' A' B' m' hw hw' h ih Γ l T ht ht'.
    destruct (lam_type _ _ _ _ _ _ _ _ (red_w_typing _ _ _ _ _ ht hw)) as (-> & A0 & B0 & hT).
    pose proof (red_w_ty_conv _ _ _ _ _ ht hT) as hTP.
    assert (htP : Γ ⊢< lmax i j > t : Pi i j A0 B0) by (eapply type_conv ; eassumption).
    assert (htP' : Γ ⊢< lmax i j > t' : Pi i j A0 B0) by (eapply type_conv ; eassumption).
    pose proof (ebody_whnf_lam _ _ _ _ _ _ _ _ _ _ _ htP hw) as hm.
    pose proof (ebody_whnf_lam _ _ _ _ _ _ _ _ _ _ _ htP' hw') as hm'.
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    apply eta_pi_ext. 1,2: assumption.
    eapply conv_trans. 1: exact hm.
    eapply conv_trans. 2: (apply conv_sym ; exact hm').
    eapply ih.
    + eapply validity_conv_right. exact hm.
    + eapply validity_conv_right. exact hm'.
  - (* abstraction and whne *)
    intros t t' i j A B m s' hw hw' hs' h ih Γ l T ht ht'.
    destruct (lam_type _ _ _ _ _ _ _ _ (red_w_typing _ _ _ _ _ ht hw)) as (-> & A0 & B0 & hT).
    pose proof (red_w_ty_conv _ _ _ _ _ ht hT) as hTP.
    assert (htP : Γ ⊢< lmax i j > t : Pi i j A0 B0) by (eapply type_conv ; eassumption).
    assert (htP' : Γ ⊢< lmax i j > t' : Pi i j A0 B0) by (eapply type_conv ; eassumption).
    destruct (lam_pi_inv _ _ _ _ _ _ _ _ _ _ (red_w_typing _ _ _ _ _ htP hw)) as (_ & _ & hAA & hBB & _).
    pose proof (ebody_whnf_lam _ _ _ _ _ _ _ _ _ _ _ htP hw) as hm.
    pose proof (red_w_nf_conv _ _ _ _ _ htP' hw') as hts'.
    pose proof (ebody_conv _ _ _ _ _ _ _ hts') as hs.
    pose proof (ebody_conv_annot _ _ _ _ _ _ _ _ _ hAA hBB
      (conv_refl _ _ _ _ (validity_conv_right _ _ _ _ _ hts'))) as he.
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    apply eta_pi_ext. 1,2: assumption.
    eapply conv_trans. 1: exact hm.
    eapply conv_trans. 2: (apply conv_sym ; exact hs).
    eapply conv_trans. 2: (apply conv_sym ; exact he).
    eapply ih.
    + eapply validity_conv_right. exact hm.
    + eapply validity_conv_right. exact he.
  - (* whne and abstraction *)
    intros t t' s i' j' A' B' m' hw hs hw' h ih Γ l T ht ht'.
    destruct (lam_type _ _ _ _ _ _ _ _ (red_w_typing _ _ _ _ _ ht' hw')) as (-> & A0 & B0 & hT).
    pose proof (red_w_ty_conv _ _ _ _ _ ht hT) as hTP.
    assert (htP : Γ ⊢< lmax i' j' > t : Pi i' j' A0 B0) by (eapply type_conv ; eassumption).
    assert (htP' : Γ ⊢< lmax i' j' > t' : Pi i' j' A0 B0) by (eapply type_conv ; eassumption).
    destruct (lam_pi_inv _ _ _ _ _ _ _ _ _ _ (red_w_typing _ _ _ _ _ htP' hw')) as (_ & _ & hAA & hBB & _).
    pose proof (ebody_whnf_lam _ _ _ _ _ _ _ _ _ _ _ htP' hw') as hm'.
    pose proof (red_w_nf_conv _ _ _ _ _ htP hw) as hts.
    pose proof (ebody_conv _ _ _ _ _ _ _ hts) as hs'.
    pose proof (ebody_conv_annot _ _ _ _ _ _ _ _ _ hAA hBB
      (conv_refl _ _ _ _ (validity_conv_right _ _ _ _ _ hts))) as he.
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    apply eta_pi_ext. 1,2: assumption.
    eapply conv_trans. 1: exact hs'.
    eapply conv_trans. 1: exact he.
    eapply conv_trans. 2: (apply conv_sym ; exact hm').
    eapply ih.
    + eapply validity_conv_right. exact he.
    + eapply validity_conv_right. exact hm'.
  - (* pairs *)
    intros t t' i j A B m1 m2 i' j' A' B' m1' m2' hw hw' h1 ih1 h2 ih2 Γ l T ht ht'.
    destruct (pair_type _ _ _ _ _ _ _ _ _ (red_w_typing _ _ _ _ _ ht hw)) as (-> & A0 & B0 & hT).
    pose proof (red_w_ty_conv _ _ _ _ _ ht hT) as hTS.
    assert (htS : Γ ⊢< lmax i j > t : Sigma i j A0 B0) by (eapply type_conv ; eassumption).
    assert (htS' : Γ ⊢< lmax i j > t' : Sigma i j A0 B0) by (eapply type_conv ; eassumption).
    destruct (pi1_whnf_pair _ _ _ _ _ _ _ _ _ _ _ _ htS hw) as (hm1 & hm2).
    destruct (pi1_whnf_pair _ _ _ _ _ _ _ _ _ _ _ _ htS' hw') as (hm1' & hm2').
    assert (e1 : Γ ⊢< i > m1 ≡ m1' : A0).
    { eapply ih1. all: eapply validity_conv_right ; eassumption. }
    assert (e11 : Γ ⊢< i > pi1 i j A0 B0 t ≡ pi1 i j A0 B0 t' : A0).
    { eapply conv_trans. 1: exact hm1. eapply conv_trans. 1: exact e1. apply conv_sym. exact hm1'. }
    destruct (sigma_ty_inv _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hTS)) as (_ & hA0 & hB0).
    assert (hBB : Γ ⊢< lsucc j > B0 <[ (pi1 i j A0 B0 t') .. ] ≡ B0 <[ (pi1 i j A0 B0 t) .. ] : Sort j).
    { eapply conv_subst1. 1: (apply conv_refl ; exact hB0). apply conv_sym. exact e11. }
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    apply eta_sigma_ext. 1-3: assumption.
    eapply conv_trans. 1: exact hm2.
    eapply conv_trans. 2: (apply conv_sym ; eapply conv_conv ; [ exact hm2' | exact hBB ]).
    eapply ih2.
    + eapply validity_conv_right. exact hm2.
    + eapply validity_conv_right. eapply conv_conv. 1: exact hm2'. exact hBB.
  - (* pair and whne *)
    intros t t' i j A B m1 m2 s' hw hw' hs' h1 ih1 h2 ih2 Γ l T ht ht'.
    destruct (pair_type _ _ _ _ _ _ _ _ _ (red_w_typing _ _ _ _ _ ht hw)) as (-> & A0 & B0 & hT).
    pose proof (red_w_ty_conv _ _ _ _ _ ht hT) as hTS.
    assert (htS : Γ ⊢< lmax i j > t : Sigma i j A0 B0) by (eapply type_conv ; eassumption).
    assert (htS' : Γ ⊢< lmax i j > t' : Sigma i j A0 B0) by (eapply type_conv ; eassumption).
    destruct (sigma_ty_inv _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hTS)) as (_ & hA0 & hB0).
    destruct (pair_sigma_inv _ _ _ _ _ _ _ _ _ _ _ (red_w_typing _ _ _ _ _ htS hw))
      as (_ & _ & hAA & hBB0 & _).
    destruct (pi1_whnf_pair _ _ _ _ _ _ _ _ _ _ _ _ htS hw) as (hm1 & hm2).
    pose proof (red_w_nf_conv _ _ _ _ _ htS' hw') as hts'.
    pose proof (pi1_conv _ _ _ _ _ _ _ _ _ hAA hBB0 hts') as hp1.
    pose proof (pi2_conv _ _ _ _ _ _ _ _ _ hAA hBB0 hts') as hp2.
    assert (e1 : Γ ⊢< i > m1 ≡ pi1 i j A B s' : A0).
    { eapply ih1. all: eapply validity_conv_right ; eassumption. }
    assert (e11 : Γ ⊢< i > pi1 i j A0 B0 t ≡ pi1 i j A0 B0 t' : A0).
    { eapply conv_trans. 1: exact hm1. eapply conv_trans. 1: exact e1. apply conv_sym. exact hp1. }
    assert (hBB : Γ ⊢< lsucc j > B0 <[ (pi1 i j A0 B0 t') .. ] ≡ B0 <[ (pi1 i j A0 B0 t) .. ] : Sort j).
    { eapply conv_subst1. 1: (apply conv_refl ; exact hB0). apply conv_sym. exact e11. }
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    apply eta_sigma_ext. 1-3: assumption.
    eapply conv_trans. 1: exact hm2.
    eapply conv_trans. 2: (apply conv_sym ; eapply conv_conv ; [ exact hp2 | exact hBB ]).
    eapply ih2.
    + eapply validity_conv_right. exact hm2.
    + eapply validity_conv_right. eapply conv_conv. 1: exact hp2. exact hBB.
  - (* whne and pair *)
    intros t t' s i' j' A' B' m1' m2' hw hs hw' h1 ih1 h2 ih2 Γ l T ht ht'.
    destruct (pair_type _ _ _ _ _ _ _ _ _ (red_w_typing _ _ _ _ _ ht' hw')) as (-> & A0 & B0 & hT).
    pose proof (red_w_ty_conv _ _ _ _ _ ht hT) as hTS.
    assert (htS : Γ ⊢< lmax i' j' > t : Sigma i' j' A0 B0) by (eapply type_conv ; eassumption).
    assert (htS' : Γ ⊢< lmax i' j' > t' : Sigma i' j' A0 B0) by (eapply type_conv ; eassumption).
    destruct (sigma_ty_inv _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hTS)) as (_ & hA0 & hB0).
    destruct (pair_sigma_inv _ _ _ _ _ _ _ _ _ _ _ (red_w_typing _ _ _ _ _ htS' hw'))
      as (_ & _ & hAA & hBB0 & _).
    destruct (pi1_whnf_pair _ _ _ _ _ _ _ _ _ _ _ _ htS' hw') as (hm1' & hm2').
    pose proof (red_w_nf_conv _ _ _ _ _ htS hw) as hts.
    pose proof (pi1_conv _ _ _ _ _ _ _ _ _ hAA hBB0 hts) as hp1.
    pose proof (pi2_conv _ _ _ _ _ _ _ _ _ hAA hBB0 hts) as hp2.
    assert (e1 : Γ ⊢< i' > pi1 i' j' A' B' s ≡ m1' : A0).
    { eapply ih1. all: eapply validity_conv_right ; eassumption. }
    assert (e11 : Γ ⊢< i' > pi1 i' j' A0 B0 t ≡ pi1 i' j' A0 B0 t' : A0).
    { eapply conv_trans. 1: exact hp1. eapply conv_trans. 1: exact e1. apply conv_sym. exact hm1'. }
    assert (hBB : Γ ⊢< lsucc j' > B0 <[ (pi1 i' j' A0 B0 t') .. ] ≡ B0 <[ (pi1 i' j' A0 B0 t) .. ] : Sort j').
    { eapply conv_subst1. 1: (apply conv_refl ; exact hB0). apply conv_sym. exact e11. }
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    apply eta_sigma_ext. 1-3: assumption.
    eapply conv_trans. 1: exact hp2.
    eapply conv_trans. 2: (apply conv_sym ; eapply conv_conv ; [ exact hm2' | exact hBB ]).
    eapply ih2.
    + eapply validity_conv_right. exact hp2.
    + eapply validity_conv_right. eapply conv_conv. 1: exact hm2'. exact hBB.
  - (* units *)
    intros t t' k k' hon hw hw' Γ l T ht ht'.
    eapply eta_unit_ext. 1,2: eassumption.
    apply star_type. eapply red_w_typing. 1: exact ht. exact hw.
  - (* unit and whne *)
    intros t t' k s' hon hw hw' hs' Γ l T ht ht'.
    eapply eta_unit_ext. 1,2: eassumption.
    apply star_type. eapply red_w_typing. 1: exact ht. exact hw.
  - (* whne and unit *)
    intros t t' s k' hon hw hs hw' Γ l T ht ht'.
    eapply eta_unit_ext. 1,2: eassumption.
    apply star_type. eapply red_w_typing. 1: exact ht'. exact hw'.
  - (* zero *)
    intros t t' hw hw' Γ l T ht ht'.
    eapply conv_trans. 1: (eapply red_w_nf_conv ; eassumption).
    apply conv_sym. eapply red_w_nf_conv. all: eassumption.
  - (* successor *)
    intros t t' m m' hw hw' h ih Γ l T ht ht'.
    pose proof (red_w_nf_conv _ _ _ _ _ ht hw) as htm.
    pose proof (red_w_nf_conv _ _ _ _ _ ht' hw') as htm'.
    pose proof (validity_conv_right _ _ _ _ _ htm) as hs. apply type_inv in hs. inversion hs. subst.
    pose proof (validity_conv_right _ _ _ _ _ htm') as hs'. apply type_inv in hs'. inversion hs'. subst.
    eapply conv_trans. 1: exact htm.
    eapply conv_trans. 2: (apply conv_sym ; exact htm').
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    constructor. eapply ih. all: assumption.
  - (* universe *)
    intros t t' k hw hw' Γ l T ht ht'.
    eapply conv_trans. 1: (eapply red_w_nf_conv ; eassumption).
    apply conv_sym. eapply red_w_nf_conv. all: eassumption.
  - (* unit type *)
    intros t t' k hw hw' Γ l T ht ht'.
    eapply conv_trans. 1: (eapply red_w_nf_conv ; eassumption).
    apply conv_sym. eapply red_w_nf_conv. all: eassumption.
  - (* natural numbers *)
    intros t t' hw hw' Γ l T ht ht'.
    eapply conv_trans. 1: (eapply red_w_nf_conv ; eassumption).
    apply conv_sym. eapply red_w_nf_conv. all: eassumption.
  - (* Π types *)
    intros t t' i j A B A' B' hw hw' hA ihA hB ihB Γ l T ht ht'.
    pose proof (red_w_nf_conv _ _ _ _ _ ht hw) as htP.
    pose proof (red_w_nf_conv _ _ _ _ _ ht' hw') as htP'.
    pose proof (validity_conv_right _ _ _ _ _ htP) as hP. apply type_inv in hP.
    inversion hP. subst. clear hP.
    pose proof (validity_conv_right _ _ _ _ _ htP') as hP'. apply type_inv in hP'.
    inversion hP'. subst. clear hP'.
    assert (hAA : Γ ⊢< lsucc i > A ≡ A' : Sort i) by (eapply ihA ; assumption).
    eapply conv_trans. 1: exact htP.
    eapply conv_trans. 2: (apply conv_sym ; exact htP').
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    apply conv_pi'. 1: assumption.
    eapply ihB. 1: assumption.
    eapply ty_conv_ext. 1: eassumption. apply conv_sym. assumption.
  - (* Σ types *)
    intros t t' i j A B A' B' hw hw' hA ihA hB ihB Γ l T ht ht'.
    pose proof (red_w_nf_conv _ _ _ _ _ ht hw) as htP.
    pose proof (red_w_nf_conv _ _ _ _ _ ht' hw') as htP'.
    pose proof (validity_conv_right _ _ _ _ _ htP) as hP. apply type_inv in hP.
    inversion hP. subst. clear hP.
    pose proof (validity_conv_right _ _ _ _ _ htP') as hP'. apply type_inv in hP'.
    inversion hP'. subst. clear hP'.
    assert (hAA : Γ ⊢< lsucc i > A ≡ A' : Sort i) by (eapply ihA ; assumption).
    eapply conv_trans. 1: exact htP.
    eapply conv_trans. 2: (apply conv_sym ; exact htP').
    eapply conv_conv. 2: (apply conv_sym ; eassumption).
    apply conv_sigma'. 1: assumption.
    eapply ihB. 1: assumption.
    eapply ty_conv_ext. 1: eassumption. apply conv_sym. assumption.
  - (* whnes *)
    intros t t' s s' hw hw' hs hs' h ih Γ l T ht ht'.
    pose proof (red_w_nf_conv _ _ _ _ _ ht hw) as hts.
    pose proof (red_w_nf_conv _ _ _ _ _ ht' hw') as hts'.
    destruct (ih Γ l T l T) as (_ & _ & hss').
    1,2: eapply validity_conv_right ; eassumption.
    eapply conv_trans. 1: exact hts.
    eapply conv_trans. 1: exact hss'.
    apply conv_sym. exact hts'.
  - (* variable *)
    intros x Γ l T l' T' hS hS'.
    pose proof hS as hS0. apply type_inv in hS0. inversion hS0. subst.
    pose proof hS' as hS0'. apply type_inv in hS0'. inversion hS0'. subst.
    match goal with
    | h : Γ ∋< _ > x : _, h' : Γ ∋< _ > x : _ |- _ => destruct (var_unique _ _ _ _ _ _ h h') as [<- <-]
    end.
    split. 1: reflexivity. split.
    + eapply conv_trans. 1: eassumption. apply conv_sym. eassumption.
    + apply conv_refl. assumption.
  - (* application *)
    intros i j A B i' j' A' B' m m' q q' hm ihm hq ihq Γ l T l' T' hS hS'.
    apply type_inv in hS. inversion hS. subst. clear hS.
    apply type_inv in hS'. inversion hS'. subst. clear hS'.
    destruct (ihm _ _ _ _ _ t_Wt t_Wt0) as (_ & hPP & hmm').
    destruct (pi_inj _ _ _ _ _ _ _ _ _ _ hPP) as (<- & <- & hAA' & hBB').
    assert (hqq : Γ ⊢< i > q ≡ q' : A).
    { eapply ihq. 1: assumption. eapply type_conv. 1: eassumption. apply conv_sym. assumption. }
    split. 1: reflexivity. split.
    + eapply conv_trans. 1: eassumption.
      eapply conv_trans. 2: (apply conv_sym ; eassumption).
      eapply conv_subst1. 1: exact hBB'. exact hqq.
    + eapply conv_conv. 2: (apply conv_sym ; eassumption).
      eapply conv_app. all: eassumption.
  - (* first projection *)
    intros i j A B i' j' A' B' m m' hm ihm Γ l T l' T' hS hS'.
    apply type_inv in hS. inversion hS. subst. clear hS.
    apply type_inv in hS'. inversion hS'. subst. clear hS'.
    destruct (ihm _ _ _ _ _ t_Wt t_Wt0) as (_ & hPP & hmm').
    destruct (sigma_inj _ _ _ _ _ _ _ _ _ _ hPP) as (<- & <- & hAA' & hBB').
    split. 1: reflexivity. split.
    + eapply conv_trans. 1: eassumption.
      eapply conv_trans. 1: exact hAA'. apply conv_sym. assumption.
    + eapply conv_conv. 2: (apply conv_sym ; eassumption).
      eapply conv_pi1. all: eassumption.
  - (* second projection *)
    intros i j A B i' j' A' B' m m' hm ihm Γ l T l' T' hS hS'.
    apply type_inv in hS. inversion hS. subst. clear hS.
    apply type_inv in hS'. inversion hS'. subst. clear hS'.
    destruct (ihm _ _ _ _ _ t_Wt t_Wt0) as (_ & hPP & hmm').
    destruct (sigma_inj _ _ _ _ _ _ _ _ _ _ hPP) as (<- & <- & hAA' & hBB').
    split. 1: reflexivity. split.
    + eapply conv_trans. 1: eassumption.
      eapply conv_trans. 2: (apply conv_sym ; eassumption).
      eapply conv_subst1. 1: exact hBB'. apply pi1_conv. 1,2: assumption. exact hmm'.
    + eapply conv_conv. 2: (apply conv_sym ; eassumption).
      eapply conv_pi2. all: eassumption.
  - (* recursor *)
    intros k P P' m m' a a' b b' hm ihm hP ihP ha iha hb ihb Γ l T l' T' hS hS'.
    apply type_inv in hS. inversion hS. subst. clear hS.
    apply type_inv in hS'. inversion hS'. subst. clear hS'.
    destruct (ihm _ _ _ _ _ t_Wt t_Wt0) as (_ & _ & hmm').
    assert (hΓ : ⊢ Γ) by (eapply validity_ty_ctx ; eassumption).
    pose proof (ihP _ _ _ P_Wt P_Wt0) as hPP.
    split. 1: reflexivity. split.
    + eapply conv_trans. 1: eassumption.
      eapply conv_trans. 2: (apply conv_sym ; eassumption).
      eapply conv_subst1. 1: exact hPP. exact hmm'.
    + eapply conv_conv. 2: (apply conv_sym ; eassumption).
      econstructor. 1-3: assumption.
      * eapply iha. 1: assumption.
        eapply type_conv. 1: eassumption.
        eapply conv_subst1. 1: (apply conv_sym ; eassumption). apply conv_refl. constructor. assumption.
      * eapply ihb. 1: assumption.
        eapply ty_conv_ext. 2: (apply conv_sym ; exact hPP).
        eapply type_conv. 1: exact b_Wt0. apply conv_psucc. apply conv_sym. assumption.
Qed.

(** Soundness of the untyped checker (Section 8) *)
Theorem ut_sound Γ l t t' T :
  Γ ⊢< l > t : T →
  Γ ⊢< l > t' : T →
  ut t t' →
  Γ ⊢< l > t ≡ t' : T.
Proof.
  intros ht ht' h. eapply (proj1 ut_sound_gen). all: eassumption.
Qed.

(** ** Completeness without unit types (Corollary 8.16)

  Without unit types, the untyped checker is complete on reduction-free normalisable
  terms, since it succeeds whenever the term-first checker does. *)
Theorem ut_complete Γ l t t' T :
  unit_on = false →
  rfn Γ l t T →
  Γ ⊢< l > t ≡ t' : T →
  ut t t'.
Proof.
  intros hoff ht h. eapply (proj1 (ut_of_lz hoff)).
  eapply lz_complete_no_unit. all: eassumption.
Qed.

End Untyped.

(** ** Incompleteness with unit types (Example 8.17)

  In the context [x : ℕ → 𝟏₀], the whnes [x 0] and [x 1] are convertible, by the
  η-rule for the unit type, but not related by whne comparison, since [0] and [1] are
  not convertible. *)

Definition nat_to_unit : term := Pi lzero lzero Nat (Unit lzero).

Definition ctx_unit : ctx := ∙ ,, (lmax lzero lzero , nat_to_unit).

Definition x_app (n : term) : term := app lzero lzero Nat (Unit lzero) (var 0) n.

Section Counterexample.

Context (hon : unit_on = true).

Lemma ctx_unit_wf : ⊢ ctx_unit.
Proof.
  constructor. 1: constructor.
  unfold nat_to_unit. constructor.
  - constructor. constructor.
  - constructor. 1: exact hon. constructor. 1: constructor. constructor. constructor.
Qed.

Lemma x_app_typing n :
  ctx_unit ⊢< lzero > n : Nat →
  ctx_unit ⊢< lzero > x_app n : Unit lzero.
Proof.
  intros hn.
  pose proof ctx_unit_wf as hΓ.
  assert (hN : ctx_unit ⊢< lsucc lzero > Nat : Sort lzero) by (constructor ; assumption).
  assert (hU : ctx_unit ,, (lzero , Nat) ⊢< lsucc lzero > Unit lzero : Sort lzero).
  { constructor. 1: exact hon. constructor. 1: assumption. assumption. }
  eapply meta_conv.
  - unfold x_app. econstructor. 1,2,4: eassumption.
    eapply meta_conv.
    + constructor. 1: assumption. constructor.
    + reflexivity.
  - reflexivity.
Qed.

Lemma x_app_conv :
  ctx_unit ⊢< lzero > x_app zero ≡ x_app (succ zero) : Unit lzero.
Proof.
  pose proof ctx_unit_wf as hΓ.
  assert (h0 : ctx_unit ⊢< lzero > zero : Nat) by (constructor ; assumption).
  assert (h1 : ctx_unit ⊢< lzero > succ zero : Nat) by (constructor ; assumption).
  eapply conv_trans.
  - apply conv_eta_unit. 1: exact hon. apply x_app_typing. assumption.
  - apply conv_sym. apply conv_eta_unit. 1: exact hon. apply x_app_typing. assumption.
Qed.

Context `{HI : Injectivity}.

Lemma x_app_not_whne_cmp :
  ¬ ctx_unit ⊢ x_app zero ∼ne x_app (succ zero).
Proof.
  intros h. unfold x_app in h. inversion h. subst.
  pose proof ctx_unit_wf as hΓ.
  assert (hz : ctx_unit ⊢nf< lzero > zero : Nat) by (constructor ; assumption).
  assert (hs : ctx_unit ⊢nf< lzero > succ zero : Nat) by (constructor ; assumption).
  match goal with
  | hu : _ ⊢< _ > zero ≡ succ zero : _ |- _ => pose proof (long_unique _ _ _ _ _ hz hs hu) as e
  end.
  cbn in e. discriminate.
Qed.

End Counterexample.

End Make.
