(** * The untyped checker (Section 8.3, Figure 7)

  The untyped checker, its soundness (Section 8), and its completeness without unit types
  (Section 8.3), as for the algorithm (Theorem 4.7). *)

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

(** ** Inversion for whnes and renamings *)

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

Section Untyped.

Context `{HI : Injectivity}.

(** ** Auxiliary lemmas *)

Lemma ebody_conv_annot Γ i j A B A' B' t u :
  Γ ⊢< lsucc i > A ≡ A' : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
  Γ ⊢< lmax i j > t ≡ u : Pi i j A B →
  Γ ,, (i , A) ⊢< j > ebody i j A B t ≡ ebody i j A' B' u : B.
Proof.
  intros hAA hBB h.
  assert (hPP : Γ ⊢< lsucc (lmax i j) > Pi i j A B ≡ Pi i j A' B' : Sort (lmax i j))
    by (apply conv_pi' ; assumption).
  assert (hA : Γ ⊢< lsucc i > A : Sort i) by (eapply validity_conv_left ; eassumption).
  pose proof (conv_weak _ _ _ _ _ i A hPP hA) as hPPw. cbn in hPPw.
  destruct (pi_inj _ _ _ _ _ _ _ _ _ _ hPPw) as (_ & _ & hAAw & hBBw).
  pose proof (conv_weak _ _ _ _ _ i A h hA) as hw. cbn in hw.
  pose proof (validity_conv_left _ _ _ _ _ hAAw) as hAw.
  unfold ebody. eapply meta_conv_conv.
  1: eapply conv_app.
  - exact hAw.
  - exact hAAw.
  - exact hBBw.
  - exact hw.
  - apply conv_refl. econstructor. 1: (eapply validity_ty_ctx ; exact hAw). constructor.
  - apply ren_up_subst_var0.
Qed.

Lemma pi2_conv Γ i j A B A' B' t u :
  Γ ⊢< lsucc i > A ≡ A' : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B' : Sort j →
  Γ ⊢< lmax i j > t ≡ u : Sigma i j A B →
  Γ ⊢< j > pi2 i j A B t ≡ pi2 i j A' B' u : B <[ (pi1 i j A B t) .. ].
Proof.
  intros. econstructor. 2-4: eassumption. eapply validity_conv_left. eassumption.
Qed.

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

(** ** Completeness without unit types (Section 8.3)

  As for the completeness of the algorithm (Theorem 4.7), by induction on the size of a
  long normal form [u] of the terms compared. Without unit types, these terms are weak
  head normalising (Theorem 8.3). *)

(** Statement (P) of the proof, for the untyped checker. *)
Definition ut_compl u := ∀ Γ l T t t',
  Γ ⊢nf< l > u : T →
  Γ ⊢< l > t ≡ u : T →
  Γ ⊢< l > t' ≡ u : T →
  ut t t'.

Section Completeness.

Context (hoff : unit_on = false).

(** Statement (Q) of the proof, for the untyped checker, assuming (P) for smaller
  terms. *)
Lemma ut_complete_ne :
  ∀ Γ l n T, Γ ⊢ne< l > n : T →
  (∀ u, size u < size n → ut_compl u) →
  ∀ m m', Γ ⊢ m ∼ne n → Γ ⊢ m' ∼ne n → ut_ne m m'.
Proof.
  induction 1 as [ Γ x l A hΓ hx | Γ i j A0 B0 n1 v1 hA0 hB0 hn1 ihn hv1
    | Γ i j A0 B0 n1 hA0 hB0 hn1 ihn | Γ i j A0 B0 n1 hA0 hB0 hn1 ihn
    | Γ k P0 n1 v1 v2 hP0 hn1 ihn hv1 hv2 | Γ l n T T' hn ihn hTT' ].
  all: intros hsz m m' hmn hmn'.
  - (* variable *)
    inversion hmn. inversion hmn'. subst. constructor.
  - (* application *)
    inversion hmn as [| ? ? Am Bm m1 q ? ? ? ? cAm cBm cm1 cq | | | ]. subst.
    inversion hmn' as [| ? ? Am' Bm' m1' q' ? ? ? ? cAm' cBm' cm1' cq' | | | ]. subst.
    constructor.
    + exact (ihn (λ u hu, hsz u ltac:(cbn ; lia)) m1 m1' cm1 cm1').
    + eapply (hsz v1 ltac:(cbn ; lia)). 1: exact hv1.
      * eapply conv_conv. 1: exact cq. exact cAm.
      * eapply conv_conv. 1: exact cq'. exact cAm'.
  - (* first projection *)
    inversion hmn as [| | ? ? Am Bm m1 ? ? ? cAm cBm cm1 | | ]. subst.
    inversion hmn' as [| | ? ? Am' Bm' m1' ? ? ? cAm' cBm' cm1' | | ]. subst.
    constructor. exact (ihn (λ u hu, hsz u ltac:(cbn ; lia)) m1 m1' cm1 cm1').
  - (* second projection *)
    inversion hmn as [| | | ? ? Am Bm m1 ? ? ? cAm cBm cm1 | ]. subst.
    inversion hmn' as [| | | ? ? Am' Bm' m1' ? ? ? cAm' cBm' cm1' | ]. subst.
    constructor. exact (ihn (λ u hu, hsz u ltac:(cbn ; lia)) m1 m1' cm1 cm1').
  - (* recursor *)
    inversion hmn as [| | | | ? Pm m1 a b ? ? ? ? cPm cm1 cav cbv]. subst.
    inversion hmn' as [| | | | ? Pm' m1' a' b' ? ? ? ? cPm' cm1' cav' cbv']. subst.
    assert (hΓ : ⊢ Γ) by (eapply validity_ty_ctx ; eapply ne_typing ; exact hn1).
    constructor.
    + exact (ihn (λ u hu, hsz u ltac:(cbn ; lia)) m1 m1' cm1 cm1').
    + eapply (hsz P0 ltac:(cbn ; lia)). 1: exact hP0. 1: exact cPm. exact cPm'.
    + eapply (hsz v1 ltac:(cbn ; lia)). 1: exact hv1.
      * eapply conv_conv. 1: exact cav.
        eapply conv_subst1. 1: exact cPm. apply conv_refl. constructor. assumption.
      * eapply conv_conv. 1: exact cav'.
        eapply conv_subst1. 1: exact cPm'. apply conv_refl. constructor. assumption.
    + eapply (hsz v2 ltac:(cbn ; lia)). 1: exact hv2.
      * eapply conv_conv_ext. 2: exact cPm.
        eapply conv_conv. 1: exact cbv. apply conv_psucc. exact cPm.
      * eapply conv_conv_ext. 2: exact cPm'.
        eapply conv_conv. 1: exact cbv'. apply conv_psucc. exact cPm'.
  - (* conversion *)
    exact (ihn hsz m m' hmn hmn').
Qed.

(** Statement (P) of the proof, by induction on the size of [u]. *)
Lemma ut_complete_gen u : ut_compl u.
Proof.
  induction u as [u ih] using (well_founded_ind (well_founded_ltof _ size)).
  unfold ltof in ih.
  intros Γ l T t t' hu ht ht'.
  pose proof hu as hinv. apply nf_inv in hinv.
  inversion hinv as [ k ? hΓ el hT | i j A0 B0 ? hA0 hB0 el hT | i j A0 B0 ? hA0 hB0 el hT
    | k ? hΓ el hT | ? hΓ el hT | k ? hΓ el hT | ? hΓ el hT | v0 ? hv0 el hT
    | i j A0 B0 v0 ? hA0 hB0 hv0 el hT | i j A0 B0 a b ? hA0 hB0 ha hb el hT | ? T0 ? hn hT0 hT ].
  all: subst.
  - (* universe *)
    apply ut_sort with (k := k).
    + eapply whnf_sort. eapply conv_conv. 1: exact ht. exact hT.
    + eapply whnf_sort. eapply conv_conv. 1: exact ht'. exact hT.
  - (* Π *)
    destruct (whnf_pi _ _ _ _ _ _ _ (conv_conv _ _ _ _ _ _ ht hT)) as (A & B & htw & hAA & hBB).
    destruct (whnf_pi _ _ _ _ _ _ _ (conv_conv _ _ _ _ _ _ ht' hT)) as (A' & B' & htw' & hAA' & hBB').
    eapply ut_pi_ty. 1: exact htw. 1: exact htw'.
    + eapply (ih A0 ltac:(cbn ; lia)). 1: exact hA0. 1: exact hAA. exact hAA'.
    + eapply (ih B0 ltac:(cbn ; lia)).
      * eapply nf_conv_ctx. 1: exact hB0. apply ctx_conv_ext. apply conv_sym. exact hAA.
      * exact hBB.
      * eapply conv_conv_ext. 1: exact hBB'. eapply conv_trans. 1: exact hAA'. apply conv_sym. exact hAA.
  - (* Σ *)
    destruct (whnf_sigma _ _ _ _ _ _ _ (conv_conv _ _ _ _ _ _ ht hT)) as (A & B & htw & hAA & hBB).
    destruct (whnf_sigma _ _ _ _ _ _ _ (conv_conv _ _ _ _ _ _ ht' hT)) as (A' & B' & htw' & hAA' & hBB').
    eapply ut_sigma_ty. 1: exact htw. 1: exact htw'.
    + eapply (ih A0 ltac:(cbn ; lia)). 1: exact hA0. 1: exact hAA. exact hAA'.
    + eapply (ih B0 ltac:(cbn ; lia)).
      * eapply nf_conv_ctx. 1: exact hB0. apply ctx_conv_ext. apply conv_sym. exact hAA.
      * exact hBB.
      * eapply conv_conv_ext. 1: exact hBB'. eapply conv_trans. 1: exact hAA'. apply conv_sym. exact hAA.
  - (* unit type *)
    apply ut_unit_ty with (k := k).
    + eapply whnf_unit. eapply conv_conv. 1: exact ht. exact hT.
    + eapply whnf_unit. eapply conv_conv. 1: exact ht'. exact hT.
  - (* natural numbers *)
    apply ut_nat.
    + eapply whnf_nat. eapply conv_conv. 1: exact ht. exact hT.
    + eapply whnf_nat. eapply conv_conv. 1: exact ht'. exact hT.
  - (* unit: impossible without unit types *)
    pose proof (unit_on_unit _ _ _ _ (validity_conv_right _ _ _ _ _ hT)) as hon.
    congruence.
  - (* zero *)
    apply ut_zero.
    + eapply zero_whnf. eapply conv_conv. 1: exact ht. exact hT.
    + eapply zero_whnf. eapply conv_conv. 1: exact ht'. exact hT.
  - (* successor *)
    destruct (succ_whnf Γ t v0) as (s & hts & hs). 1: (eapply conv_conv ; [ exact ht | exact hT ]).
    destruct (succ_whnf Γ t' v0) as (s' & hts' & hs'). 1: (eapply conv_conv ; [ exact ht' | exact hT ]).
    eapply ut_succ. 1: exact hts. 1: exact hts'.
    eapply (ih v0 ltac:(cbn ; lia)). 1: exact hv0. 1: exact hs. exact hs'.
  - (* λ *)
    destruct (whnf_pi Γ (lmax i j) T i j A0 B0 hT) as (A & B & hTw & hAA & hBB).
    assert (hTP : Γ ⊢< lsucc (lmax i j) > T ≡ Pi i j A B : Sort (lmax i j)).
    { eapply red_w_nf_conv. 2: exact hTw. eapply validity_conv_left. exact hT. }
    assert (hv : Γ ,, (i , A) ⊢nf< j > v0 : B).
    { eapply nf_conv. 2: (apply conv_sym ; exact hBB).
      eapply nf_conv_ctx. 1: exact hv0. apply ctx_conv_ext. apply conv_sym. exact hAA. }
    (* the whnfs of the terms convertible to [u] *)
    assert (hcase : ∀ x, Γ ⊢< lmax i j > x ≡ lam i j A0 B0 v0 : T →
      (∃ A1 B1 m, x ↘w lam i j A1 B1 m ∧ Γ ,, (i , A) ⊢< j > m ≡ v0 : B ∧
        Γ ⊢< lsucc i > A ≡ A1 : Sort i ∧ Γ ,, (i , A) ⊢< lsucc j > B ≡ B1 : Sort j) ∨
      (∃ s, x ↘w s ∧ whne s ∧ Γ ⊢< lmax i j > s : Pi i j A B ∧
        Γ ,, (i , A) ⊢< j > ebody i j A B s ≡ v0 : B)).
    { intros x hx.
      assert (hxP : Γ ⊢< lmax i j > x ≡ lam i j A0 B0 v0 : Pi i j A B) by (eapply conv_conv ; eassumption).
      pose proof (ebody_conv _ _ _ _ _ _ _ hxP) as hb.
      assert (he : Γ ,, (i , A) ⊢< j > ebody i j A B x ≡ v0 : B).
      { eapply conv_trans. 1: exact hb. eapply red_w_conv.
        - eapply validity_conv_right. exact hb.
        - apply ebody_lam. }
      destruct (whn_no_unit _ _ _ _ hoff (ex_intro _ _ (conj hu hx))) as (w & hw).
      assert (hxw : Γ ⊢< lmax i j > x ≡ w : Pi i j A B).
      { eapply red_w_nf_conv. 2: exact hw. eapply validity_conv_left. exact hxP. }
      destruct (whnf_pi_cases _ _ _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hxw)
        (conv_refl _ _ _ _ (validity_conv_right _ _ _ _ _ hTP)) (proj2 hw))
        as [(i1 & j1 & A1 & B1 & m & ->) | hs].
      - left.
        destruct (lam_pi_inv _ _ _ _ _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hxw))
          as (<- & <- & hA1 & hB1 & _).
        exists A1, B1, m. split. 1: exact hw. split. 2: split. 2,3: assumption.
        eapply conv_trans. 2: exact he. apply conv_sym.
        eapply ebody_whnf_lam. 1: (eapply validity_conv_left ; exact hxP). exact hw.
      - right. exists w. split. 1: exact hw. split. 1: exact hs. split.
        + eapply validity_conv_right. exact hxw.
        + eapply conv_trans. 2: exact he. apply ebody_conv. apply conv_sym. exact hxw. }
    destruct (hcase t ht) as [(A1 & B1 & m & hw & hm & hA1 & hB1) | (s & hw & hs & hsP & hm)].
    all: destruct (hcase t' ht') as [(A1' & B1' & m' & hw' & hm' & hA1' & hB1') | (s' & hw' & hs' & hs'P & hm')].
    + eapply ut_lam. 1: exact hw. 1: exact hw'.
      eapply (ih v0 ltac:(cbn ; lia)). 1: exact hv. 1: exact hm. exact hm'.
    + eapply ut_lam_ne. 1: exact hw. 1: exact hw'. 1: exact hs'.
      eapply (ih v0 ltac:(cbn ; lia)). 1: exact hv. 1: exact hm.
      eapply conv_trans. 2: exact hm'. apply conv_sym.
      apply ebody_conv_annot. 1,2: assumption. apply conv_refl. exact hs'P.
    + eapply ut_ne_lam. 1: exact hw. 1: exact hs. 1: exact hw'.
      eapply (ih v0 ltac:(cbn ; lia)). 1: exact hv. 2: exact hm'.
      eapply conv_trans. 2: exact hm. apply conv_sym.
      apply ebody_conv_annot. 1,2: assumption. apply conv_refl. exact hsP.
    + (* two whnes: by the induction hypothesis on their η-expansions *)
      eapply ut_whne. 1: exact hw. 1: exact hw'. 1: exact hs. 1: exact hs'.
      assert (h : ut (ebody i j A B s) (ebody i j A B s')).
      { eapply (ih v0 ltac:(cbn ; lia)). 1: exact hv. 1: exact hm. exact hm'. }
      apply ut_whne_inv in h. 2,3: (constructor ; apply whne_ren ; assumption).
      inversion h. subst.
      eapply (proj2 ut_ren_inv). 1: eassumption. 2,3: reflexivity.
      intros x y e. injection e. auto.
  - (* pair *)
    destruct (whnf_sigma Γ (lmax i j) T i j A0 B0 hT) as (A & B & hTw & hAA & hBB).
    assert (hTS : Γ ⊢< lsucc (lmax i j) > T ≡ Sigma i j A B : Sort (lmax i j)).
    { eapply red_w_nf_conv. 2: exact hTw. eapply validity_conv_left. exact hT. }
    destruct (sigma_ty_inv _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hTS)) as (_ & hA & hB).
    pose (p := pair i j A0 B0 a b).
    assert (hp1 : ∀ x, Γ ⊢< lmax i j > x ≡ p : Sigma i j A B → Γ ⊢< i > pi1 i j A B x ≡ a : A).
    { intros x hx. eapply conv_trans.
      1: (econstructor ; [ exact hA | apply conv_refl ; exact hA | apply conv_refl ; exact hB | exact hx ]).
      eapply red_w_conv. 2: constructor.
      eapply validity_conv_right.
      econstructor ; [ exact hA | apply conv_refl ; exact hA | apply conv_refl ; exact hB | exact hx ]. }
    assert (hp2 : ∀ x, Γ ⊢< lmax i j > x ≡ p : Sigma i j A B →
      Γ ⊢< j > pi2 i j A B x ≡ b : B <[ (pi1 i j A B x) .. ]).
    { intros x hx. eapply conv_trans.
      1: (econstructor ; [ exact hA | apply conv_refl ; exact hA | apply conv_refl ; exact hB | exact hx ]).
      eapply red_w_conv. 2: constructor.
      eapply validity_conv_right.
      econstructor ; [ exact hA | apply conv_refl ; exact hA | apply conv_refl ; exact hB | exact hx ]. }
    assert (hB2 : ∀ x y, Γ ⊢< lmax i j > x ≡ y : Sigma i j A B →
      Γ ⊢< lsucc j > B <[ (pi1 i j A B x) .. ] ≡ B <[ (pi1 i j A B y) .. ] : Sort j).
    { intros x y hxy. eapply conv_subst1. 1: (apply conv_refl ; exact hB).
      apply pi1_conv. 1,2: apply conv_refl ; assumption. assumption. }
    assert (hp2' : ∀ x y, Γ ⊢< lmax i j > x ≡ p : Sigma i j A B →
      Γ ⊢< lmax i j > y ≡ p : Sigma i j A B →
      Γ ⊢< j > pi2 i j A B x ≡ b : B <[ (pi1 i j A B y) .. ]).
    { intros x y hx hy. eapply conv_conv. 1: exact (hp2 x hx).
      apply hB2. eapply conv_trans. 1: exact hx. apply conv_sym. exact hy. }
    assert (hv1 : Γ ⊢nf< i > a : A) by (eapply nf_conv ; [ exact ha | apply conv_sym ; exact hAA ]).
    assert (hv2 : ∀ y, Γ ⊢< lmax i j > y ≡ p : Sigma i j A B → Γ ⊢nf< j > b : B <[ (pi1 i j A B y) .. ]).
    { intros y hy. eapply nf_conv. 1: exact hb. apply conv_sym.
      eapply conv_subst1. 1: exact hBB. apply hp1. exact hy. }
    (* projections of a whne along other annotations *)
    assert (hann : ∀ s A1 B1, Γ ⊢< lsucc i > A ≡ A1 : Sort i → Γ ,, (i , A) ⊢< lsucc j > B ≡ B1 : Sort j →
      Γ ⊢< lmax i j > s ≡ p : Sigma i j A B →
      Γ ⊢< i > pi1 i j A1 B1 s ≡ a : A ∧
      ∀ y, Γ ⊢< lmax i j > y ≡ p : Sigma i j A B → Γ ⊢< j > pi2 i j A1 B1 s ≡ b : B <[ (pi1 i j A B y) .. ]).
    { intros s A1 B1 hA1 hB1 hs. split.
      - eapply conv_trans. 2: exact (hp1 s hs). apply conv_sym.
        apply pi1_conv. 1,2: assumption. apply conv_refl. eapply validity_conv_left. exact hs.
      - intros y hy. eapply conv_trans. 2: exact (hp2' s y hs hy). apply conv_sym.
        eapply conv_conv.
        + apply pi2_conv. 1,2: eassumption. apply conv_refl. eapply validity_conv_left. exact hs.
        + apply hB2. eapply conv_trans. 1: exact hs. apply conv_sym. exact hy. }
    (* the whnfs of the terms convertible to [u] *)
    assert (hcase : ∀ x, Γ ⊢< lmax i j > x ≡ p : T →
      (∃ A1 B1 m1 m2, x ↘w pair i j A1 B1 m1 m2 ∧ Γ ⊢< i > m1 ≡ a : A ∧
        (∀ y, Γ ⊢< lmax i j > y ≡ p : Sigma i j A B → Γ ⊢< j > m2 ≡ b : B <[ (pi1 i j A B y) .. ]) ∧
        Γ ⊢< lsucc i > A ≡ A1 : Sort i ∧ Γ ,, (i , A) ⊢< lsucc j > B ≡ B1 : Sort j) ∨
      (∃ s, x ↘w s ∧ whne s ∧ Γ ⊢< lmax i j > s ≡ p : Sigma i j A B)).
    { intros x hx.
      assert (hxS : Γ ⊢< lmax i j > x ≡ p : Sigma i j A B) by (eapply conv_conv ; eassumption).
      destruct (whn_no_unit _ _ _ _ hoff (ex_intro _ _ (conj hu hx))) as (w & hw).
      assert (hxw : Γ ⊢< lmax i j > x ≡ w : Sigma i j A B).
      { eapply red_w_nf_conv. 2: exact hw. eapply validity_conv_left. exact hxS. }
      destruct (whnf_sigma_cases _ _ _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hxw)
        (conv_refl _ _ _ _ (validity_conv_right _ _ _ _ _ hTS)) (proj2 hw))
        as [(i1 & j1 & A1 & B1 & m1 & m2 & ->) | hs].
      - left.
        destruct (pair_sigma_inv _ _ _ _ _ _ _ _ _ _ _ (validity_conv_right _ _ _ _ _ hxw))
          as (<- & <- & hA1 & hB1 & _).
        destruct (pi1_whnf_pair _ _ _ _ _ _ _ _ _ _ _ _ (validity_conv_left _ _ _ _ _ hxS) hw) as (hm1 & hm2).
        exists A1, B1, m1, m2. split. 1: exact hw. split. 2: split. 3: split. 3,4: assumption.
        + eapply conv_trans. 1: (apply conv_sym ; exact hm1). apply hp1. exact hxS.
        + intros y hy. eapply conv_trans. 2: exact (hp2' x y hxS hy). apply conv_sym.
          eapply conv_conv. 1: exact hm2. apply hB2.
          eapply conv_trans. 1: exact hxS. apply conv_sym. exact hy.
      - right. exists w. split. 1: exact hw. split. 1: exact hs.
        eapply conv_trans. 2: exact hxS. apply conv_sym. exact hxw. }
    assert (htS : Γ ⊢< lmax i j > t ≡ p : Sigma i j A B) by (eapply conv_conv ; eassumption).
    destruct (hcase t ht) as [(A1 & B1 & m1 & m2 & hw & hm1 & hm2 & hA1 & hB1) | (s & hw & hs & hsp)].
    all: destruct (hcase t' ht')
      as [(A1' & B1' & m1' & m2' & hw' & hm1' & hm2' & hA1' & hB1') | (s' & hw' & hs' & hs'p)].
    + eapply ut_pair. 1: exact hw. 1: exact hw'.
      * eapply (ih a ltac:(cbn ; lia)). 1: exact hv1. 1: exact hm1. exact hm1'.
      * eapply (ih b ltac:(cbn ; lia)). 1: exact (hv2 t htS). 1: exact (hm2 t htS). exact (hm2' t htS).
    + destruct (hann s' A1 B1 hA1 hB1 hs'p) as (hn1 & hn2).
      eapply ut_pair_ne. 1: exact hw. 1: exact hw'. 1: exact hs'.
      * eapply (ih a ltac:(cbn ; lia)). 1: exact hv1. 1: exact hm1. exact hn1.
      * eapply (ih b ltac:(cbn ; lia)). 1: exact (hv2 t htS). 1: exact (hm2 t htS). exact (hn2 t htS).
    + destruct (hann s A1' B1' hA1' hB1' hsp) as (hn1 & hn2).
      eapply ut_ne_pair. 1: exact hw. 1: exact hs. 1: exact hw'.
      * eapply (ih a ltac:(cbn ; lia)). 1: exact hv1. 1: exact hn1. exact hm1'.
      * eapply (ih b ltac:(cbn ; lia)). 1: exact (hv2 t htS). 1: exact (hn2 t htS). exact (hm2' t htS).
    + (* two whnes: by the induction hypothesis on their first projections *)
      eapply ut_whne. 1: exact hw. 1: exact hw'. 1: exact hs. 1: exact hs'.
      assert (h : ut (pi1 i j A B s) (pi1 i j A B s')).
      { eapply (ih a ltac:(cbn ; lia)). 1: exact hv1. 1: (apply hp1 ; exact hsp). apply hp1. exact hs'p. }
      apply ut_whne_inv in h. 2,3: (constructor ; assumption).
      inversion h. subst. assumption.
  - (* neutral *)
    pose proof (ne_whne _ _ _ _ hn) as hsn0.
    pose proof (pos_or_whne_nonneg _ _ _ _ hT hT0) as hnn.
    destruct (whne_whnf _ _ _ _ _ hnn ht hsn0) as (s & hts & hsn).
    destruct (whne_whnf _ _ _ _ _ hnn ht' hsn0) as (s' & hts' & hs'n).
    pose proof (proj2 (head_cmp_whne _ _ _ hsn) hsn0) as hs.
    pose proof (proj2 (head_cmp_whne _ _ _ hs'n) hsn0) as hs'.
    eapply ut_whne. 1: exact hts. 1: exact hts'. 1: exact hs. 1: exact hs'.
    eapply ut_complete_ne. 1: exact hn. 1: exact ih.
    + exact (head_cmp_whne_cmp _ _ _ hs hsn).
    + exact (head_cmp_whne_cmp _ _ _ hs' hs'n).
Qed.

(** Completeness of the untyped checker without unit types (Section 8.3) *)
Theorem ut_complete Γ l t t' T :
  rfn Γ l t T →
  Γ ⊢< l > t ≡ t' : T →
  ut t t'.
Proof.
  intros (u & hu & htu) h.
  eapply (ut_complete_gen u). 1: exact hu. 1: exact htu.
  eapply conv_trans. 1: (apply conv_sym ; exact h). exact htu.
Qed.

End Completeness.

End Untyped.

End Make.
