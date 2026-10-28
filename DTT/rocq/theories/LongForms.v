(** * Reducts of η-long β-normal forms (Section 11) *)

From Stdlib Require Import Utf8 List Arith Lia Relation_Definitions Relation_Operators
  Operators_Properties.
From DTT Require Import core unscoped Util RAsimpl AbstractRewriting Levels.
From DTT Require Postponement.

Module Make (Import L : Levels).

Include Postponement.Make L.


Import ListNotations.
Import CombineNotations.

Set Default Goal Selector "!".

Arguments cd t : simpl nomatch.

Section Canonical.

Context `{HI : Injectivity}.

Lemma nf_sort_shape :
  (∀ Γ l v T, Γ ⊢nf< l > v : T → ∀ k, Γ ⊢< lsucc l > T ≡ Sort k : Sort l →
    (∃ s, shape v = Some s) ∨ spine v) ∧
  (∀ Γ l n T, Γ ⊢ne< l > n : T → True).
Proof.
  apply nf_mutind.
  all: intros.
  all: try solve [ left ; eexists ; reflexivity ].
  all: try solve [ exact I ].
  all: try solve [ exfalso ; match goal with h : _ ⊢< _ > _ ≡ Sort _ : _ |- _ => inj h end ].
  - right. eapply ne_spine. eassumption.
  - eapply H. eapply conv_trans. 2: eassumption. assumption.
Qed.



(** Spines are not convertible to canonical types (proof of Lemma 11.2). *)
Lemma spine_canonical_conv Γ l S C :
  Γ ⊢< lsucc l > S ≡ C : Sort l →
  spine S →
  canonical C →
  False.
Proof.
  intros h hS hC.
  destruct (canonical_pred_beta _ _ _ _ h hC) as (s & C'' & _ & hSC'' & hC'').
  pose proof (pred_beta_star_spine _ _ hS hSC'') as hs.
  destruct hs. all: discriminate.
Qed.

(** A type convertible to a long normal form which is not a Π-type, a Σ-type or a unit
  type has no negative head (Lemma 11.2). *)
Lemma nf_no_head_negh Γ l T V h :
  Γ ⊢< lsucc l > T ≡ V : Sort l →
  Γ ⊢nf< lsucc l > V : Sort l →
  ¬ is_neg_head V →
  Γ ⊢ T ▹ h →
  False.
Proof.
  intros hTV hV hneg [hh hTh].
  assert (hT : Γ ⊢< lsucc l > T : Sort l) by (eapply validity_conv_left ; eassumption).
  assert (e : hlvl h = l).
  { eapply validity_conv_left in hTh. eapply sort_unique in hTh. 2: exact hT. lvl. }
  subst.
  assert (hVh : Γ ⊢< lsucc (hlvl h) > V ≡ h : Sort (hlvl h)).
  { eapply conv_trans. 2: eassumption. apply conv_sym. assumption. }
  assert (hcan : canonical h) by (destruct hh ; constructor).
  destruct (proj1 nf_sort_shape _ _ _ _ hV (hlvl h)
    (conv_refl _ _ _ _ (validity_ty_ty _ _ _ _ (nf_typing _ _ _ _ hV)))) as [(s & hs) | hs].
  - eapply injectivity in hVh. 2: eapply shape_canonical ; eassumption. 2: assumption.
    destruct hh. all: inversion hVh. all: subst. all: apply hneg. all: constructor.
  - eapply spine_canonical_conv. all: eassumption.
Qed.

End Canonical.

(** ** Auxiliary lemmas *)

Lemma last_heads_intro H m :
  is_intro m = true →
  last_heads H m = [].
Proof.
  intros e. induction H as [| h [| h' H] ih].
  - reflexivity.
  - cbn. rewrite e. reflexivity.
  - exact ih.
Qed.

Lemma is_intro_false t :
  is_intro t = false →
  is_lam t = false ∧ is_pair t = false.
Proof.
  destruct t. all: cbn. all: auto. all: discriminate.
Qed.

Section Long.

Context `{HI : Injectivity}.

Lemma peta_cd Γ l t c T :
  Γ ⊢< l > t ⇛η c : T →
  Γ ⊢< l > t ≡ cd c : T.
Proof.
  intros h. eapply conv_trans. 1: apply peta_conv_sound ; eassumption.
  apply cd_conv. eapply peta_typing_r. eassumption.
Qed.

Ltac no_heads hH :=
  destruct hH as [| ? ? ?hh0 ?] ;
  [ | exfalso ; first [ eapply negh_sort ; eassumption | eapply negh_nat ; eassumption ] ].

(** Lemma 11.3, together with the statement (2) about neutral forms of its proof. *)
Lemma long_cd_gen :
  (∀ Γ l v T, Γ ⊢nf< l > v : T → ∀ u, Γ ⊢< l > v ⇛η u : T → Γ ⊢< l > cd u ≈ v : T) ∧
  (∀ Γ l n T, Γ ⊢ne< l > n : T → ∀ u, Γ ⊢< l > n ⇛η u : T →
    ∃ H c, u = etas H c ∧ neghs Γ T H ∧ pcong Γ l n c T ∧ is_intro c = false ∧
      Γ ⊢< l > cd c ≈ n : T).
Proof.
  apply nf_mutind.
  - (* universe *)
    intros Γ l hΓ u hu.
    destruct (peta_inv _ _ _ _ _ hu) as (H & c & -> & hH & hc).
    inversion hc. subst. no_heads hH.
    cbn. apply annirr_refl. constructor. assumption.
  - (* Π *)
    intros Γ i j A B hA ihA hB ihB u hu.
    destruct (peta_inv _ _ _ _ _ hu) as (H & c & -> & hH & hc).
    destruct (pc_pi_inv _ _ _ _ _ _ _ _ hc) as (A1 & B1 & -> & hA1 & hB1 & _ & hT).
    no_heads hH. cbn [etas].
    change (cd (Pi i j A1 B1)) with (Pi i j (cd A1) (cd B1)).
    eapply ai_pi_at.
    + apply peta_cd. eassumption.
    + apply ihA. assumption.
    + apply ihB. assumption.
  - (* Σ *)
    intros Γ i j A B hA ihA hB ihB u hu.
    destruct (peta_inv _ _ _ _ _ hu) as (H & c & -> & hH & hc).
    destruct (pc_sigma_inv _ _ _ _ _ _ _ _ hc) as (A1 & B1 & -> & hA1 & hB1 & _ & hT).
    no_heads hH. cbn [etas].
    change (cd (Sigma i j A1 B1)) with (Sigma i j (cd A1) (cd B1)).
    eapply ai_sigma_at.
    + apply peta_cd. eassumption.
    + apply ihA. assumption.
    + apply ihB. assumption.
  - (* unit type *)
    intros Γ l hΓ u hu.
    destruct (peta_inv _ _ _ _ _ hu) as (H & c & -> & hH & hc).
    inversion hc. subst. no_heads hH.
    cbn. apply annirr_refl. constructor. assumption.
  - (* natural numbers *)
    intros Γ hΓ u hu.
    destruct (peta_inv _ _ _ _ _ hu) as (H & c & -> & hH & hc).
    inversion hc. subst. no_heads hH.
    cbn. apply annirr_refl. constructor. assumption.
  - (* unit *)
    intros Γ l hΓ u hu.
    destruct (peta_inv _ _ _ _ _ hu) as (H & c & -> & hH & hc).
    pose proof (pc_atom_inv _ _ _ _ _ hc) as e. cbn in e. subst.
    eapply annirr_trans.
    1:{ eapply cd_etas. 2: eassumption. constructor. assumption. }
    rewrite last_heads_intro by reflexivity.
    cbn. apply annirr_refl. constructor. assumption.
  - (* zero *)
    intros Γ hΓ u hu.
    rewrite (peta_zero_inv _ _ _ _ hu).
    cbn. apply annirr_refl. constructor. assumption.
  - (* successor *)
    intros Γ v hv ih u hu.
    destruct (peta_succ_inv _ _ _ _ _ hu) as (v' & -> & hvv).
    change (cd (succ v')) with (succ (cd v')).
    constructor. apply ih. assumption.
  - (* λ *)
    intros Γ i j A B v hA hB hv ih u hu.
    destruct (peta_inv _ _ _ _ _ hu) as (H & c & -> & hH & hc).
    pose proof (peta_typing_r _ _ _ _ _ (pcong_peta _ _ _ _ _ hc)) as hct.
    destruct (pc_lam_inv _ _ _ _ _ _ _ _ _ hc) as (A1 & B1 & v1 & -> & hA1 & hB1 & hv1 & _ & hT).
    eapply annirr_trans. 1: (eapply cd_etas ; eassumption).
    rewrite last_heads_intro by reflexivity. cbn [etas].
    change (cd (lam i j A1 B1 v1)) with (lam i j (cd A1) (cd B1) (cd v1)).
    eapply ai_lam_at.
    + apply peta_cd. eassumption.
    + apply peta_cd. eassumption.
    + apply conv_refl. assumption.
    + apply conv_refl. assumption.
    + apply ih. assumption.
  - (* pair *)
    intros Γ i j A B a b hA hB ha iha hb ihb u hu.
    destruct (peta_inv _ _ _ _ _ hu) as (H & c & -> & hH & hc).
    pose proof (peta_typing_r _ _ _ _ _ (pcong_peta _ _ _ _ _ hc)) as hct.
    destruct (pc_pair_inv _ _ _ _ _ _ _ _ _ _ hc) as (A1 & B1 & a1 & b1 & -> & hA1 & hB1 & ha1 & hb1 & _ & hT).
    eapply annirr_trans. 1: (eapply cd_etas ; eassumption).
    rewrite last_heads_intro by reflexivity. cbn [etas].
    change (cd (pair i j A1 B1 a1 b1)) with (pair i j (cd A1) (cd B1) (cd a1) (cd b1)).
    eapply ai_pair_at.
    + apply peta_cd. eassumption.
    + apply peta_cd. eassumption.
    + apply conv_refl. assumption.
    + apply conv_refl. assumption.
    + apply peta_cd. eassumption.
    + apply iha. assumption.
    + apply ihb. assumption.
  - (* neutral *)
    intros Γ l n T V hn ihn hV ihV hTV hno u hu.
    destruct (ihn _ hu) as (H & c & -> & hH & hc & hi & hcn).
    destruct hH as [| h H hh _].
    2:{ exfalso. eapply nf_no_head_negh. all: eassumption. }
    exact hcn.
  - (* conversion *)
    intros Γ l v T T' hv ih hTT u hu.
    eapply annirr_conv_ty. 2: eassumption.
    apply ih. eapply peta_conv_ty_sym. all: eassumption.
  - (* variable *)
    intros Γ x l A hΓ hx u hu.
    destruct (peta_inv _ _ _ _ _ hu) as (H & c & -> & hH & hc).
    pose proof (pc_atom_inv _ _ _ _ _ hc) as e. cbn in e. subst.
    exists H, (var x). split. 1: reflexivity.
    split. 1: assumption. split. 1: assumption. split. 1: reflexivity.
    cbn. apply annirr_refl. constructor. all: assumption.
  - (* application *)
    intros Γ i j A B n v hA hB hn ihn hv ihv u hu.
    destruct (peta_inv _ _ _ _ _ hu) as (H & c & -> & hH & hc).
    pose proof hc as hc'.
    destruct (pc_app_inv _ _ _ _ _ _ _ _ _ _ hc') as (A1 & B1 & m1 & v1 & -> & hA1 & hB1 & hm1 & hv1 & _ & hT).
    exists H, (app i j A1 B1 m1 v1). split. 1: reflexivity.
    split. 1: assumption. split. 1: assumption. split. 1: reflexivity.
    destruct (ihn _ hm1) as (K & d & -> & hK & hd & hdi & hdn).
    pose proof (pcong_peta _ _ _ _ _ hd) as hd'.
    assert (hAA : Γ ⊢< lsucc i > A ≡ A1 : Sort i) by (apply peta_conv_sound ; assumption).
    assert (hBB : Γ ,, (i , A) ⊢< lsucc j > B ≡ B1 : Sort j) by (apply peta_conv_sound ; assumption).
    assert (hPi : Γ ⊢< lsucc (lmax i j) > Pi i j A B ≡ Pi i j A1 B1 : Sort (lmax i j))
      by (apply conv_pi' ; assumption).
    assert (hd1 : Γ ⊢< lmax i j > d : Pi i j A1 B1).
    { eapply type_conv. 2: exact hPi. eapply peta_typing_r. exact hd'. }
    assert (hv1' : Γ ⊢< i > v1 : A1).
    { eapply type_conv. 2: exact hAA. eapply peta_typing_r. eassumption. }
    destruct (cd_app_etas _ _ _ _ _ _ d v1 hd1 (neghs_conv _ _ _ _ _ hK hPi) hv1') as [h1 _].
    eapply annirr_trans.
    1:{ eapply annirr_conv_ty_sym. 1: exact h1.
        eapply conv_subst1. 1: exact hBB. apply peta_conv_sound. assumption. }
    rewrite cd_app_nolam by (apply is_intro_false ; assumption).
    eapply (ai_app_at _ _ _ A B v).
    + apply peta_cd. eassumption.
    + apply peta_cd. eassumption.
    + apply conv_refl. assumption.
    + apply conv_refl. assumption.
    + apply peta_cd. eassumption.
    + exact hdn.
    + apply ihv. assumption.
  - (* first projection *)
    intros Γ i j A B n hA hB hn ihn u hu.
    destruct (peta_inv _ _ _ _ _ hu) as (H & c & -> & hH & hc).
    pose proof hc as hc'.
    destruct (pc_pi1_inv _ _ _ _ _ _ _ _ _ hc') as (A1 & B1 & m1 & -> & hA1 & hB1 & hm1 & _ & hT).
    exists H, (pi1 i j A1 B1 m1). split. 1: reflexivity.
    split. 1: assumption. split. 1: assumption. split. 1: reflexivity.
    destruct (ihn _ hm1) as (K & d & -> & hK & hd & hdi & hdn).
    pose proof (pcong_peta _ _ _ _ _ hd) as hd'.
    assert (hAA : Γ ⊢< lsucc i > A ≡ A1 : Sort i) by (apply peta_conv_sound ; assumption).
    assert (hBB : Γ ,, (i , A) ⊢< lsucc j > B ≡ B1 : Sort j) by (apply peta_conv_sound ; assumption).
    assert (hSig : Γ ⊢< lsucc (lmax i j) > Sigma i j A B ≡ Sigma i j A1 B1 : Sort (lmax i j))
      by (apply conv_sigma' ; assumption).
    assert (hd1 : Γ ⊢< lmax i j > d : Sigma i j A1 B1).
    { eapply type_conv. 2: exact hSig. eapply peta_typing_r. exact hd'. }
    destruct (cd_pi1_etas _ _ _ _ _ _ d hd1 (neghs_conv _ _ _ _ _ hK hSig)) as [h1 _].
    eapply annirr_trans.
    1:{ eapply annirr_conv_ty_sym. 1: exact h1. exact hAA. }
    rewrite cd_pi1_nopair by (apply is_intro_false ; assumption).
    eapply ai_pi1_at.
    + apply peta_cd. eassumption.
    + apply peta_cd. eassumption.
    + apply conv_refl. assumption.
    + apply conv_refl. assumption.
    + exact hdn.
  - (* second projection *)
    intros Γ i j A B n hA hB hn ihn u hu.
    destruct (peta_inv _ _ _ _ _ hu) as (H & c & -> & hH & hc).
    pose proof hc as hc'.
    destruct (pc_pi2_inv _ _ _ _ _ _ _ _ _ hc') as (A1 & B1 & m1 & -> & hA1 & hB1 & hm1 & _ & hT).
    exists H, (pi2 i j A1 B1 m1). split. 1: reflexivity.
    split. 1: assumption. split. 1: assumption. split. 1: reflexivity.
    destruct (ihn _ hm1) as (K & d & -> & hK & hd & hdi & hdn).
    pose proof (pcong_peta _ _ _ _ _ hd) as hd'.
    assert (hAA : Γ ⊢< lsucc i > A ≡ A1 : Sort i) by (apply peta_conv_sound ; assumption).
    assert (hBB : Γ ,, (i , A) ⊢< lsucc j > B ≡ B1 : Sort j) by (apply peta_conv_sound ; assumption).
    assert (hSig : Γ ⊢< lsucc (lmax i j) > Sigma i j A B ≡ Sigma i j A1 B1 : Sort (lmax i j))
      by (apply conv_sigma' ; assumption).
    assert (hd1 : Γ ⊢< lmax i j > d : Sigma i j A1 B1).
    { eapply type_conv. 2: exact hSig. eapply peta_typing_r. exact hd'. }
    assert (hp : Γ ⊢< i > pi1 i j A B n ≡ pi1 i j A1 B1 d : A).
    { econstructor. all: eauto using validity_conv_left, peta_conv_sound. }
    destruct (cd_pi2_etas _ _ _ _ _ _ d hd1 (neghs_conv _ _ _ _ _ hK hSig)) as [h1 _].
    eapply annirr_trans.
    1:{ eapply annirr_conv_ty_sym. 1: exact h1.
        eapply conv_subst1. 1: exact hBB. exact hp. }
    rewrite cd_pi2_nopair by (apply is_intro_false ; assumption).
    eapply (ai_pi2_at _ _ _ A B n).
    + apply peta_cd. eassumption.
    + apply peta_cd. eassumption.
    + apply conv_refl. assumption.
    + apply conv_refl. assumption.
    + apply peta_cd. eassumption.
    + exact hdn.
  - (* recursor *)
    intros Γ l P n v1 v2 hP ihP hn ihn hv1 ihv1 hv2 ihv2 u hu.
    destruct (peta_inv _ _ _ _ _ hu) as (H & c & -> & hH & hc).
    pose proof hc as hc'.
    destruct (pc_rec_inv _ _ _ _ _ _ _ _ _ hc') as (P1 & m1 & a1 & b1 & -> & hP1 & hm1 & ha1 & hb1 & _ & hT).
    exists H, (rec l P1 m1 a1 b1). split. 1: reflexivity.
    split. 1: assumption. split. 1: assumption. split. 1: reflexivity.
    destruct (ihn _ hm1) as (K & d & -> & hK & hd & hdi & hdn).
    destruct hK as [| k K hk _].
    2:{ exfalso. eapply negh_nat. 1: exact hk.
        apply conv_refl. constructor. eapply validity_ty_ctx. eapply ne_typing. eassumption. }
    cbn [etas].
    assert (hnat : is_nat_intro d = false).
    { destruct (pcong_shape _ _ _ _ _ hd) as (_ & _ & ->).
      apply (spine_shape _ (ne_spine _ _ _ _ hn)). }
    rewrite cd_rec_nonat by assumption.
    eapply (ai_rec_at _ _ P n).
    + apply peta_cd. eassumption.
    + apply peta_cd. apply pcong_peta. eassumption.
    + apply ihP. assumption.
    + exact hdn.
    + apply ihv1. assumption.
    + apply ihv2. assumption.
  - (* conversion *)
    intros Γ l n T T' hn ih hTT u hu.
    destruct (ih u (peta_conv_ty_sym _ _ _ _ _ _ hu hTT)) as (H & c & e & hH & hc & hi & hcn).
    exists H, c. split. 1: assumption.
    split. 1: (eapply neghs_conv ; eassumption).
    split. 1: (eapply pcong_conv ; eassumption).
    split. 1: assumption.
    eapply annirr_conv_ty. all: eassumption.
Qed.

(** Lemma 11.3 *)
Lemma long_cd Γ l v u T :
  Γ ⊢nf< l > v : T →
  Γ ⊢< l > v ⇛η u : T →
  Γ ⊢< l > cd u ≈ v : T.
Proof.
  intros. eapply (proj1 long_cd_gen). all: eassumption.
Qed.

Lemma pbeta_star_typed Γ l T a b :
  Γ ⊢< l > a : T →
  a ⇛β* b →
  clos_refl_trans term (λ x y, Γ ⊢< l > x : T ∧ x ⇛β y) a b.
Proof.
  intros ha h. apply clos_rt_rt1n_iff in h.
  induction h as [a | a a1 b h1 h ih].
  - apply rt_refl.
  - eapply rt_trans. 1: (apply rt_step ; split ; eassumption).
    apply ih. eapply pred_beta_typing. all: eassumption.
Qed.

Lemma typed_pbeta_star Γ l T a b :
  clos_refl_trans term (λ x y, Γ ⊢< l > x : T ∧ x ⇛β y) a b →
  a ⇛β* b.
Proof.
  intros h. induction h as [a b [_ h] | | ].
  - apply rt_step. assumption.
  - apply rt_refl.
  - eapply rt_trans. all: eassumption.
Qed.

Lemma pred_be_typing_l Γ l a b T :
  pred_be Γ l a b T →
  Γ ⊢< l > a : T.
Proof.
  intros [[h _] | h]. 1: assumption. eapply peta_typing_l. eassumption.
Qed.

(** Lemma 11.4 *)
Lemma long_back Γ l t u T :
  Γ ⊢nf< l > t : T →
  rtc pred_be Γ l T t u →
  ∃ t', u ⇛β* t' ∧ Γ ⊢< l > t' ≈ t : T.
Proof.
  intros ht h. apply clos_rt_rtn1_iff in h.
  induction h as [| a u hau h ih].
  - exists t. split. 1: apply rt_refl. apply annirr_refl. apply nf_typing. assumption.
  - destruct ih as (t2 & hat2 & ht2).
    pose proof (pred_be_typing_l _ _ _ _ _ hau) as ha.
    destruct hau as [[_ hau] | hau].
    + destruct (strip _ _ (proj1 (diamond_commute _) ltac:(intros ? ? ? ? ? ; eapply pred_beta_diamond ; eassumption))
        _ _ _ hau hat2) as (d & hud & ht2d).
      exists d. split. 1: assumption.
      eapply normal_annirr_star. 2: exact ht2. 1: left ; assumption.
      apply rt_step. assumption.
    + destruct (strip _ _ (commute_sym _ _ (pbeta_peta_commute Γ l T)) _ _ _ hau
        (pbeta_star_typed _ _ _ _ _ ha hat2)) as (d & hud & ht2d).
      exists (cd d). split.
      * eapply rt_trans. 1: (eapply typed_pbeta_star ; eassumption).
        apply rt_step. apply pred_beta_cd.
      * eapply annirr_trans. 2: exact ht2.
        eapply long_cd. 2: eassumption.
        eapply annirr_nf. 1: exact ht. apply annirr_sym. assumption.
Qed.

Lemma long_back_par Γ l t u T :
  Γ ⊢nf< l > t : T →
  Γ ⊢< l > t →βη* u : T →
  ∃ t', u ⇛β* t' ∧ Γ ⊢< l > t' ≈ t : T.
Proof.
  intros ht h. apply long_back. 1: assumption.
  apply red_be_star_pred_be. assumption.
Qed.

(** Theorem 11.5 *)
Theorem long_back_red Γ l t u T :
  Γ ⊢nf< l > t : T →
  Γ ⊢< l > t →βη* u : T →
  ∃ t', u →β* t' ∧ Γ ⊢< l > t' ≈ t : T.
Proof.
  intros ht h. destruct (long_back_par _ _ _ _ _ ht h) as (t' & hut' & ht').
  exists t'. split. 2: assumption. apply pred_beta_star_red_beta_star. assumption.
Qed.

(** Corollary 11.6 *)
Corollary long_unique Γ l v v' T :
  Γ ⊢nf< l > v : T →
  Γ ⊢nf< l > v' : T →
  Γ ⊢< l > v ≡ v' : T →
  Γ ⊢< l > v ≈ v' : T.
Proof.
  intros hv hv' h.
  destruct (church_rosser _ _ _ _ _ h) as (w & hw & hw').
  destruct (long_back_par _ _ _ _ _ hv hw) as (v1 & hv1 & hv1v).
  destruct (long_back_par _ _ _ _ _ hv' hw') as (v1' & hv1' & hv1v').
  destruct (tiling _ (λ a b c hb hc, pred_beta_diamond a b c hb hc) _ _ _ hv1 hv1')
    as (w' & h1 & h2).
  eapply annirr_trans.
  - apply annirr_sym. eapply normal_annirr_star. 2,3: eassumption. left. assumption.
  - eapply normal_annirr_star. 2,3: eassumption. left. assumption.
Qed.

(** Corollary 11.7 *)
Corollary erasure_conv Γ l v v' T :
  Γ ⊢nf< l > v : T →
  Γ ⊢nf< l > v' : T →
  Γ ⊢< l > v ≡ v' : T ↔ erase v = erase v'.
Proof.
  intros hv hv'. split.
  - intros h. apply (annirr_erase Γ l _ _ T). apply long_unique. all: assumption.
  - intros e. apply annirr_conv. apply erase_nf. all: assumption.
Qed.

(** Theorem 11.8 *)
Theorem long_factorisation Γ l t u T :
  Γ ⊢< l > t ≡ u : T →
  Γ ⊢nf< l > u : T →
  ∃ v u', t →β* v ∧ Γ ⊢< l > v →η* u' : T ∧ Γ ⊢< l > u' ≈ u : T.
Proof.
  intros h hu.
  destruct (church_rosser _ _ _ _ _ h) as (w & htw & huw).
  destruct (long_back_par _ _ _ _ _ hu huw) as (u1 & hwu1 & hu1u).
  assert (htu1 : Γ ⊢< l > t →βη* u1 : T).
  { eapply rt_trans. 1: exact htw.
    apply red_beta_red_be.
    - eapply rtc_be_typing. 2: exact huw. eapply validity_conv_right. eassumption.
    - apply pred_beta_star_red_beta_star. assumption. }
  assert (hu1 : Γ ⊢nf< l > u1 : T).
  { eapply annirr_nf. 1: exact hu. apply annirr_sym. assumption. }
  destruct (normal_postponement _ _ _ _ _ hu1 htu1) as (v & u' & htv & hvu' & hu'u1).
  exists v, u'. split. 2: split. 1,2: assumption.
  eapply annirr_trans. all: eassumption.
Qed.

End Long.

End Make.
