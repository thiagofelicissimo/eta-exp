(** * Commutation of parallel β-reduction and parallel η-expansion

  Not used by the main development. *)

From Stdlib Require Import Utf8 List Arith Lia Relation_Definitions Relation_Operators.
From DTT Require Import core unscoped Util RAsimpl Levels UnitTypes.
From DTT.Extra Require Diamond.

Module Make (Import L : Levels) (Import U : UnitTypes).

Module Export DiamondL := Diamond.Make L U.


Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

(** ** Contraction of expanded redexes

  An application of an iterated expansion of an abstraction along Π-types reduces in
  one parallel step to the contraction of the original redex, and similarly for
  projections and Σ-types. With de Bruijn indices, the bound variable of an expansion
  is not fresh but shifted, and the proof uses the stability of [⇛β] under renaming. *)

Lemma etas_ren_pi ρ H t :
  Forall (λ h, ∃ i' j' A' B', h = Pi i' j' A' B') H →
  ρ ⋅ etas H t = etas (map (ren_term ρ) H) (ρ ⋅ t).
Proof.
  intros hH. induction hH as [| h H (i1 & j1 & A1 & B1 & ->) hH ih]. 1: reflexivity.
  cbn [etas map]. rewrite eta_exp_ren. 2: constructor. rewrite ih. reflexivity.
Qed.

Lemma Forall_pi_ren ρ H :
  Forall (λ h, ∃ i' j' A' B', h = Pi i' j' A' B') H →
  Forall (λ h, ∃ i' j' A' B', h = Pi i' j' A' B') (map (ren_term ρ) H).
Proof.
  intros hH. induction hH as [| h H (i1 & j1 & A1 & B1 & ->) hH ih]. 1: constructor.
  cbn. constructor. 2: assumption. eexists _, _, _, _. reflexivity.
Qed.

(** For applications. *)
Lemma app_etas_lam n :
  ∀ H, length H = n →
  Forall (λ h, ∃ i' j' A' B', h = Pi i' j' A' B') H →
  ∀ i j A B i' j' A' B' s s' r r',
    s ⇛β s' → r ⇛β r' →
    app i j A B (etas H (lam i' j' A' B' s)) r ⇛β s' <[ r' .. ].
Proof.
  induction n as [| n ih] ; intros H e hH i j A B i' j' A' B' s s' r r' hs hr.
  - destruct H. 2: discriminate. cbn. constructor. all: assumption.
  - destruct H as [| h H]. 1: discriminate.
    inversion hH as [| ? ? (i1 & j1 & A1 & B1 & ->) hH']. subst.
    cbn [etas eta_exp].
    eapply pb_beta_app'. 2: exact hr.
    2:{ instantiate (1 := (up_ren S ⋅ s') <[ (var 0) .. ]). rasimpl. reflexivity. }
    rewrite etas_ren_pi. 2: assumption.
    eapply ih.
    + rewrite length_map. cbn in e. lia.
    + apply Forall_pi_ren. assumption.
    + apply pred_beta_ren. assumption.
    + apply pred_beta_refl.
Qed.

(** For projections. *)
Lemma pi1_etas_pair H :
  Forall (λ h, ∃ i' j' A' B', h = Sigma i' j' A' B') H →
  ∀ i j A B i' j' A' B' a a' b,
    a ⇛β a' →
    pi1 i j A B (etas H (pair i' j' A' B' a b)) ⇛β a'.
Proof.
  intros hH. induction hH as [| h H (i1 & j1 & A1 & B1 & ->) hH ih] ; intros.
  - cbn. constructor. assumption.
  - cbn [etas eta_exp]. constructor. apply ih. assumption.
Qed.

Lemma pi2_etas_pair H :
  Forall (λ h, ∃ i' j' A' B', h = Sigma i' j' A' B') H →
  ∀ i j A B i' j' A' B' a b b',
    b ⇛β b' →
    pi2 i j A B (etas H (pair i' j' A' B' a b)) ⇛β b'.
Proof.
  intros hH. induction hH as [| h H (i1 & j1 & A1 & B1 & ->) hH ih] ; intros.
  - cbn. constructor. assumption.
  - cbn [etas eta_exp]. constructor. apply ih. assumption.
Qed.

(** ** Commutation of parallel reductions *)

Section Commutation.

Context `{HI : Injectivity}.

(** A negative canonical form of a type convertible to a canonical type is built
  with the same type former. *)
Lemma neg_canonical Γ T h l C :
  neg Γ T h →
  canonical C →
  Γ ⊢< lsucc l > T ≡ C : Sort l →
  canonical_conv Γ C h.
Proof.
  intros [hh hT] hC hTC.
  assert (e : l = nlvl h).
  { eapply validity_conv_left in hT, hTC. eapply sort_unique in hT. 2: exact hTC. lvl. }
  subst. eapply injectivity. 1: assumption.
  - destruct hh. all: constructor.
  - eapply conv_trans. 2: eassumption. apply conv_sym. assumption.
Qed.

Lemma neg_forms_pi Γ i j A B H :
  neg_forms Γ (Pi i j A B) H →
  Γ ⊢< lsucc (lmax i j) > Pi i j A B : Sort (lmax i j) →
  Forall (λ h, ∃ i' j' A' B', h = Pi i' j' A' B') H.
Proof.
  intros hH hT. eapply Forall_impl. 2: exact hH.
  intros h hh.
  assert (hc : canonical_conv Γ (Pi i j A B) h).
  { eapply neg_canonical. 1: eassumption. 1: constructor. apply conv_refl. eassumption. }
  inversion hc. eauto.
Qed.

Lemma neg_forms_sigma Γ i j A B H :
  neg_forms Γ (Sigma i j A B) H →
  Γ ⊢< lsucc (lmax i j) > Sigma i j A B : Sort (lmax i j) →
  Forall (λ h, ∃ i' j' A' B', h = Sigma i' j' A' B') H.
Proof.
  intros hH hT. eapply Forall_impl. 2: exact hH.
  intros h hh.
  assert (hc : canonical_conv Γ (Sigma i j A B) h).
  { eapply neg_canonical. 1: eassumption. 1: constructor. apply conv_refl. eassumption. }
  inversion hc. eauto.
Qed.

Theorem commutation t t' Γ l t'' T :
  t ⇛β t' →
  Γ ⊢< l > t ⇛η t'' : T →
  ∃ t''', Γ ⊢< l > t' ⇛η t''' : T ∧ t'' ⇛β t'''.
Proof.
  intros h. induction h in Γ, l, T, t'' |- * ; intros h'.
  all: destruct (peta_inv _ _ _ _ _ h') as (H & c & -> & hH & hc).
  all: match goal with
    | |- ∃ _, _ ⊢< _ > ?u ⇛η _ : _ ∧ _ =>
      enough (hc3 : ∃ c3, Γ ⊢< l > u ⇛η c3 : T ∧ c ⇛β c3) by (
        destruct hc3 as (c3 & hc31 & hc32) ;
        exists (etas H c3) ; split ; [ apply peta_stack_r ; assumption | apply pred_beta_etas ; assumption ])
    end.
  all: try solve [
    pose proof (pc_atom_inv _ _ _ _ _ hc) as e ; cbn in e ; subst ;
    eexists ; split ; [ eapply pcong_peta ; eassumption | apply pred_beta_refl ] ].
  - (* Π *)
    destruct (pc_pi_inv _ _ _ _ _ _ _ _ hc) as (A1 & B1 & -> & hA1 & hB1 & -> & hT).
    destruct (IHh1 _ _ _ _ hA1) as (A3 & hA3 & hA13).
    destruct (IHh2 _ _ _ _ hB1) as (B3 & hB3 & hB13).
    eexists. split. 2: constructor ; eassumption.
    eapply peta_conv_ty_sym. 2: eassumption.
    eapply peta_pi_at. 2,3: eassumption.
    eapply pred_beta_conv. 2: eassumption. eauto using peta_typing_l.
  - (* λ *)
    destruct (pc_lam_inv _ _ _ _ _ _ _ _ _ hc) as (A1 & B1 & s1 & -> & hA1 & hB1 & hs1 & -> & hT).
    destruct (IHh3 _ _ _ _ hs1) as (s3 & hs3 & hs13).
    eexists. split. 2: (constructor ; first [ eassumption | apply pred_beta_refl ]).
    eapply peta_conv_ty_sym. 2: eassumption.
    eapply peta_lam_at. 3-5: eassumption.
    all: eapply pred_beta_conv ; [ eauto using peta_typing_l, validity_conv_left | eassumption ].
  - (* application *)
    destruct (pc_app_inv _ _ _ _ _ _ _ _ _ _ hc) as (A1 & B1 & s1 & u1 & -> & hA1 & hB1 & hs1 & hu1 & -> & hT).
    destruct (IHh3 _ _ _ _ hs1) as (s3 & hs3 & hs13).
    destruct (IHh4 _ _ _ _ hu1) as (u3 & hu3 & hu13).
    eexists. split. 2: (constructor ; first [ eassumption | apply pred_beta_refl ]).
    eapply peta_conv_ty_sym. 2: eassumption.
    eapply peta_app_at. 4-7: eassumption.
    all: eapply pred_beta_conv ; [ eauto using peta_typing_l, validity_conv_left | eassumption ].
  - (* Σ *)
    destruct (pc_sigma_inv _ _ _ _ _ _ _ _ hc) as (A1 & B1 & -> & hA1 & hB1 & -> & hT).
    destruct (IHh1 _ _ _ _ hA1) as (A3 & hA3 & hA13).
    destruct (IHh2 _ _ _ _ hB1) as (B3 & hB3 & hB13).
    eexists. split. 2: constructor ; eassumption.
    eapply peta_conv_ty_sym. 2: eassumption.
    eapply peta_sigma_at. 2,3: eassumption.
    eapply pred_beta_conv. 2: eassumption. eauto using peta_typing_l.
  - (* pair *)
    destruct (pc_pair_inv _ _ _ _ _ _ _ _ _ _ hc) as (A1 & B1 & a1 & b1 & -> & hA1 & hB1 & ha1 & hb1 & -> & hT).
    destruct (IHh3 _ _ _ _ ha1) as (a3 & ha3 & ha13).
    destruct (IHh4 _ _ _ _ hb1) as (b3 & hb3 & hb13).
    eexists. split. 2: (constructor ; first [ eassumption | apply pred_beta_refl ]).
    eapply peta_conv_ty_sym. 2: eassumption.
    eapply peta_pair_at. 4-7: eassumption.
    all: eapply pred_beta_conv ; [ eauto using peta_typing_l, validity_conv_left | eassumption ].
  - (* first projection *)
    destruct (pc_pi1_inv _ _ _ _ _ _ _ _ _ hc) as (A1 & B1 & s1 & -> & hA1 & hB1 & hs1 & -> & hT).
    destruct (IHh3 _ _ _ _ hs1) as (s3 & hs3 & hs13).
    eexists. split. 2: (constructor ; first [ eassumption | apply pred_beta_refl ]).
    eapply peta_conv_ty_sym. 2: eassumption.
    eapply peta_pi1_at. 3-5: eassumption.
    all: eapply pred_beta_conv ; [ eauto using peta_typing_l, validity_conv_left | eassumption ].
  - (* second projection *)
    destruct (pc_pi2_inv _ _ _ _ _ _ _ _ _ hc) as (A1 & B1 & s1 & -> & hA1 & hB1 & hs1 & -> & hT).
    destruct (IHh3 _ _ _ _ hs1) as (s3 & hs3 & hs13).
    eexists. split. 2: (constructor ; first [ eassumption | apply pred_beta_refl ]).
    eapply peta_conv_ty_sym. 2: eassumption.
    eapply peta_pi2_at. 4-6: eassumption.
    all: eapply pred_beta_conv ; [ eauto using peta_typing_l, validity_conv_left | eassumption ].
  - (* successor *)
    destruct (pc_succ_inv _ _ _ _ _ hc) as (s1 & -> & hs1 & -> & hT).
    destruct (IHh _ _ _ _ hs1) as (s3 & hs3 & hs13).
    eexists. split. 2: constructor ; eassumption.
    eapply peta_conv_ty_sym. 2: eassumption.
    constructor. assumption.
  - (* recursor *)
    destruct (pc_rec_inv _ _ _ _ _ _ _ _ _ hc) as (P1 & n1 & a1 & b1 & -> & hP1 & hn1 & ha1 & hb1 & -> & hT).
    destruct (IHh1 _ _ _ _ hP1) as (P3 & hP3 & hP13).
    destruct (IHh2 _ _ _ _ hn1) as (n3 & hn3 & hn13).
    destruct (IHh3 _ _ _ _ ha1) as (a3 & ha3 & ha13).
    destruct (IHh4 _ _ _ _ hb1) as (b3 & hb3 & hb13).
    eexists. split. 2: constructor ; eassumption.
    eapply peta_conv_ty_sym. 2: eassumption.
    eapply peta_rec_at. 3-6: eassumption.
    all: eapply pred_beta_conv ; [ eauto using peta_typing_l | eassumption ].
  - (* functional β *)
    destruct (pc_app_inv _ _ _ _ _ _ _ _ _ _ hc) as (A1 & B1 & v & r1 & -> & hA1 & hB1 & hv & hr1 & -> & hT).
    pose proof (peta_typing_l _ _ _ _ _ hv) as hlam.
    destruct (lam_pi_inv _ _ _ _ _ _ _ _ _ _ hlam) as (<- & <- & hAA & hBB & hs).
    destruct (peta_inv _ _ _ _ _ hv) as (Hs & c0 & -> & hHs & hc0).
    destruct (pc_lam_inv _ _ _ _ _ _ _ _ _ hc0) as (A'' & B'' & s1 & -> & _ & _ & hs1 & _ & _).
    pose proof (neg_forms_pi _ _ _ _ _ _ hHs (validity_ty_ty _ _ _ _ hlam)) as hHpi.
    destruct (IHh1 _ _ _ _ hs1) as (s3 & hs3 & hs13).
    destruct (IHh2 _ _ _ _ hr1) as (r3 & hr3 & hr13).
    assert (hr : Γ ⊢< i > u ≡ u' : A) by (eapply pred_beta_conv ; eauto using peta_typing_l).
    exists (s3 <[ r3 .. ]). split.
    + eapply peta_conv_ty_sym. 2: eassumption.
      eapply peta_conv_ty.
      * eapply peta_subst. 1: eassumption.
        -- eauto using peta_ctx.
        -- apply PSubst_one. eapply peta_conv_ty. 1: eassumption. assumption.
      * cbn. eapply conv_subst1.
        -- apply conv_sym. eassumption.
        -- apply conv_sym. assumption.
    + eapply app_etas_lam. 1: reflexivity. all: eassumption.
  - (* first projection β *)
    destruct (pc_pi1_inv _ _ _ _ _ _ _ _ _ hc) as (A1 & B1 & v & -> & hA1 & hB1 & hv & -> & hT).
    pose proof (peta_typing_l _ _ _ _ _ hv) as hpair.
    destruct (pair_sigma_inv _ _ _ _ _ _ _ _ _ _ _ hpair) as (<- & <- & hAA & hBB & ha & hb).
    destruct (peta_inv _ _ _ _ _ hv) as (Hs & c0 & -> & hHs & hc0).
    destruct (pc_pair_inv _ _ _ _ _ _ _ _ _ _ hc0) as (A'' & B'' & a1 & b1 & -> & _ & _ & ha1 & _ & _ & _).
    pose proof (neg_forms_sigma _ _ _ _ _ _ hHs (validity_ty_ty _ _ _ _ hpair)) as hHsig.
    destruct (IHh _ _ _ _ ha1) as (a3 & ha3 & ha13).
    exists a3. split.
    + eapply peta_conv_ty_sym. 2: eassumption.
      eapply peta_conv_ty. 1: eassumption. apply conv_sym. assumption.
    + first [ eapply pi1_etas_pair | eapply pi2_etas_pair ]. all: eassumption.
  - (* second projection β *)
    destruct (pc_pi2_inv _ _ _ _ _ _ _ _ _ hc) as (A1 & B1 & v & -> & hA1 & hB1 & hv & -> & hT).
    pose proof (peta_typing_l _ _ _ _ _ hv) as hpair.
    pose proof (peta_typing_l _ _ _ _ _ h') as ht.
    destruct (pi2_pair_inv _ _ _ _ _ _ _ _ _ _ _ _ _ ht) as (_ & hb2 & hT2).
    destruct (pair_sigma_inv _ _ _ _ _ _ _ _ _ _ _ hpair) as (<- & <- & hAA & hBB & ha & hb).
    destruct (peta_inv _ _ _ _ _ hv) as (Hs & c0 & -> & hHs & hc0).
    destruct (pc_pair_inv _ _ _ _ _ _ _ _ _ _ hc0) as (A'' & B'' & a1 & b1 & -> & _ & _ & _ & hb1 & _ & _).
    pose proof (neg_forms_sigma _ _ _ _ _ _ hHs (validity_ty_ty _ _ _ _ hpair)) as hHsig.
    destruct (IHh _ _ _ _ hb1) as (b3 & hb3 & hb13).
    exists b3. split.
    + eapply peta_conv_ty_sym. 2: eassumption.
      eapply peta_conv_ty. 1: eassumption.
      apply conv_sym. eapply conv_subst1. 1: eassumption.
      apply conv_refl. assumption.
    + first [ eapply pi1_etas_pair | eapply pi2_etas_pair ]. all: eassumption.
  - (* first recursor β *)
    destruct (pc_rec_inv _ _ _ _ _ _ _ _ _ hc) as (P1 & n1 & a1 & b1 & -> & hP1 & hn1 & ha1 & hb1 & -> & hT).
    rewrite (peta_zero_inv _ _ _ _ hn1).
    destruct (IHh _ _ _ _ ha1) as (a3 & ha3 & ha13).
    exists a3. split.
    + eapply peta_conv_ty_sym. all: eassumption.
    + constructor. assumption.
  - (* second recursor β *)
    destruct (pc_rec_inv _ _ _ _ _ _ _ _ _ hc) as (P1 & n1 & a1 & b1 & -> & hP1 & hn1 & ha1 & hb1 & -> & hT).
    destruct (peta_succ_inv _ _ _ _ _ hn1) as (m1 & -> & hm1).
    destruct (IHh1 _ _ _ _ hP1) as (P3 & hP3 & hP13).
    destruct (IHh2 _ _ _ _ hm1) as (m3 & hm3 & hm13).
    destruct (IHh3 _ _ _ _ ha1) as (a3 & ha3 & ha13).
    destruct (IHh4 _ _ _ _ hb1) as (b3 & hb3 & hb13).
    assert (hP : Γ ,, (lzero , Nat) ⊢< lsucc l0 > P ≡ P' : Sort l0).
    { eapply pred_beta_conv. 2: eassumption. eauto using peta_typing_l. }
    assert (hm : Γ ⊢< lzero > t ≡ t' : Nat).
    { eapply pred_beta_conv. 2: eassumption. eauto using peta_typing_l. }
    assert (hrec : Γ ⊢< l0 > rec l0 P' t' a' b' ⇛η rec l0 P3 m3 a3 b3 : P <[ t .. ]).
    { eapply peta_rec_at. all: eassumption. }
    exists (b3 <[ (rec l0 P3 m3 a3 b3) .: m3 .. ]). split.
    + eapply peta_conv_ty_sym. 2: eassumption.
      eapply peta_conv_ty.
      * eapply peta_subst. 1: eassumption.
        -- eauto using peta_ctx.
        -- eapply PSubst_two. 1: eassumption.
           eapply peta_conv_ty. 1: eassumption.
           eapply conv_sort_refl_subst1. 2: eassumption. eauto using peta_typing_l.
      * unfold psucc. asimpl. eapply conv_sort_refl_subst1.
        -- eauto using peta_typing_l.
        -- constructor. apply conv_sym. assumption.
    + constructor. all: assumption.
Qed.

End Commutation.

End Make.
