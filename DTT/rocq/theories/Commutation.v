(** * Commutation (Section 7) *)

From Stdlib Require Import Utf8 List Arith Lia Relation_Definitions Relation_Operators.
From DTT Require Import core unscoped Util RAsimpl Levels.
From DTT Require ParallelBeta.

Module Make (Import L : Levels).

Include ParallelBeta.Make L.


Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

(** ** Head reduction (Definition 7.1)

  Steps only take place at the root, and the argument of a functional redex is a
  variable. *)

Inductive red_head : term → term → Prop :=
| head_app i j A B i' j' A' B' r x :
    red_head (app i j A B (lam i' j' A' B' r) (var x)) (r <[ (var x) .. ])
| head_pi1 i j A B i' j' A' B' r1 r2 :
    red_head (pi1 i j A B (pair i' j' A' B' r1 r2)) r1
| head_pi2 i j A B i' j' A' B' r1 r2 :
    red_head (pi2 i j A B (pair i' j' A' B' r1 r2)) r2.

Notation "t →h* u" := (clos_refl_trans term red_head t u) (at level 70).

Lemma ren_up_subst_var0 s :
  (up_ren S ⋅ s) <[ (var 0) .. ] = s.
Proof.
  rasimpl. apply subst_var0_shift.
Qed.

(** ** Inversion for [⇛η] on introductions (Lemma 7.2) *)

Section InversionIntro.

Context `{HI : Injectivity}.

Lemma neg_form_canonical Γ T h l C :
  Γ ⊢ T ▹ h →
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

Lemma etas_lam_inv Γ T H i j A B A1 B1 s1 :
  neg_forms Γ T H →
  Γ ⊢< lsucc (lmax i j) > T ≡ Pi i j A B : Sort (lmax i j) →
  Γ ⊢< lsucc i > A ≡ A1 : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B1 : Sort j →
  ∃ A'' B'' s'', etas H (lam i j A1 B1 s1) = lam i j A'' B'' s'' ∧
    Γ ⊢< lsucc i > A ≡ A'' : Sort i ∧
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B'' : Sort j ∧
    s'' →h* s1.
Proof.
  intros hH hT hA hB. induction hH as [| h H hh hH ih].
  - cbn. exists A1, B1, s1. split. 1: reflexivity. split. 1: assumption. split. 1: assumption.
    apply rt_refl.
  - destruct ih as (A2 & B2 & s2 & e & hA2 & hB2 & hs2).
    pose proof (neg_form_canonical _ _ _ _ _ hh (canonical_pi i j A B) hT) as hc.
    inversion hc. subst.
    cbn. rewrite e. cbn.
    eexists _, _, _. split. 1: reflexivity. split. 1: assumption. split. 1: assumption.
    eapply rt_trans. 2: exact hs2.
    apply rt_step. rewrite <- (ren_up_subst_var0 s2) at 2.
    constructor.
Qed.

(** Lemma 7.2(1) *)
Lemma peta_lam_inv Γ l i j A B s v T :
  Γ ⊢< l > lam i j A B s ⇛η v : T →
  ∃ A'' B'' s'' s1, v = lam i j A'' B'' s'' ∧
    Γ ⊢< lsucc i > A ≡ A'' : Sort i ∧
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B'' : Sort j ∧
    Γ ,, (i , A) ⊢< j > s ⇛η s1 : B ∧
    s'' →h* s1.
Proof.
  intros h.
  destruct (peta_inv _ _ _ _ _ h) as (H & c & -> & hH & hc).
  destruct (pc_lam_inv _ _ _ _ _ _ _ _ _ hc) as (A1 & B1 & s1 & -> & hA1 & hB1 & hs1 & -> & hT).
  destruct (etas_lam_inv _ _ _ _ _ _ _ _ _ s1 hH hT (peta_conv_sound _ _ _ _ _ hA1)
    (peta_conv_sound _ _ _ _ _ hB1)) as (A'' & B'' & s'' & e & hA'' & hB'' & hs'').
  rewrite e. eauto 10.
Qed.

Lemma etas_pair_inv Γ T H i j A B A1 B1 a1 b1 :
  neg_forms Γ T H →
  Γ ⊢< lsucc (lmax i j) > T ≡ Sigma i j A B : Sort (lmax i j) →
  Γ ⊢< lsucc i > A ≡ A1 : Sort i →
  Γ ,, (i , A) ⊢< lsucc j > B ≡ B1 : Sort j →
  ∃ A'' B'' a'' b'', etas H (pair i j A1 B1 a1 b1) = pair i j A'' B'' a'' b'' ∧
    Γ ⊢< lsucc i > A ≡ A'' : Sort i ∧
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B'' : Sort j ∧
    a'' →h* a1 ∧ b'' →h* b1.
Proof.
  intros hH hT hA hB. induction hH as [| h H hh hH ih].
  - cbn. exists A1, B1, a1, b1. split. 1: reflexivity. split. 1: assumption. split. 1: assumption.
    split. all: apply rt_refl.
  - destruct ih as (A2 & B2 & a2 & b2 & e & hA2 & hB2 & ha2 & hb2).
    pose proof (neg_form_canonical _ _ _ _ _ hh (canonical_sigma i j A B) hT) as hc.
    inversion hc. subst.
    cbn. rewrite e.
    eexists _, _, _, _. split. 1: reflexivity. split. 1: assumption. split. 1: assumption.
    split.
    + eapply rt_trans. 2: exact ha2. apply rt_step. constructor.
    + eapply rt_trans. 2: exact hb2. apply rt_step. constructor.
Qed.

(** Lemma 7.2(2) *)
Lemma peta_pair_inv Γ l i j A B a b v T :
  Γ ⊢< l > pair i j A B a b ⇛η v : T →
  ∃ A'' B'' a'' b'' a1 b1, v = pair i j A'' B'' a'' b'' ∧
    Γ ⊢< lsucc i > A ≡ A'' : Sort i ∧
    Γ ,, (i , A) ⊢< lsucc j > B ≡ B'' : Sort j ∧
    Γ ⊢< i > a ⇛η a1 : A ∧ a'' →h* a1 ∧
    Γ ⊢< j > b ⇛η b1 : B <[ a .. ] ∧ b'' →h* b1.
Proof.
  intros h.
  destruct (peta_inv _ _ _ _ _ h) as (H & c & -> & hH & hc).
  destruct (pc_pair_inv _ _ _ _ _ _ _ _ _ _ hc) as (A1 & B1 & a1 & b1 & -> & hA1 & hB1 & ha1 & hb1 & -> & hT).
  destruct (etas_pair_inv _ _ _ _ _ _ _ _ _ a1 b1 hH hT (peta_conv_sound _ _ _ _ _ hA1)
    (peta_conv_sound _ _ _ _ _ hB1)) as (A'' & B'' & a'' & b'' & e & hA'' & hB'' & ha'' & hb'').
  rewrite e. eauto 15.
Qed.

End InversionIntro.

(** ** Renaming reflects parallel β-reduction (Lemma 7.3)

  The paper states this for the substitution of a variable for a variable. With
  de Bruijn indices, it holds for an arbitrary renaming: renaming neither creates nor
  destroys redexes. *)

Ltac ren_inv :=
  repeat match goal with
  | e : ren_term _ ?s = ?t |- _ =>
    tryif is_var t then fail else (
      destruct s ; cbn in e ; try discriminate ;
      inversion e ; subst ; try clear e
    )
  end.

Theorem pred_beta_ren_reflect ρ s p :
  ρ ⋅ s ⇛β p →
  ∃ s', s ⇛β s' ∧ p = ρ ⋅ s'.
Proof.
  intros h. remember (ρ ⋅ s) as t eqn:e. symmetry in e.
  induction h in ρ, s, e |- *.
  all: ren_inv.
  all: repeat match goal with
  | IH : ∀ ρ s, ren_term ρ s = ren_term ?r ?s0 → _ |- _ =>
    specialize (IH _ _ eq_refl) as (? & ? & ->)
  end.
  all: try solve [ eexists ; split ; [ constructor ; eassumption | reflexivity ] ].
  - (* functional β *)
    eexists. split.
    + eapply pb_beta_app. all: eassumption.
    + rasimpl. reflexivity.
  - (* second recursor β *)
    eexists. split.
    + eapply pb_beta_rec_succ. all: eassumption.
    + asimpl. reflexivity.
Qed.

Lemma subst_var_ren s w :
  s <[ (var w) .. ] = (w .: id) ⋅ s.
Proof.
  rewrite rinstInst'_term. apply ext_term. intros []. all: reflexivity.
Qed.

(** Lemma 7.3 *)
Corollary pred_beta_var_reflect s w p :
  s <[ (var w) .. ] ⇛β p →
  ∃ s', s ⇛β s' ∧ p = s' <[ (var w) .. ].
Proof.
  rewrite subst_var_ren. intros h.
  apply pred_beta_ren_reflect in h as (s' & h & ->).
  exists s'. split. 1: assumption.
  rewrite subst_var_ren. reflexivity.
Qed.

(** ** Absorption of head reduction (Lemma 7.4) *)

Lemma red_head_absorb s r p :
  red_head s r →
  r ⇛β p →
  s ⇛β p.
Proof.
  intros hs hr. destruct hs.
  - apply pred_beta_var_reflect in hr as (r' & hr & ->).
    constructor. 1: assumption. constructor.
  - constructor. assumption.
  - constructor. assumption.
Qed.

(** Lemma 7.4 *)
Lemma absorption s r p :
  s →h* r →
  r ⇛β p →
  s ⇛β p.
Proof.
  intros hs. apply Operators_Properties.clos_rt_rtn1_iff in hs.
  induction hs as [| r1 r hr1 hs ih] in p |- *.
  - auto.
  - intros hr. apply ih. eapply red_head_absorb. all: eassumption.
Qed.

(** ** Commutation of parallel reductions (Theorem 7.6) *)

Lemma PSubst_id Γ :
  ⊢ Γ →
  Γ ⊢s var ⇛η var : Γ.
Proof.
  intros h. apply PSubst_id_conv. apply ctx_conv_refl. assumption.
Qed.

Lemma PSubst_one Γ l A u u' :
  Γ ⊢< l > u ⇛η u' : A →
  Γ ⊢s u .. ⇛η u' .. : Γ ,, (l , A).
Proof.
  intros h. apply ps_scons_alt.
  - apply PSubst_id. eauto using peta_ctx.
  - rasimpl. assumption.
Qed.

Lemma PSubst_two Γ l P n n' r r' :
  Γ ⊢< lzero > n ⇛η n' : Nat →
  Γ ⊢< l > r ⇛η r' : P <[ n .. ] →
  Γ ⊢s (r .: n ..) ⇛η (r' .: n' ..) : Γ ,, (lzero , Nat) ,, (l , P).
Proof.
  intros hn hr. apply ps_scons_alt.
  - apply PSubst_one. assumption.
  - rasimpl. assumption.
Qed.

Section Commutation.

Context `{HI : Injectivity}.

(** Theorem 7.6 *)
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
    destruct (IHh1 _ _ _ _ hA1) as (A3 & hA3 & hA13).
    destruct (IHh2 _ _ _ _ hB1) as (B3 & hB3 & hB13).
    destruct (IHh3 _ _ _ _ hs1) as (s3 & hs3 & hs13).
    eexists. split. 2: constructor ; eassumption.
    eapply peta_conv_ty_sym. 2: eassumption.
    eapply peta_lam_at. 3-5: eassumption.
    all: eapply pred_beta_conv ; [ eauto using peta_typing_l | eassumption ].
  - (* application *)
    destruct (pc_app_inv _ _ _ _ _ _ _ _ _ _ hc) as (A1 & B1 & s1 & u1 & -> & hA1 & hB1 & hs1 & hu1 & -> & hT).
    destruct (IHh1 _ _ _ _ hA1) as (A3 & hA3 & hA13).
    destruct (IHh2 _ _ _ _ hB1) as (B3 & hB3 & hB13).
    destruct (IHh3 _ _ _ _ hs1) as (s3 & hs3 & hs13).
    destruct (IHh4 _ _ _ _ hu1) as (u3 & hu3 & hu13).
    eexists. split. 2: constructor ; eassumption.
    eapply peta_conv_ty_sym. 2: eassumption.
    eapply peta_app_at. 4-7: eassumption.
    all: eapply pred_beta_conv ; [ eauto using peta_typing_l | eassumption ].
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
    destruct (IHh1 _ _ _ _ hA1) as (A3 & hA3 & hA13).
    destruct (IHh2 _ _ _ _ hB1) as (B3 & hB3 & hB13).
    destruct (IHh3 _ _ _ _ ha1) as (a3 & ha3 & ha13).
    destruct (IHh4 _ _ _ _ hb1) as (b3 & hb3 & hb13).
    eexists. split. 2: constructor ; eassumption.
    eapply peta_conv_ty_sym. 2: eassumption.
    eapply peta_pair_at. 4-7: eassumption.
    all: eapply pred_beta_conv ; [ eauto using peta_typing_l | eassumption ].
  - (* first projection *)
    destruct (pc_pi1_inv _ _ _ _ _ _ _ _ _ hc) as (A1 & B1 & s1 & -> & hA1 & hB1 & hs1 & -> & hT).
    destruct (IHh1 _ _ _ _ hA1) as (A3 & hA3 & hA13).
    destruct (IHh2 _ _ _ _ hB1) as (B3 & hB3 & hB13).
    destruct (IHh3 _ _ _ _ hs1) as (s3 & hs3 & hs13).
    eexists. split. 2: constructor ; eassumption.
    eapply peta_conv_ty_sym. 2: eassumption.
    eapply peta_pi1_at. 3-5: eassumption.
    all: eapply pred_beta_conv ; [ eauto using peta_typing_l | eassumption ].
  - (* second projection *)
    destruct (pc_pi2_inv _ _ _ _ _ _ _ _ _ hc) as (A1 & B1 & s1 & -> & hA1 & hB1 & hs1 & -> & hT).
    destruct (IHh1 _ _ _ _ hA1) as (A3 & hA3 & hA13).
    destruct (IHh2 _ _ _ _ hB1) as (B3 & hB3 & hB13).
    destruct (IHh3 _ _ _ _ hs1) as (s3 & hs3 & hs13).
    eexists. split. 2: constructor ; eassumption.
    eapply peta_conv_ty_sym. 2: eassumption.
    eapply peta_pi2_at. 4-6: eassumption.
    all: eapply pred_beta_conv ; [ eauto using peta_typing_l | eassumption ].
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
    destruct (peta_lam_inv _ _ _ _ _ _ _ _ _ hv) as (A'' & B'' & s'' & s1 & -> & _ & _ & hs1 & hs''1).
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
    + constructor. 2: assumption.
      eapply absorption. all: eassumption.
  - (* first projection β *)
    destruct (pc_pi1_inv _ _ _ _ _ _ _ _ _ hc) as (A1 & B1 & v & -> & hA1 & hB1 & hv & -> & hT).
    pose proof (peta_typing_l _ _ _ _ _ hv) as hpair.
    destruct (pair_sigma_inv _ _ _ _ _ _ _ _ _ _ _ hpair) as (<- & <- & hAA & hBB & ha & hb).
    destruct (peta_pair_inv _ _ _ _ _ _ _ _ _ _ hv) as (A'' & B'' & a'' & b'' & a1 & b1 & -> & _ & _ & ha1 & ha''1 & _ & _).
    destruct (IHh _ _ _ _ ha1) as (a3 & ha3 & ha13).
    exists a3. split.
    + eapply peta_conv_ty_sym. 2: eassumption.
      eapply peta_conv_ty. 1: eassumption. apply conv_sym. assumption.
    + constructor. eapply absorption. all: eassumption.
  - (* second projection β *)
    destruct (pc_pi2_inv _ _ _ _ _ _ _ _ _ hc) as (A1 & B1 & v & -> & hA1 & hB1 & hv & -> & hT).
    pose proof (peta_typing_l _ _ _ _ _ hv) as hpair.
    pose proof (peta_typing_l _ _ _ _ _ h') as ht.
    destruct (pi2_pair_typing _ _ _ _ _ _ _ _ _ _ _ _ _ ht) as (_ & hb2 & hT2 & _).
    destruct (pair_sigma_inv _ _ _ _ _ _ _ _ _ _ _ hpair) as (<- & <- & hAA & hBB & ha & hb).
    destruct (peta_pair_inv _ _ _ _ _ _ _ _ _ _ hv) as (A'' & B'' & a'' & b'' & a1 & b1 & -> & _ & _ & _ & _ & hb1 & hb''1).
    destruct (IHh _ _ _ _ hb1) as (b3 & hb3 & hb13).
    exists b3. split.
    + eapply peta_conv_ty_sym. 2: eassumption.
      eapply peta_conv_ty. 1: eassumption.
      apply conv_sym. eapply conv_subst1. 1: eassumption.
      apply conv_refl. assumption.
    + constructor. eapply absorption. all: eassumption.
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
