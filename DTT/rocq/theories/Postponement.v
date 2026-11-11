(** * η-postponement (Section 10) *)

From Stdlib Require Import Utf8 List Arith Lia Relation_Definitions Relation_Operators
  Operators_Properties.
From DTT Require Import core unscoped Util RAsimpl AbstractRewriting Levels.
From DTT Require Simulation.

Module Make (Import L : Levels).

Include Simulation.Make L.


Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

(** ** Complete developments and renamings *)

Lemma cd_app_nolam i j A B t u :
  is_lam t = false →
  cd (app i j A B t u) = app i j (cd A) (cd B) (cd t) (cd u).
Proof.
  destruct t. all: cbn. all: congruence.
Qed.

Lemma cd_pi1_nopair i j A B t :
  is_pair t = false →
  cd (pi1 i j A B t) = pi1 i j (cd A) (cd B) (cd t).
Proof.
  destruct t. all: cbn. all: congruence.
Qed.

Lemma cd_pi2_nopair i j A B t :
  is_pair t = false →
  cd (pi2 i j A B t) = pi2 i j (cd A) (cd B) (cd t).
Proof.
  destruct t. all: cbn. all: congruence.
Qed.

Lemma cd_rec_nonat l P t a b :
  is_nat_intro t = false →
  cd (rec l P t a b) = rec l (cd P) (cd t) (cd a) (cd b).
Proof.
  destruct t. all: cbn. all: congruence.
Qed.

Lemma is_lam_ren ρ t : is_lam (ρ ⋅ t) = is_lam t.
Proof. destruct t. all: reflexivity. Qed.

Lemma is_pair_ren ρ t : is_pair (ρ ⋅ t) = is_pair t.
Proof. destruct t. all: reflexivity. Qed.

Lemma is_nat_intro_ren ρ t : is_nat_intro (ρ ⋅ t) = is_nat_intro t.
Proof. destruct t. all: reflexivity. Qed.

Lemma is_intro_ren ρ t : is_intro (ρ ⋅ t) = is_intro t.
Proof. destruct t. all: reflexivity. Qed.

Lemma cd_ren ρ t :
  cd (ρ ⋅ t) = ρ ⋅ cd t.
Proof.
  induction t in ρ |- *.
  all: try solve [ cbn ; f_equal ; eauto ].
  - (* application *)
    destruct (is_lam t3) eqn:e.
    + destruct t3. all: try discriminate.
      specialize (IHt3 ρ). cbn in IHt3. injection IHt3 as _ _ e'.
      cbn. rewrite e', IHt4. rasimpl. reflexivity.
    + cbn [ren_term]. rewrite !cd_app_nolam. 2: assumption. 2: rewrite is_lam_ren ; assumption.
      cbn. f_equal. all: eauto.
  - (* first projection *)
    destruct (is_pair t3) eqn:e.
    + destruct t3. all: try discriminate.
      specialize (IHt3 ρ). cbn in IHt3. injection IHt3 as _ _ e' _.
      cbn. assumption.
    + cbn [ren_term]. rewrite !cd_pi1_nopair. 2: assumption. 2: rewrite is_pair_ren ; assumption.
      cbn. f_equal. all: eauto.
  - (* second projection *)
    destruct (is_pair t3) eqn:e.
    + destruct t3. all: try discriminate.
      specialize (IHt3 ρ). cbn in IHt3. injection IHt3 as _ _ _ e'.
      cbn. assumption.
    + cbn [ren_term]. rewrite !cd_pi2_nopair. 2: assumption. 2: rewrite is_pair_ren ; assumption.
      cbn. f_equal. all: eauto.
  - (* recursor *)
    destruct (is_nat_intro t2) eqn:e.
    + destruct t2. all: try discriminate.
      * cbn. eauto.
      * specialize (IHt2 ρ). cbn in IHt2. injection IHt2 as e'.
        cbn. rewrite e', IHt1, IHt3, IHt4. asimpl. reflexivity.
    + cbn [ren_term]. rewrite !cd_rec_nonat. 2: assumption. 2: rewrite is_nat_intro_ren ; assumption.
      cbn. f_equal. all: eauto.
Qed.

(** ** Complete developments absorb expansions (Lemma 10.2) *)

Fixpoint last_forms (H : list term) (m : term) : list term :=
  match H with
  | [] => []
  | [h] => if is_intro m then [] else [h]
  | _ :: H' => last_forms H' m
  end.

Lemma last_forms_incl H m :
  incl (last_forms H m) H.
Proof.
  induction H as [| h [| h' H] ih].
  - intros x [].
  - cbn. destruct (is_intro m). 1: intros x []. apply incl_refl.
  - change (last_forms (h :: h' :: H) m) with (last_forms (h' :: H) m).
    intros x hx. right. apply ih. assumption.
Qed.

Lemma neg_forms_incl Γ T H H' :
  neg_forms Γ T H →
  incl H' H →
  neg_forms Γ T H'.
Proof.
  intros hH hi. unfold neg_forms in *. rewrite Forall_forall in *.
  intros x hx. apply hH. apply hi. assumption.
Qed.

Section CdEta.

Context `{HI : Injectivity}.

Lemma cd_conv Γ l t T :
  Γ ⊢< l > t : T →
  Γ ⊢< l > t ≡ cd t : T.
Proof.
  intros h. eapply pred_beta_conv. 1: eassumption. apply pred_beta_cd.
Qed.

Lemma cd_typing Γ l t T :
  Γ ⊢< l > t : T →
  Γ ⊢< l > cd t : T.
Proof.
  intros h. eapply validity_conv_right. apply cd_conv. assumption.
Qed.

Lemma cd_refl Γ l t T :
  Γ ⊢< l > t : T →
  Γ ⊢< l > cd t ≈ cd t : T.
Proof.
  intros h. apply annirr_refl. apply cd_typing. assumption.
Qed.

Lemma cd_neg_conv Γ T h :
  neg Γ T h →
  neg Γ T (cd h) ∧ canonical_conv Γ (cd h) h.
Proof.
  intros hTh. pose proof (neg_inv _ _ _ hTh) as hc.
  destruct hTh as [hh hT]. destruct hh as [i j A B | i j A B | k]. all: cbn in *.
  - destruct hc as [hA hB].
    assert (hA' : Γ ⊢< lsucc i > A ≡ cd A : Sort i) by (apply cd_conv ; assumption).
    assert (hB' : Γ ,, (i , A) ⊢< lsucc j > B ≡ cd B : Sort j) by (apply cd_conv ; assumption).
    split.
    + split. 1: constructor. cbn. eapply conv_trans. 1: eassumption. apply conv_pi'. all: assumption.
    + constructor. 1: apply conv_sym ; assumption.
      eapply conv_conv_ext. 2: eassumption. apply conv_sym. assumption.
  - destruct hc as [hA hB].
    assert (hA' : Γ ⊢< lsucc i > A ≡ cd A : Sort i) by (apply cd_conv ; assumption).
    assert (hB' : Γ ,, (i , A) ⊢< lsucc j > B ≡ cd B : Sort j) by (apply cd_conv ; assumption).
    split.
    + split. 1: constructor. cbn. eapply conv_trans. 1: eassumption. apply conv_sigma'. all: assumption.
    + constructor. 1: apply conv_sym ; assumption.
      eapply conv_conv_ext. 2: eassumption. apply conv_sym. assumption.
  - split. 1: split. 1: constructor. 1: assumption. constructor.
Qed.

(** Lemma 10.2(1) *)
Lemma cd_eta_intro Γ l m T h :
  Γ ⊢< l > m : T →
  neg Γ T h →
  is_intro m = true →
  Γ ⊢< l > cd (eta_exp h m) ≈ cd m : T.
Proof.
  intros hm hTh hi.
  pose proof (neg_inv _ _ _ hTh) as hc.
  destruct (eta_typing _ _ _ _ _ hm hTh) as (-> & _ & _).
  destruct hTh as [hh hT].
  eapply annirr_conv_ty_sym. 2: eassumption.
  eapply type_conv in hm. 2: eassumption.
  destruct hh as [i j C D | i j C D | k]. all: cbn [nlvl eta_exp] in hc, hT, hm |- *.
  all: destruct m. all: try discriminate.
  all: pose proof hm as hm' ; apply type_inv in hm' ; inversion hm' ; subst.
  all: try solve [ exfalso ; eapply injectivity in conv_ty ; [ inversion conv_ty | constructor | constructor ] ].
  - (* λ *)
    destruct hc as [hC hD].
    destruct (lam_pi_inv _ _ _ _ _ _ _ _ _ _ hm) as (<- & <- & hCA & hDB & hr).
    change (cd (lam i j C D (app i j (S ⋅ C) (up_ren S ⋅ D) (S ⋅ lam i j m1 m2 m3) (var 0))))
      with (lam i j (cd C) (cd D) ((cd (up_ren S ⋅ m3)) <[ (var 0) .. ])).
    change (cd (lam i j m1 m2 m3)) with (lam i j (cd m1) (cd m2) (cd m3)).
    rewrite cd_ren, ren_up_subst_var0.
    assert (hCC : Γ ⊢< lsucc i > C ≡ cd C : Sort i) by (apply cd_conv ; assumption).
    eapply ai_lam_at.
    + assumption.
    + apply cd_conv. assumption.
    + eapply conv_trans. 1: exact hCA. apply cd_conv. assumption.
    + eapply conv_trans. 1: exact hDB.
      eapply conv_conv_ext. 2: exact (conv_sym _ _ _ _ _ hCA).
      apply cd_conv. assumption.
    + apply cd_refl. assumption.
  - (* pair *)
    destruct hc as [hC hD].
    destruct (pair_sigma_inv _ _ _ _ _ _ _ _ _ _ _ hm) as (<- & <- & hCA & hDB & ha & hb).
    change (cd (pair i j C D (pi1 i j C D (pair i j m1 m2 m3 m4)) (pi2 i j C D (pair i j m1 m2 m3 m4))))
      with (pair i j (cd C) (cd D) (cd m3) (cd m4)).
    change (cd (pair i j m1 m2 m3 m4)) with (pair i j (cd m1) (cd m2) (cd m3) (cd m4)).
    eapply ai_pair_at.
    + apply cd_conv. assumption.
    + apply cd_conv. assumption.
    + eapply conv_trans. 1: exact hCA. apply cd_conv. assumption.
    + eapply conv_trans. 1: exact hDB.
      eapply conv_conv_ext. 2: exact (conv_sym _ _ _ _ _ hCA).
      apply cd_conv. assumption.
    + apply cd_conv. assumption.
    + apply cd_refl. assumption.
    + apply cd_refl. assumption.
  - (* star *)
    apply annirr_refl. constructor. eauto using validity_ty_ctx.
Qed.

Lemma cd_eta_nointro_eq h m :
  is_neg_canonical h →
  is_intro m = false →
  cd (eta_exp h m) = eta_exp (cd h) (cd m).
Proof.
  intros hh hi. destruct hh as [i j C D | i j C D | k]. all: cbn.
  - rewrite cd_app_nolam.
    + cbn. rewrite !cd_ren. reflexivity.
    + rewrite is_lam_ren. destruct m. all: try reflexivity. discriminate.
  - rewrite cd_pi1_nopair, cd_pi2_nopair. 1: reflexivity.
    all: destruct m ; try reflexivity ; discriminate.
  - reflexivity.
Qed.

(** Lemma 10.2(2) *)
Lemma cd_eta_nointro Γ l m T h :
  Γ ⊢< l > m : T →
  neg Γ T h →
  is_intro m = false →
  cd (eta_exp h m) = eta_exp (cd h) (cd m) ∧
  Γ ⊢< l > cd (eta_exp h m) ≈ eta_exp h (cd m) : T.
Proof.
  intros hm hTh hi.
  assert (e : cd (eta_exp h m) = eta_exp (cd h) (cd m)).
  { apply cd_eta_nointro_eq. 2: assumption. apply hTh. }
  split. 1: assumption.
  rewrite e. destruct (cd_neg_conv _ _ _ hTh) as [hTh' hc].
  eapply annirr_eta_gen. 1: apply hTh'. 2,3: eassumption.
  apply cd_refl. assumption.
Qed.

(** Lemma 10.2(3) *)
Lemma cd_etas Γ l m T H :
  Γ ⊢< l > m : T →
  neg_forms Γ T H →
  Γ ⊢< l > cd (etas H m) ≈ etas (last_forms H m) (cd m) : T.
Proof.
  intros hm hH. induction hH as [| h H hh hH ih].
  - cbn. apply cd_refl. assumption.
  - destruct H as [| h' H].
    + cbn. destruct (is_intro m) eqn:e.
      * apply cd_eta_intro. all: assumption.
      * apply cd_eta_nointro. all: assumption.
    + change (last_forms (h :: h' :: H) m) with (last_forms (h' :: H) m).
      eapply annirr_trans. 2: exact ih.
      cbn [etas]. apply cd_eta_intro. 2: assumption.
      * exact (proj1 (etas_typing _ _ _ _ (h' :: H) hm hH)).
      * apply is_intro_eta. inversion hH. apply H2.
Qed.

(** Lemma 10.2(4), for applications. *)
Lemma etas_pi_lam Γ i j A B H m :
  neg_forms Γ (Pi i j A B) H →
  H ≠ [] →
  is_lam (etas H m) = true.
Proof.
  intros hH hne. destruct hH as [| h H hh hH]. 1: contradiction.
  pose proof (neg_canonical _ _ _ _ _ hh (canonical_pi i j A B)
    (conv_refl _ _ _ _ (validity_conv_left _ _ _ _ _ (proj2 hh)))) as hc.
  inversion hc. subst. reflexivity.
Qed.

Lemma cd_app_etas Γ i j A B H m q :
  Γ ⊢< lmax i j > m : Pi i j A B →
  neg_forms Γ (Pi i j A B) H →
  Γ ⊢< i > q : A →
  Γ ⊢< j > cd (app i j A B (etas H m) q) ≈ cd (app i j A B m q) : B <[ q .. ] ∧
  (is_lam m = true → cd (app i j A B (etas H m) q) = cd (app i j A B m q)).
Proof.
  intros hm hH hq.
  pose proof (validity_ty_ty _ _ _ _ hm) as hPi.
  destruct (pi_ty_inv _ _ _ _ _ _ hPi) as (_ & hA & hB).
  assert (happ : Γ ⊢< j > app i j A B m q : B <[ q .. ]) by (econstructor ; eassumption).
  induction hH as [| h H hh hH ih].
  - cbn. split. 2: reflexivity. apply cd_refl. assumption.
  - pose proof (neg_canonical _ _ _ _ _ hh (canonical_pi i j A B)
      (conv_refl _ _ _ _ hPi)) as hc.
    inversion hc. subst. cbn [etas eta_exp].
    destruct (is_lam (etas H m)) eqn:e.
    + remember (etas H m) as w eqn:ew. destruct w. all: try discriminate.
      assert (eq : cd (app i j A B (lam i j A' B' (app i j (S ⋅ A') (up_ren S ⋅ B')
          (S ⋅ lam l l0 w1 w2 w3) (var 0))) q) = cd (app i j A B (lam l l0 w1 w2 w3) q)).
      { cbn. rewrite cd_ren, ren_up_subst_var0. reflexivity. }
      rewrite eq. assumption.
    + destruct H as [| h' H].
      2:{ exfalso. erewrite etas_pi_lam in e. 1: discriminate. 1: eassumption. discriminate. }
      cbn in e |- *. rewrite cd_app_nolam.
      2:{ rewrite is_lam_ren. assumption. }
      cbn. rewrite !cd_ren. rewrite (cd_app_nolam _ _ _ _ m) by assumption.
      split. 2: intros e' ; congruence.
      asimpl. rewrite !subst_var0_shift. rasimpl.
      assert (hBc : Γ ,, (i , A) ⊢< lsucc j > B ≡ cd B' : Sort j).
      { eapply conv_trans. 1: eassumption.
        apply cd_conv. eapply validity_conv_right. eassumption. }
      eapply ai_app_at.
      * eapply conv_trans. 1: eassumption. apply cd_conv. eauto using validity_conv_right.
      * assumption.
      * apply cd_conv. assumption.
      * apply cd_conv. assumption.
      * apply cd_conv. assumption.
      * apply cd_refl. assumption.
      * apply cd_refl. assumption.
Qed.

(** Lemma 10.2(4), for projections. *)
Lemma etas_sigma_pair Γ i j A B H m :
  neg_forms Γ (Sigma i j A B) H →
  H ≠ [] →
  is_pair (etas H m) = true.
Proof.
  intros hH hne. destruct hH as [| h H hh hH]. 1: contradiction.
  pose proof (neg_canonical _ _ _ _ _ hh (canonical_sigma i j A B)
    (conv_refl _ _ _ _ (validity_conv_left _ _ _ _ _ (proj2 hh)))) as hc.
  inversion hc. subst. reflexivity.
Qed.

Lemma cd_pi1_etas Γ i j A B H m :
  Γ ⊢< lmax i j > m : Sigma i j A B →
  neg_forms Γ (Sigma i j A B) H →
  Γ ⊢< i > cd (pi1 i j A B (etas H m)) ≈ cd (pi1 i j A B m) : A ∧
  (is_pair m = true → cd (pi1 i j A B (etas H m)) = cd (pi1 i j A B m)).
Proof.
  intros hm hH.
  pose proof (validity_ty_ty _ _ _ _ hm) as hSig.
  destruct (sigma_ty_inv _ _ _ _ _ _ hSig) as (_ & hA & hB).
  assert (hp : Γ ⊢< i > pi1 i j A B m : A) by (econstructor ; eassumption).
  induction hH as [| h H hh hH ih].
  - cbn. split. 2: reflexivity. apply cd_refl. assumption.
  - pose proof (neg_canonical _ _ _ _ _ hh (canonical_sigma i j A B)
      (conv_refl _ _ _ _ hSig)) as hc.
    inversion hc. subst. cbn [etas eta_exp].
    change (cd (pi1 i j A B (pair i j A' B' (pi1 i j A' B' (etas H m)) (pi2 i j A' B' (etas H m)))))
      with (cd (pi1 i j A' B' (etas H m))).
    destruct (is_pair (etas H m)) eqn:e.
    + remember (etas H m) as w eqn:ew. destruct w. all: try discriminate.
      change (cd (pi1 i j A' B' (pair l l0 w1 w2 w3 w4))) with (cd w3).
      change (cd w3) with (cd (pi1 i j A B (pair l l0 w1 w2 w3 w4))).
      assumption.
    + destruct H as [| h' H].
      2:{ exfalso. erewrite etas_sigma_pair in e. 1: discriminate. 1: eassumption. discriminate. }
      cbn in e |- *. rewrite !cd_pi1_nopair by assumption.
      split. 2: intros e' ; congruence.
      eapply ai_pi1_at.
      * eapply conv_trans. 1: eassumption. apply cd_conv. eauto using validity_conv_right.
      * eapply conv_trans. 1: eassumption. apply cd_conv. eauto using validity_conv_right.
      * apply cd_conv. assumption.
      * apply cd_conv. assumption.
      * apply cd_refl. assumption.
Qed.

Lemma cd_pi2_etas Γ i j A B H m :
  Γ ⊢< lmax i j > m : Sigma i j A B →
  neg_forms Γ (Sigma i j A B) H →
  Γ ⊢< j > cd (pi2 i j A B (etas H m)) ≈ cd (pi2 i j A B m) : B <[ (pi1 i j A B m) .. ] ∧
  (is_pair m = true → cd (pi2 i j A B (etas H m)) = cd (pi2 i j A B m)).
Proof.
  intros hm hH.
  pose proof (validity_ty_ty _ _ _ _ hm) as hSig.
  destruct (sigma_ty_inv _ _ _ _ _ _ hSig) as (_ & hA & hB).
  assert (hp : Γ ⊢< j > pi2 i j A B m : B <[ (pi1 i j A B m) .. ]) by (econstructor ; eassumption).
  induction hH as [| h H hh hH ih].
  - cbn. split. 2: reflexivity. apply cd_refl. assumption.
  - pose proof (neg_canonical _ _ _ _ _ hh (canonical_sigma i j A B)
      (conv_refl _ _ _ _ hSig)) as hc.
    inversion hc. subst. cbn [etas eta_exp].
    change (cd (pi2 i j A B (pair i j A' B' (pi1 i j A' B' (etas H m)) (pi2 i j A' B' (etas H m)))))
      with (cd (pi2 i j A' B' (etas H m))).
    destruct (is_pair (etas H m)) eqn:e.
    + remember (etas H m) as w eqn:ew. destruct w. all: try discriminate.
      change (cd (pi2 i j A' B' (pair l l0 w1 w2 w3 w4))) with (cd w4).
      change (cd w4) with (cd (pi2 i j A B (pair l l0 w1 w2 w3 w4))).
      assumption.
    + destruct H as [| h' H].
      2:{ exfalso. erewrite etas_sigma_pair in e. 1: discriminate. 1: eassumption. discriminate. }
      cbn in e |- *. rewrite !cd_pi2_nopair by assumption.
      split. 2: intros e' ; congruence.
      eapply ai_pi2_at.
      * eapply conv_trans. 1: eassumption. apply cd_conv. eauto using validity_conv_right.
      * eapply conv_trans. 1: eassumption. apply cd_conv. eauto using validity_conv_right.
      * apply cd_conv. assumption.
      * apply cd_conv. assumption.
      * apply cd_conv. assumption.
      * apply cd_refl. assumption.
Qed.

End CdEta.

(** ** Parallel η-postponement (Theorem 10.3) *)

Fixpoint size (t : term) : nat :=
  match t with
  | var _ | Sort _ | Unit _ | star _ | Nat | zero => 1
  | Pi _ _ A B | Sigma _ _ A B => S (size A + size B)
  | lam _ _ A B t => S (size A + size B + size t)
  | app _ _ A B t u => S (size A + size B + size t + size u)
  | pair _ _ A B a b => S (size A + size B + size a + size b)
  | pi1 _ _ A B t | pi2 _ _ A B t => S (size A + size B + size t)
  | succ t => S (size t)
  | rec _ P t a b => S (size P + size t + size a + size b)
  end.

Section ParallelPostponement.

Context `{HI : Injectivity}.

(** The final step: the expansions of [H] are absorbed by complete developments, up to
  the last one. *)
Lemma postpone_finish Γ l t c T H wc :
  Γ ⊢< l > c : T →
  neg_forms Γ T H →
  Γ ⊢< l > cd t ⇛η wc : T →
  Γ ⊢< l > wc ≈ cd c : T →
  ∃ w, Γ ⊢< l > cd t ⇛η w : T ∧ Γ ⊢< l > w ≈ cd (etas H c) : T.
Proof.
  intros hc hH h1 h2.
  assert (hH' : neg_forms Γ T (last_forms H c)).
  { eapply neg_forms_incl. 1: eassumption. apply last_forms_incl. }
  exists (etas (last_forms H c) wc). split.
  - apply peta_stack_r. all: assumption.
  - eapply annirr_trans.
    + apply annirr_etas. all: eassumption.
    + apply annirr_sym. apply cd_etas. all: assumption.
Qed.

Lemma pcong_shape Γ l t c T :
  pcong Γ l t c T →
  is_lam c = is_lam t ∧ is_pair c = is_pair t ∧ is_nat_intro c = is_nat_intro t.
Proof.
  intros h. destruct h. all: auto.
Qed.

Lemma peta_cd_core n :
  ∀ Γ l t t1 T,
    Γ ⊢< l > t ⇛η t1 : T →
    size t < n →
    ∃ w, Γ ⊢< l > cd t ⇛η w : T ∧ Γ ⊢< l > w ≈ cd t1 : T.
Proof.
  induction n as [| n IH]. 1: intros ; lia.
  intros Γ l t t1 T h hsize.
  destruct (peta_inv _ _ _ _ _ h) as (H & c & -> & hH & hc).
  enough (hw : ∃ wc, Γ ⊢< l > cd t ⇛η wc : T ∧ Γ ⊢< l > wc ≈ cd c : T) by (
    destruct hw as (wc & hw1 & hw2) ;
    eapply postpone_finish ; [ eapply peta_typing_r ; eapply pcong_peta ; eassumption | eassumption .. ]).
  pose proof (pcong_shape _ _ _ _ _ hc) as (shl & shp & shn).
  destruct t.
  all: try solve [
    pose proof (pc_atom_inv _ _ _ _ _ hc) as e ; cbn in e ; subst ; cbn ;
    eexists ; split ; [ eapply pcong_peta ; eassumption
                      | apply annirr_refl ; eapply peta_typing_r ; eapply pcong_peta ; eassumption ] ].
  all: cbn in hsize.
  - (* Π *)
    destruct (pc_pi_inv _ _ _ _ _ _ _ _ hc) as (A1 & B1 & -> & hA1 & hB1 & -> & hT).
    destruct (IH _ _ _ _ _ hA1 ltac:(cbn in hsize ; lia)) as (wA & hwA & hwA').
    destruct (IH _ _ _ _ _ hB1 ltac:(cbn in hsize ; lia)) as (wB & hwB & hwB').
    pose proof (peta_typing_l _ _ _ _ _ hA1) as hA.
    exists (Pi l0 l1 wA wB). split.
    + cbn. eapply peta_conv_ty_sym. 2: exact hT.
      eapply peta_pi_at. 2,3: eassumption. apply cd_conv. assumption.
    + cbn. eapply annirr_conv_ty_sym. 2: exact hT.
      eapply ai_pi_at. 2,3: eassumption.
      eapply conv_trans. 1: (apply cd_conv ; eassumption). apply peta_conv_sound. assumption.
  - (* λ *)
    destruct (pc_lam_inv _ _ _ _ _ _ _ _ _ hc) as (A1 & B1 & s1 & -> & hA1 & hB1 & hs1 & -> & hT).
    destruct (IH _ _ _ _ _ hs1 ltac:(cbn in hsize ; lia)) as (ws & hws & hws').
    pose proof (peta_typing_l _ _ _ _ _ hA1) as hA.
    pose proof (peta_typing_l _ _ _ _ _ hB1) as hB.
    exists (lam l0 l1 (cd t1) (cd t2) ws). split.
    + cbn. eapply peta_conv_ty_sym. 2: exact hT.
      eapply peta_lam_at. 5: eassumption.
      all: first [ apply cd_conv ; assumption | apply peta_refl ; apply cd_typing ; assumption ].
    + cbn. eapply annirr_conv_ty_sym. 2: exact hT.
      eapply ai_lam_at. 5: eassumption.
      1,2: apply cd_conv ; assumption.
      all: eapply conv_trans ; [ apply peta_conv_sound ; eassumption | apply cd_conv ; eapply peta_typing_r ; eassumption ].
  - (* application *)
    destruct (pc_app_inv _ _ _ _ _ _ _ _ _ _ hc) as (A1 & B1 & s1 & q1 & -> & hA1 & hB1 & hs1 & hq1 & -> & hT).
    pose proof (peta_typing_l _ _ _ _ _ hA1) as hA.
    pose proof (peta_typing_l _ _ _ _ _ hB1) as hB.
    pose proof (peta_typing_l _ _ _ _ _ hq1) as hq.
    assert (hAA : Γ ⊢< lsucc l0 > t1 ≡ A1 : Sort l0) by (apply peta_conv_sound ; assumption).
    assert (hBB : Γ ,, (l0, t1) ⊢< lsucc l1 > t2 ≡ B1 : Sort l1) by (apply peta_conv_sound ; assumption).
    assert (hqq : Γ ⊢< l0 > t4 ≡ q1 : t1) by (apply peta_conv_sound ; assumption).
    assert (hPi : Γ ⊢< lsucc (lmax l0 l1) > Pi l0 l1 t1 t2 ≡ Pi l0 l1 A1 B1 : Sort (lmax l0 l1)).
    { apply conv_pi'. all: assumption. }
    destruct (peta_inv _ _ _ _ _ hs1) as (K & d & -> & hK & hd).
    pose proof (pcong_shape _ _ _ _ _ hd) as (dl & _ & _).
    assert (hd' : Γ ⊢< lmax l0 l1 > d : Pi l0 l1 A1 B1).
    { eapply type_conv. 2: eassumption. eapply peta_typing_r. eapply pcong_peta. eassumption. }
    assert (hK' : neg_forms Γ (Pi l0 l1 A1 B1) K) by (eapply neg_forms_conv ; eassumption).
    assert (hq1' : Γ ⊢< l0 > q1 : A1).
    { eapply type_conv. 2: eassumption. eapply peta_typing_r. eassumption. }
    destruct (cd_app_etas _ _ _ _ _ _ _ _ hd' hK' hq1') as (hcd & hcd_eq).
    destruct (IH _ _ _ _ _ hq1 ltac:(cbn in hsize ; lia)) as (wq & hwq & hwq').
    assert (hTB : Γ ⊢< lsucc l1 > T ≡ B1 <[ q1 .. ] : Sort l1).
    { eapply conv_trans. 1: eassumption. eapply conv_subst1. all: eassumption. }
    destruct (is_lam t3) eqn:e.
    + (* functional β-redex *)
      destruct t3. all: try discriminate.
      destruct (pc_lam_inv _ _ _ _ _ _ _ _ _ hd) as (A2 & B2 & p1 & -> & hA2 & hB2 & hp1 & _ & _).
      pose proof (peta_typing_l _ _ _ _ _ hs1) as hlam.
      destruct (lam_pi_inv _ _ _ _ _ _ _ _ _ _ hlam) as (<- & <- & hAA' & hBB' & _).
      destruct (IH _ _ _ _ _ hp1 ltac:(cbn in hsize ; lia)) as (wp & hwp & hwp').
      rewrite (hcd_eq eq_refl).
      exists (wp <[ wq .. ]). split.
      * change (cd (app l0 l1 t1 t2 (lam l0 l1 t3_1 t3_2 t3_3) t4))
          with ((cd t3_3) <[ (cd t4) .. ]).
        eapply peta_conv_ty_sym. 2: exact hT.
        eapply peta_conv_ty.
        -- eapply peta_subst. 1: exact hwp.
           ++ eauto using peta_ctx.
           ++ apply PSubst_one. eapply peta_conv_ty. 1: exact hwq. exact hAA'.
        -- cbn. eapply conv_subst1. 1: (apply conv_sym ; exact hBB').
           apply conv_sym. apply cd_conv. assumption.
      * change (cd (app l0 l1 A1 B1 (lam l0 l1 A2 B2 p1) q1)) with ((cd p1) <[ (cd q1) .. ]).
        eapply annirr_conv_ty_sym. 2: exact hT.
        eapply annirr_conv_ty.
        -- eapply annirr_subst. 1: exact hwp'.
           ++ eauto using annirr_ctx.
           ++ apply AISubst_one. eapply annirr_conv_ty. 1: exact hwq'. exact hAA'.
        -- cbn. eapply conv_subst1. 1: (apply conv_sym ; exact hBB').
           eapply conv_trans. 1: (apply conv_sym ; apply peta_conv_sound ; exact hwq).
           apply conv_sym. apply cd_conv. assumption.
    + (* other applications *)
      rewrite cd_app_nolam by assumption.
      assert (hs : Γ ⊢< lmax l0 l1 > t3 ⇛η d : Pi l0 l1 t1 t2) by (eapply pcong_peta ; eassumption).
      destruct (IH _ _ _ _ _ hs ltac:(cbn in hsize ; lia)) as (ws & hws & hws').
      exists (app l0 l1 (cd t1) (cd t2) ws wq). split.
      * eapply peta_conv_ty_sym. 2: exact hT.
        eapply peta_app_at. 6,7: eassumption.
        all: first [ apply cd_conv ; assumption | apply peta_refl ; apply cd_typing ; assumption ].
      * eapply annirr_trans. 2: (apply annirr_sym ; eapply annirr_conv_ty_sym ; [ exact hcd | exact hTB ]).
        rewrite (cd_app_nolam _ _ _ _ d) by congruence.
        eapply annirr_conv_ty_sym. 2: exact hT.
        eapply ai_app_at. 6,7: eassumption.
        1,2: apply cd_conv ; assumption.
        1,2: eapply conv_trans ; [ eassumption | apply cd_conv ; eauto using validity_conv_right ].
        eapply conv_trans. 1: (apply cd_conv ; eassumption). apply peta_conv_sound. assumption.
  - (* Σ *)
    destruct (pc_sigma_inv _ _ _ _ _ _ _ _ hc) as (A1 & B1 & -> & hA1 & hB1 & -> & hT).
    destruct (IH _ _ _ _ _ hA1 ltac:(cbn in hsize ; lia)) as (wA & hwA & hwA').
    destruct (IH _ _ _ _ _ hB1 ltac:(cbn in hsize ; lia)) as (wB & hwB & hwB').
    pose proof (peta_typing_l _ _ _ _ _ hA1) as hA.
    exists (Sigma l0 l1 wA wB). split.
    + cbn. eapply peta_conv_ty_sym. 2: exact hT.
      eapply peta_sigma_at. 2,3: eassumption. apply cd_conv. assumption.
    + cbn. eapply annirr_conv_ty_sym. 2: exact hT.
      eapply ai_sigma_at. 2,3: eassumption.
      eapply conv_trans. 1: (apply cd_conv ; eassumption). apply peta_conv_sound. assumption.
  - (* pair *)
    destruct (pc_pair_inv _ _ _ _ _ _ _ _ _ _ hc) as (A1 & B1 & a1 & b1 & -> & hA1 & hB1 & ha1 & hb1 & -> & hT).
    destruct (IH _ _ _ _ _ ha1 ltac:(cbn in hsize ; lia)) as (wa & hwa & hwa').
    destruct (IH _ _ _ _ _ hb1 ltac:(cbn in hsize ; lia)) as (wb & hwb & hwb').
    pose proof (peta_typing_l _ _ _ _ _ hA1) as hA.
    pose proof (peta_typing_l _ _ _ _ _ hB1) as hB.
    pose proof (peta_typing_l _ _ _ _ _ ha1) as ha.
    exists (pair l0 l1 (cd t1) (cd t2) wa wb). split.
    + cbn. eapply peta_conv_ty_sym. 2: exact hT.
      eapply peta_pair_at. 6,7: eassumption.
      all: first [ apply cd_conv ; assumption | apply peta_refl ; apply cd_typing ; assumption ].
    + cbn. eapply annirr_conv_ty_sym. 2: exact hT.
      eapply ai_pair_at. 6,7: eassumption.
      1,2: apply cd_conv ; assumption.
      1,2: eapply conv_trans ; [ apply peta_conv_sound ; eassumption | apply cd_conv ; eapply peta_typing_r ; eassumption ].
      eapply conv_trans. 1: (apply cd_conv ; eassumption). apply peta_conv_sound. assumption.
  - (* first projection *)
    destruct (pc_pi1_inv _ _ _ _ _ _ _ _ _ hc) as (A1 & B1 & s1 & -> & hA1 & hB1 & hs1 & -> & hT).
    pose proof (peta_typing_l _ _ _ _ _ hA1) as hA.
    pose proof (peta_typing_l _ _ _ _ _ hB1) as hB.
    assert (hAA : Γ ⊢< lsucc l0 > t1 ≡ A1 : Sort l0) by (apply peta_conv_sound ; assumption).
    assert (hBB : Γ ,, (l0, t1) ⊢< lsucc l1 > t2 ≡ B1 : Sort l1) by (apply peta_conv_sound ; assumption).
    assert (hSig : Γ ⊢< lsucc (lmax l0 l1) > Sigma l0 l1 t1 t2 ≡ Sigma l0 l1 A1 B1 : Sort (lmax l0 l1)).
    { apply conv_sigma'. all: assumption. }
    destruct (peta_inv _ _ _ _ _ hs1) as (K & d & -> & hK & hd).
    pose proof (pcong_shape _ _ _ _ _ hd) as (_ & dp & _).
    assert (hd' : Γ ⊢< lmax l0 l1 > d : Sigma l0 l1 A1 B1).
    { eapply type_conv. 2: eassumption. eapply peta_typing_r. eapply pcong_peta. eassumption. }
    assert (hK' : neg_forms Γ (Sigma l0 l1 A1 B1) K) by (eapply neg_forms_conv ; eassumption).
    destruct (cd_pi1_etas _ _ _ _ _ _ _ hd' hK') as (hcd & hcd_eq).
    assert (hTA : Γ ⊢< lsucc l0 > T ≡ A1 : Sort l0) by (eapply conv_trans ; eassumption).
    destruct (is_pair t3) eqn:e.
    + (* projection of a pair *)
      destruct t3. all: try discriminate.
      destruct (pc_pair_inv _ _ _ _ _ _ _ _ _ _ hd) as (A2 & B2 & a1 & b1 & -> & hA2 & hB2 & ha1 & hb1 & _ & _).
      pose proof (peta_typing_l _ _ _ _ _ hs1) as hpair.
      destruct (pair_sigma_inv _ _ _ _ _ _ _ _ _ _ _ hpair) as (<- & <- & hAA' & hBB' & _ & _).
      destruct (IH _ _ _ _ _ ha1 ltac:(cbn in hsize ; lia)) as (wa & hwa & hwa').
      rewrite (hcd_eq eq_refl).
      exists wa. split.
      * change (cd (pi1 l0 l1 t1 t2 (pair l0 l1 t3_1 t3_2 t3_3 t3_4))) with (cd t3_3).
        eapply peta_conv_ty_sym. 2: exact hT.
        eapply peta_conv_ty. 1: eassumption. apply conv_sym. assumption.
      * change (cd (pi1 l0 l1 A1 B1 (pair l0 l1 A2 B2 a1 b1))) with (cd a1).
        eapply annirr_conv_ty_sym. 2: exact hT.
        eapply annirr_conv_ty. 1: eassumption. apply conv_sym. assumption.
    + (* other projections *)
      rewrite cd_pi1_nopair by assumption.
      assert (hs : Γ ⊢< lmax l0 l1 > t3 ⇛η d : Sigma l0 l1 t1 t2) by (eapply pcong_peta ; eassumption).
      destruct (IH _ _ _ _ _ hs ltac:(cbn in hsize ; lia)) as (ws & hws & hws').
      exists (pi1 l0 l1 (cd t1) (cd t2) ws). split.
      * eapply peta_conv_ty_sym. 2: exact hT.
        eapply peta_pi1_at. 5: eassumption.
        all: first [ apply cd_conv ; assumption | apply peta_refl ; apply cd_typing ; assumption ].
      * eapply annirr_trans. 2: (apply annirr_sym ; eapply annirr_conv_ty_sym ; [ exact hcd | exact hTA ]).
        rewrite (cd_pi1_nopair _ _ _ _ d) by congruence.
        eapply annirr_conv_ty_sym. 2: exact hT.
        eapply ai_pi1_at. 5: eassumption.
        1,2: apply cd_conv ; assumption.
        all: eapply conv_trans ; [ eassumption | apply cd_conv ; eauto using validity_conv_right ].
  - (* second projection *)
    destruct (pc_pi2_inv _ _ _ _ _ _ _ _ _ hc) as (A1 & B1 & s1 & -> & hA1 & hB1 & hs1 & -> & hT).
    pose proof (peta_typing_l _ _ _ _ _ hA1) as hA.
    pose proof (peta_typing_l _ _ _ _ _ hB1) as hB.
    pose proof (peta_typing_l _ _ _ _ _ hs1) as hs0.
    assert (hAA : Γ ⊢< lsucc l0 > t1 ≡ A1 : Sort l0) by (apply peta_conv_sound ; assumption).
    assert (hBB : Γ ,, (l0, t1) ⊢< lsucc l1 > t2 ≡ B1 : Sort l1) by (apply peta_conv_sound ; assumption).
    assert (hSig : Γ ⊢< lsucc (lmax l0 l1) > Sigma l0 l1 t1 t2 ≡ Sigma l0 l1 A1 B1 : Sort (lmax l0 l1)).
    { apply conv_sigma'. all: assumption. }
    destruct (peta_inv _ _ _ _ _ hs1) as (K & d & -> & hK & hd).
    pose proof (pcong_shape _ _ _ _ _ hd) as (_ & dp & _).
    assert (hsd : Γ ⊢< lmax l0 l1 > t3 ⇛η d : Sigma l0 l1 t1 t2) by (eapply pcong_peta ; eassumption).
    assert (hd' : Γ ⊢< lmax l0 l1 > d : Sigma l0 l1 A1 B1).
    { eapply type_conv. 2: eassumption. eapply peta_typing_r. eassumption. }
    assert (hK' : neg_forms Γ (Sigma l0 l1 A1 B1) K) by (eapply neg_forms_conv ; eassumption).
    destruct (cd_pi2_etas _ _ _ _ _ _ _ hd' hK') as (hcd & hcd_eq).
    assert (hp : Γ ⊢< l0 > pi1 l0 l1 t1 t2 t3 ≡ pi1 l0 l1 A1 B1 d : t1).
    { econstructor. 1-3: assumption. apply peta_conv_sound. assumption. }
    assert (hTB : Γ ⊢< lsucc l1 > T ≡ B1 <[ (pi1 l0 l1 A1 B1 d) .. ] : Sort l1).
    { eapply conv_trans. 1: eassumption. eapply conv_subst1. all: eassumption. }
    destruct (is_pair t3) eqn:e.
    + (* projection of a pair *)
      destruct t3. all: try discriminate.
      destruct (pc_pair_inv _ _ _ _ _ _ _ _ _ _ hd) as (A2 & B2 & a1 & b1 & -> & hA2 & hB2 & ha1 & hb1 & _ & _).
      destruct (pair_sigma_inv _ _ _ _ _ _ _ _ _ _ _ hs0) as (<- & <- & hAA' & hBB' & ha0 & _).
      destruct (IH _ _ _ _ _ hb1 ltac:(cbn in hsize ; lia)) as (wb & hwb & hwb').
      rewrite (hcd_eq eq_refl).
      assert (hTb : Γ ⊢< lsucc l1 > T ≡ t3_2 <[ t3_3 .. ] : Sort l1).
      { destruct (pi2_pair_typing _ _ _ _ _ _ _ _ _ _ _ _ _ (peta_typing_l _ _ _ _ _ h))
          as (_ & _ & hT' & _).
        eapply conv_trans. 1: exact hT'. eapply conv_subst1. 1: exact hBB'.
        apply conv_refl. exact ha0. }
      exists wb. split.
      * change (cd (pi2 l0 l1 t1 t2 (pair l0 l1 t3_1 t3_2 t3_3 t3_4))) with (cd t3_4).
        eapply peta_conv_ty_sym. all: eassumption.
      * change (cd (pi2 l0 l1 A1 B1 (pair l0 l1 A2 B2 a1 b1))) with (cd b1).
        eapply annirr_conv_ty_sym. all: eassumption.
    + (* other projections *)
      rewrite cd_pi2_nopair by assumption.
      destruct (IH _ _ _ _ _ hsd ltac:(cbn in hsize ; lia)) as (ws & hws & hws').
      exists (pi2 l0 l1 (cd t1) (cd t2) ws). split.
      * eapply peta_conv_ty_sym. 2: exact hT.
        eapply peta_pi2_at. 6: eassumption.
        all: first [ apply cd_conv ; assumption | apply peta_refl ; apply cd_typing ; assumption ].
      * eapply annirr_trans. 2: (apply annirr_sym ; eapply annirr_conv_ty_sym ; [ exact hcd | exact hTB ]).
        rewrite (cd_pi2_nopair _ _ _ _ d) by congruence.
        eapply annirr_conv_ty_sym. 2: exact hT.
        eapply ai_pi2_at. 6: eassumption.
        1,2: apply cd_conv ; assumption.
        1,2: eapply conv_trans ; [ eassumption | apply cd_conv ; eauto using validity_conv_right ].
        eapply conv_trans. 1: (apply cd_conv ; eassumption). apply peta_conv_sound. assumption.
  - (* successor *)
    destruct (pc_succ_inv _ _ _ _ _ hc) as (s1 & -> & hs1 & -> & hT).
    destruct (IH _ _ _ _ _ hs1 ltac:(cbn in hsize ; lia)) as (ws & hws & hws').
    exists (succ ws). split.
    + cbn. eapply peta_conv_ty_sym. 2: exact hT. constructor. assumption.
    + cbn. eapply annirr_conv_ty_sym. 2: exact hT. constructor. assumption.
  - (* recursor *)
    destruct (pc_rec_inv _ _ _ _ _ _ _ _ _ hc) as (P1 & n1 & a1 & b1 & -> & hP1 & hn1 & ha1 & hb1 & -> & hT).
    pose proof (peta_typing_l _ _ _ _ _ hP1) as hP.
    pose proof (peta_typing_l _ _ _ _ _ hn1) as hn.
    destruct (IH _ _ _ _ _ hP1 ltac:(cbn in hsize ; lia)) as (wP & hwP & hwP').
    destruct (IH _ _ _ _ _ ha1 ltac:(cbn in hsize ; lia)) as (wa & hwa & hwa').
    destruct (IH _ _ _ _ _ hb1 ltac:(cbn in hsize ; lia)) as (wb & hwb & hwb').
    assert (hPw : Γ ,, (lzero , Nat) ⊢< lsucc l0 > t1 ≡ wP : Sort l0).
    { eapply conv_trans. 1: (apply cd_conv ; eassumption). apply peta_conv_sound. assumption. }
    destruct (is_nat_intro t2) eqn:e.
    + destruct t2. all: try discriminate.
      * (* zero *)
        rewrite (peta_zero_inv _ _ _ _ hn1).
        exists wa. split.
        -- change (cd (rec l0 t1 zero t3 t4)) with (cd t3).
           eapply peta_conv_ty_sym. all: eassumption.
        -- change (cd (rec l0 P1 zero a1 b1)) with (cd a1).
           eapply annirr_conv_ty_sym. all: eassumption.
      * (* successor *)
        destruct (peta_succ_inv _ _ _ _ _ hn1) as (m1 & -> & hm1).
        destruct (IH _ _ _ _ _ hm1 ltac:(cbn in hsize ; lia)) as (wm & hwm & hwm').
        pose proof (peta_typing_l _ _ _ _ _ hm1) as hm.
        assert (hmw : Γ ⊢< lzero > t2 ≡ wm : Nat).
        { eapply conv_trans. 1: (apply cd_conv ; eassumption). apply peta_conv_sound. assumption. }
        assert (hrec : Γ ⊢< l0 > rec l0 (cd t1) (cd t2) (cd t3) (cd t4) ⇛η rec l0 wP wm wa wb : t1 <[ t2 .. ]).
        { eapply peta_rec_at. 3-6: eassumption. all: apply cd_conv ; assumption. }
        assert (hrec' : Γ ⊢< l0 > rec l0 wP wm wa wb ≈ rec l0 (cd P1) (cd m1) (cd a1) (cd b1) : t1 <[ t2 .. ]).
        { eapply ai_rec_at. 3-6: eassumption. all: assumption. }
        exists (wb <[ (rec l0 wP wm wa wb) .: wm .. ]). split.
        -- change (cd (rec l0 t1 (succ t2) t3 t4))
             with ((cd t4) <[ (rec l0 (cd t1) (cd t2) (cd t3) (cd t4)) .: (cd t2) .. ]).
           eapply peta_conv_ty_sym. 2: exact hT.
           eapply peta_conv_ty.
           ++ eapply peta_subst. 1: eassumption.
              ** eauto using peta_ctx.
              ** eapply PSubst_two. 1: eassumption.
                 eapply peta_conv_ty. 1: eassumption.
                 eapply conv_sort_refl_subst1. 1: eassumption. apply cd_conv. assumption.
           ++ unfold psucc. asimpl. eapply conv_sort_refl_subst1. 1: eassumption.
              constructor. apply conv_sym. apply cd_conv. assumption.
        -- change (cd (rec l0 P1 (succ m1) a1 b1))
             with ((cd b1) <[ (rec l0 (cd P1) (cd m1) (cd a1) (cd b1)) .: (cd m1) .. ]).
           eapply annirr_conv_ty_sym. 2: exact hT.
           eapply annirr_conv_ty.
           ++ eapply annirr_subst. 1: eassumption.
              ** eauto using annirr_ctx.
              ** eapply AISubst_two. 1: eassumption.
                 eapply annirr_conv_ty. 1: eassumption.
                 eapply conv_sort_refl_subst1. all: eassumption.
           ++ unfold psucc. asimpl. eapply conv_sort_refl_subst1. 1: eassumption.
              constructor. apply conv_sym. assumption.
    + (* other recursors *)
      rewrite cd_rec_nonat by assumption.
      destruct (IH _ _ _ _ _ hn1 ltac:(cbn in hsize ; lia)) as (wn & hwn & hwn').
      exists (rec l0 wP wn wa wb). split.
      * eapply peta_conv_ty_sym. 2: exact hT.
        eapply peta_rec_at. 3-6: eassumption. all: apply cd_conv ; assumption.
      * assert (hn1c : pcong Γ lzero t2 n1 Nat).
        { eapply peta_nat_cong. 1: eassumption. apply conv_refl. constructor.
          eauto using validity_ty_ctx. }
        pose proof (pcong_shape _ _ _ _ _ hn1c) as (_ & _ & en1).
        rewrite cd_rec_nonat by congruence.
        eapply annirr_conv_ty_sym. 2: exact hT.
        eapply ai_rec_at. 3-6: eassumption. 1: assumption.
        eapply conv_trans. 1: (apply cd_conv ; eassumption). apply peta_conv_sound. assumption.
Qed.

(** Theorem 10.3 *)
Theorem parallel_postponement Γ l t t1 u T :
  Γ ⊢< l > t ⇛η t1 : T →
  t1 ⇛β u →
  t ⇛β cd t ∧ u ⇛β cd t1 ∧
  ∃ w, Γ ⊢< l > cd t ⇛η w : T ∧ Γ ⊢< l > w ≈ cd t1 : T.
Proof.
  intros h hu. split. 1: apply pred_beta_cd. split. 1: apply triangle ; assumption.
  eapply peta_cd_core. 1: eassumption. auto.
Qed.

End ParallelPostponement.

(** ** η-postponement in reduction sequences (Lemmas 10.4 and 10.5, Section 10.2) *)

Section Postponement.

Context `{HI : Injectivity}.

Lemma peta_star_conv Γ l T t u :
  Γ ⊢< l > t : T →
  Γ ⊢< l > t ⇛η* u : T →
  Γ ⊢< l > t ≡ u : T.
Proof.
  intros ht h. apply clos_rt_rt1n_iff in h.
  induction h as [| t t1 u h1 h ih].
  - apply conv_refl. assumption.
  - eapply conv_trans. 1: (apply peta_conv_sound ; eassumption).
    apply ih. eapply peta_typing_r. eassumption.
Qed.

Lemma pbeta_nsteps_conv Γ l T n t u :
  Γ ⊢< l > t : T →
  nsteps pred_beta n t u →
  Γ ⊢< l > t ≡ u : T.
Proof.
  intros ht h. eapply pred_beta_star_conv. 1: eassumption. eapply nsteps_star. eassumption.
Qed.

Lemma annirr_pbeta_nsteps Γ l T n t u u' :
  Γ ⊢< l > t ≈ u : T →
  nsteps pred_beta n u u' →
  ∃ t', nsteps pred_beta n t t' ∧ Γ ⊢< l > t' ≈ u' : T.
Proof.
  intros htu h. induction h as [| n u u1 u' h1 h ih] in t, htu |- *.
  - exists t. split. 1: constructor. assumption.
  - destruct (annirr_pbeta_r _ _ _ _ _ _ htu h1) as (t1 & ht1 & ht1u1).
    destruct (ih _ ht1u1) as (t' & ht' & ht'u').
    exists t'. split. 2: assumption. econstructor. all: eassumption.
Qed.

Lemma annirr_pbeta_star Γ l T t u u' :
  Γ ⊢< l > t ≈ u : T →
  u ⇛β* u' →
  ∃ t', t ⇛β* t' ∧ Γ ⊢< l > t' ≈ u' : T.
Proof.
  intros htu h. apply star_nsteps in h as (n & h).
  destruct (annirr_pbeta_nsteps _ _ _ _ _ _ _ htu h) as (t' & ht' & ht'u').
  exists t'. split. 2: assumption. eapply nsteps_star. eassumption.
Qed.

Lemma peta_simulation_star Γ l T t t' u :
  Γ ⊢< l > t ⇛η* t' : T →
  Γ ⊢< l > t ≈ u : T →
  ∃ u', Γ ⊢< l > u ⇛η* u' : T ∧ Γ ⊢< l > t' ≈ u' : T.
Proof.
  intros h. apply clos_rt_rt1n_iff in h.
  induction h as [| t t1 t' h1 h ih] in u |- * ; intros htu.
  - exists u. split. 1: apply rt_refl. assumption.
  - destruct (peta_simulation _ _ _ _ _ _ h1 htu) as (u1 & hu1 & ht1u1).
    destruct (ih _ ht1u1) as (u' & hu' & ht'u').
    exists u'. split. 2: assumption.
    eapply rt_trans. 2: eassumption. apply rt_step. assumption.
Qed.

Lemma pbeta_peta_commute Γ l T :
  commute (λ a b, Γ ⊢< l > a ⇛β b : T) (λ a b, Γ ⊢< l > a ⇛η b : T).
Proof.
  intros a b c [ha hb] hc.
  destruct (commutation _ _ _ _ _ _ hb hc) as (d & hbd & hcd).
  exists d. split. 1: assumption.
  split. 2: assumption. eapply pred_beta_conv. 2: eassumption.
  eapply peta_typing_r. eassumption.
Qed.

(** Lemma 10.4 *)
Lemma postpone_normal_n n :
  ∀ Γ l t u v s T,
    Γ ⊢< l > t ⇛η u : T →
    nsteps pred_beta n u v →
    Γ ⊢< l > v ⇛η* s : T →
    ∃ v' s' s'', t ⇛β* v' ∧ Γ ⊢< l > v' ⇛η* s' : T ∧ s ⇛β* s'' ∧ Γ ⊢< l > s' ≈ s'' : T.
Proof.
  induction n as [| n IH] ; intros Γ l t u v s T htu huv hvs.
  - inversion huv. subst.
    exists t, s, s. split. 1: apply rt_refl. split.
    + eapply rt_trans. 2: eassumption. apply rt_step. assumption.
    + split. 1: apply rt_refl.
      apply annirr_refl. eapply validity_conv_right. eapply peta_star_conv. 2: eassumption.
      eapply peta_typing_r. eassumption.
  - inversion huv as [| ? ? c ? huc hcv]. subst.
    pose proof (peta_typing_l _ _ _ _ _ htu) as ht.
    pose proof (peta_typing_r _ _ _ _ _ htu) as hu.
    destruct (parallel_postponement _ _ _ _ _ _ htu huc) as (htcd & hcu & w & htw & hwu).
    destruct (strip_nsteps _ _ _ (proj1 (diamond_commute _) ltac:(intros ? ? ? ? ? ; eapply pred_beta_diamond ; eassumption))
      _ _ _ hcu hcv) as (d & hud & hvd).
    assert (hv : Γ ⊢< l > v : T).
    { eapply validity_conv_right. eapply pbeta_nsteps_conv. 2: eassumption.
      eapply pred_beta_typing. 1: exact hu. assumption. }
    destruct (strip _ _ (pbeta_peta_commute Γ l T) _ _ _ (conj (pred_beta_conv _ _ _ _ _ hv hvd) hvd) hvs) as (e & hde & [_ hse]).
    destruct (annirr_pbeta_nsteps _ _ _ _ _ _ _ hwu hud) as (d' & hwd' & hd'd).
    destruct (peta_simulation_star _ _ _ _ _ _ hde (annirr_sym _ _ _ _ _ hd'd)) as (e' & hd'e' & hee').
    destruct (IH _ _ _ _ _ _ _ htw hwd' hd'e') as (v' & s' & f & htv' & hv's' & he'f & hs'f).
    destruct (annirr_pbeta_star _ _ _ _ _ _ hee' he'f) as (s'' & hes'' & hs''f).
    exists v', s', s''. split. 2: split. 3: split.
    + eapply rt_trans. 2: eassumption. apply rt_step. assumption.
    + assumption.
    + eapply rt_trans. 2: eassumption. apply rt_step. assumption.
    + eapply annirr_trans. 1: eassumption. apply annirr_sym. assumption.
Qed.

Lemma postpone_normal Γ l t u v s T :
  Γ ⊢< l > t ⇛η u : T →
  u ⇛β* v →
  Γ ⊢< l > v ⇛η* s : T →
  ∃ v' s' s'', t ⇛β* v' ∧ Γ ⊢< l > v' ⇛η* s' : T ∧ s ⇛β* s'' ∧ Γ ⊢< l > s' ≈ s'' : T.
Proof.
  intros htu huv hvs. apply star_nsteps in huv as (n & huv).
  eapply postpone_normal_n. all: eassumption.
Qed.

Lemma red_be_star_pred_be Γ l T t u :
  Γ ⊢< l > t →βη* u : T →
  rtc pred_be Γ l T t u.
Proof.
  intros h. induction h.
  - apply rt_step. apply red_be_pred_be. assumption.
  - apply rt_refl.
  - eapply rt_trans. all: eassumption.
Qed.

Lemma rtc_pred_be_typing_l Γ l T t s :
  rtc pred_be Γ l T t s →
  Γ ⊢< l > s : T →
  Γ ⊢< l > t : T.
Proof.
  intros h hs. apply clos_rt_rt1n_iff in h. destruct h as [| y z hxy _]. 1: assumption.
  destruct hxy as [[hx _] | hxy]. 1: (eapply validity_conv_left ; eassumption). eapply peta_typing_l. eassumption.
Qed.

(** η-postponement for arbitrary targets, up to β-reducts of the target (Lemma 10.5). *)
Lemma postponement_gen Γ l T t s :
  Γ ⊢< l > t : T →
  rtc pred_be Γ l T t s →
  ∃ v s' s'', t ⇛β* v ∧ Γ ⊢< l > v ⇛η* s' : T ∧ s ⇛β* s'' ∧ Γ ⊢< l > s' ≈ s'' : T.
Proof.
  intros ht h. apply clos_rt_rt1n_iff in h.
  induction h as [t | t a s ha h ih].
  - exists t, t, t. split. 1: apply rt_refl. split. 1: apply rt_refl. split. 1: apply rt_refl.
    apply annirr_refl. assumption.
  - destruct ih as (b & s1 & s1'' & hab & hbs1 & hs1'' & hs1s1'').
    { destruct ha as [[_ ha] | ha].
      - eapply pred_beta_typing. all: eassumption.
      - eapply peta_typing_r. eassumption. }
    destruct ha as [[_ ha] | ha].
    + exists b, s1, s1''. refine (conj _ (conj hbs1 (conj hs1'' hs1s1''))).
      eapply rt_trans. 2: eassumption. apply rt_step. assumption.
    + destruct (postpone_normal _ _ _ _ _ _ _ ha hab hbs1) as (v & s' & s2 & htv & hvs' & hs1s2 & hs's2).
      destruct (annirr_pbeta_star _ _ _ _ _ _ (annirr_sym _ _ _ _ _ hs1s1'') hs1s2) as (s3 & hs1''s3 & hs3s2).
      exists v, s', s3. refine (conj htv (conj hvs' (conj _ _))).
      * eapply rt_trans. all: eassumption.
      * eapply annirr_trans. 1: eassumption. apply annirr_sym. assumption.
Qed.

End Postponement.

(** ** Terms convertible to a term with a known head (Section 10.3)

  Spine comparison of reducts (Lemma 10.7), terms convertible to a term with a known head
  (Lemma 10.8), and the non-confusion of spines and canonical types (Corollary 10.9). *)

Lemma pred_beta_shape t u s :
  t ⇛β u →
  shape t = Some s →
  shape u = Some s.
Proof.
  intros h. destruct h. all: cbn. all: congruence.
Qed.

Lemma pred_beta_star_shape t u s :
  t ⇛β* u →
  shape t = Some s →
  shape u = Some s.
Proof.
  intros h. induction h. all: eauto using pred_beta_shape.
Qed.

(** The parallel β-reducts of a spine are spines. *)
Lemma pred_beta_spine t u :
  spine t →
  t ⇛β u →
  spine u.
Proof.
  intros h. induction h in u |- *. all: intros hu. all: inversion hu. all: subst.
  all: try solve [ match goal with h : spine _ |- _ => inversion h end ].
  all: constructor. all: eauto.
Qed.

Lemma pred_beta_star_spine t u :
  spine t →
  t ⇛β* u →
  spine u.
Proof.
  intros h hu. induction hu. all: eauto using pred_beta_spine.
Qed.

Section Canonical.

Context `{HI : Injectivity}.

Lemma neg_sort Γ T h k :
  neg Γ T h →
  Γ ⊢< lsucc (lsucc k) > T ≡ Sort k : Sort (lsucc k) →
  False.
Proof.
  intros hh hT.
  eapply neg_conv in hh. 2: eassumption.
  destruct hh as [hh hN].
  eapply injectivity in hN.
  - destruct hh. all: inversion hN.
  - constructor.
  - destruct hh. all: constructor.
Qed.

Lemma peta_sort_shape Γ l t u s :
  Γ ⊢< lsucc l > t ⇛η u : Sort l →
  shape t = Some s →
  shape u = Some s.
Proof.
  intros h e.
  destruct (peta_inv _ _ _ _ _ h) as (H & c & -> & hH & hc).
  destruct hH as [| h' H hh _].
  - cbn [etas]. rewrite (pcong_shape_eq _ _ _ _ _ hc). assumption.
  - exfalso. eapply neg_sort. 1: exact hh.
    apply conv_refl. constructor. eapply validity_ty_ctx. eapply peta_typing_l. eassumption.
Qed.

Lemma pbeta_star_typed Γ l T a b :
  Γ ⊢< l > a : T →
  a ⇛β* b →
  clos_refl_trans term (λ x y, Γ ⊢< l > x ⇛β y : T) a b.
Proof.
  intros ha h. apply clos_rt_rt1n_iff in h.
  induction h as [a | a a1 b h1 h ih].
  - apply rt_refl.
  - eapply rt_trans. 1: (apply rt_step ; split ; [ eapply pred_beta_conv ; eassumption | eassumption ]).
    apply ih. eapply pred_beta_typing. all: eassumption.
Qed.

Lemma typed_pbeta_star_pred_be Γ l T a b :
  clos_refl_trans term (λ x y, Γ ⊢< l > x ⇛β y : T) a b →
  rtc pred_be Γ l T a b.
Proof.
  intros h. induction h.
  - apply rt_step. left. assumption.
  - apply rt_refl.
  - eapply rt_trans. all: eassumption.
Qed.

Lemma pred_be_star_sort_shape Γ l t u s :
  rtc pred_be Γ (lsucc l) (Sort l) t u →
  shape t = Some s →
  shape u = Some s.
Proof.
  intros h. induction h as [a b [[_ h] | h] | | ]. all: eauto.
  - intros. eapply pred_beta_shape. all: eassumption.
  - intros. eapply peta_sort_shape. all: eassumption.
Qed.

Lemma rtc_pred_be_red_be Γ l T t u :
  rtc pred_be Γ l T t u →
  Γ ⊢< l > t →βη* u : T.
Proof.
  intros h. induction h. 2: apply rt_refl.
  - apply pred_be_red_be. assumption.
  - eapply rt_trans. all: eassumption.
Qed.

(** Reducts of canonical types (first step of the proof of Lemma 10.8(1)). *)
Lemma canonical_reducts Γ l C w :
  canonical C →
  rtc pred_be Γ (lsucc l) (Sort l) C w →
  Γ ⊢< lsucc l > C : Sort l →
  canonical w ∧ canonical_conv Γ C w.
Proof.
  intros hC h hCt.
  destruct (canonical_shape _ hC) as (s & hs).
  pose proof (shape_canonical _ _ (pred_be_star_sort_shape _ _ _ _ _ h hs)) as hcan.
  split. 1: assumption.
  eapply injectivity. 1,2: assumption.
  apply (rtc_be_sound _ _ _ _ _ hCt). eapply rtc_pred_be_red_be. eassumption.
Qed.

(** Reducts of [zero] and of successors (first step of the proof of Lemma 10.8(2)). *)
Lemma zero_reducts Γ a w :
  rtc pred_be Γ lzero Nat a w →
  a = zero →
  w = zero.
Proof.
  intros h. induction h as [a b h | | a b c _ ih1 _ ih2]. all: intros ->.
  - destruct h as [[_ h] | h].
    + inversion h. reflexivity.
    + eapply peta_zero_inv. eassumption.
  - reflexivity.
  - apply ih2. apply ih1. reflexivity.
Qed.

Lemma succ_reducts Γ a w :
  rtc pred_be Γ lzero Nat a w →
  ∀ u, a = succ u →
  Γ ⊢< lzero > a : Nat →
  ∃ w', w = succ w' ∧ Γ ⊢< lzero > u ≡ w' : Nat.
Proof.
  intros h. induction h as [a b h | | a b c hab ih1 _ ih2]. all: intros u -> ha.
  - assert (hu : Γ ⊢< lzero > u : Nat).
    { apply type_inv in ha. inversion ha. assumption. }
    destruct h as [[_ h] | h].
    + inversion h. subst. eexists. split. 1: reflexivity.
      eapply pred_beta_conv. all: eassumption.
    + destruct (peta_succ_inv _ _ _ _ _ h) as (u' & -> & hu').
      eexists. split. 1: reflexivity. apply peta_conv_sound. assumption.
  - eexists. split. 1: reflexivity. apply conv_refl.
    apply type_inv in ha. inversion ha. assumption.
  - destruct (ih1 u eq_refl ha) as (b' & -> & hub').
    destruct (ih2 b' eq_refl) as (c' & -> & hbc').
    { eapply rtc_be_typing. 1: exact ha. eapply rtc_pred_be_red_be. exact hab. }
    eexists. split. 1: reflexivity. eapply conv_trans. all: eassumption.
Qed.

Lemma pred_beta_star_zero a b :
  a ⇛β* b →
  a = zero →
  b = zero.
Proof.
  intros h. induction h as [a b h | | ]. all: intros ->. 2: reflexivity. 2: auto.
  inversion h. reflexivity.
Qed.

Lemma pred_beta_star_succ a b :
  a ⇛β* b →
  ∀ u, a = succ u →
  ∃ u', b = succ u' ∧ u ⇛β* u'.
Proof.
  intros h. induction h as [a b h | | a b c _ ih1 _ ih2]. all: intros u ->.
  - inversion h. subst. eexists. split. 1: reflexivity. apply rt_step. assumption.
  - eexists. split. 1: reflexivity. apply rt_refl.
  - destruct (ih1 u eq_refl) as (b' & -> & h1).
    destruct (ih2 b' eq_refl) as (c' & -> & h2).
    eexists. split. 1: reflexivity. eapply rt_trans. all: eassumption.
Qed.

(** Reducts of spines at non-negative types (first step of the proof of Lemma 10.8(3)).
  A type is non-negative when it has no negative canonical form. *)

Lemma typed_pbeta_star Γ l T a b :
  clos_refl_trans term (λ x y, Γ ⊢< l > x ⇛β y : T) a b →
  a ⇛β* b.
Proof.
  intros h. induction h as [a b [_ h] | | ].
  - apply rt_step. assumption.
  - apply rt_refl.
  - eapply rt_trans. all: eassumption.
Qed.

Lemma pred_be_spine_step Γ l T t u :
  (∀ h, ¬ neg Γ T h) →
  pred_be Γ l t u T →
  (∃ S, t ⇛β* S ∧ spine S) →
  ∃ S, u ⇛β* S ∧ spine S.
Proof.
  intros hT h (S0 & hS0 & hs0). destruct h as [[_ h] | h].
  - destruct (strip _ _ (proj1 (diamond_commute _) ltac:(intros ? ? ? ? ? ; eapply pred_beta_diamond ; eassumption))
      _ _ _ h hS0) as (t3 & hu3 & hS3).
    exists t3. split. 1: assumption. eapply pred_beta_spine. all: eassumption.
  - pose proof (peta_typing_l _ _ _ _ _ h) as ht.
    destruct (strip _ _ (commute_sym _ _ (pbeta_peta_commute Γ l T)) _ _ _ h
      (pbeta_star_typed _ _ _ _ _ ht hS0)) as (X & huX & hX).
    apply typed_pbeta_star in huX.
    destruct (peta_spine_etas _ _ _ _ _ hs0 hX) as (H & c & S' & -> & hH & hS' & hcS').
    destruct hH as [| h0 H hh _].
    + exists S'. split. 2: assumption. eapply rt_trans. 1: exact huX.
      apply red_beta_star_pred_beta_star. exact hcS'.
    + exfalso. eapply hT. exact hh.
Qed.

Lemma spine_reducts Γ l T S w :
  (∀ h, ¬ neg Γ T h) →
  rtc pred_be Γ l T S w →
  spine S →
  ∃ S', w ⇛β* S' ∧ spine S'.
Proof.
  intros hT h hS.
  assert (gen : (∃ S', S ⇛β* S' ∧ spine S') → ∃ S', w ⇛β* S' ∧ spine S').
  2:{ apply gen. exists S. split. 1: apply rt_refl. assumption. }
  clear hS. induction h as [t u h | | t u v _ ih1 _ ih2].
  - eapply pred_be_spine_step. all: eassumption.
  - auto.
  - auto.
Qed.

(** ** Spine comparison of reducts (Lemma 10.7) *)

(** Lemma 10.7(1) *)
Lemma pbeta_spine_cmp Γ l t u T :
  spine t →
  Γ ⊢< l > t : T →
  t ⇛β u →
  Γ ⊢ t ∼ u.
Proof.
  intros hs. induction hs in l, T, u |- *. all: intros ht hu.
  all: apply type_inv in ht. all: inversion ht. all: subst.
  all: inversion hu. all: subst.
  all: try solve [ match goal with h : spine _ |- _ => inversion h end ].
  - constructor.
  - constructor. 3: eauto.
    all: eapply pred_beta_conv. all: eassumption.
  - constructor. 3: eauto.
    all: eapply pred_beta_conv. all: eassumption.
  - constructor. 3: eauto.
    all: eapply pred_beta_conv. all: eassumption.
  - constructor. 2: eauto.
    all: eapply pred_beta_conv. all: eassumption.
Qed.

Lemma spine_cmp_refl Γ l t T :
  spine t →
  Γ ⊢< l > t : T →
  Γ ⊢ t ∼ t.
Proof.
  intros hs ht. eapply pbeta_spine_cmp. 1,2: eassumption. apply pred_beta_refl.
Qed.

Lemma pbeta_star_spine_cmp Γ l t u T :
  spine t →
  Γ ⊢< l > t : T →
  t ⇛β* u →
  Γ ⊢ t ∼ u.
Proof.
  intros hs ht h. apply clos_rt_rt1n_iff in h.
  induction h as [| t t1 u h1 h ih].
  - eapply spine_cmp_refl. all: eassumption.
  - eapply spine_cmp_trans.
    + eapply pbeta_spine_cmp. all: eassumption.
    + apply ih.
      * eapply pred_beta_spine. all: eassumption.
      * eapply pred_beta_typing. all: eassumption.
Qed.

(** Lemma 10.7(2) *)
Lemma peta_star_spine_cmp Γ l v s T :
  spine s →
  Γ ⊢< l > v : T →
  Γ ⊢< l > v ⇛η* s : T →
  Γ ⊢ v ∼ s.
Proof.
  intros hs. induction hs in l, v, T |- *. all: intros hv h.
  - apply peta_star_inv_var in h. subst. constructor.
  - eapply peta_star_inv_app in h as (A0 & B0 & t0 & u0 & -> & hA & hB & ht & hu).
    apply type_inv in hv. inversion hv. subst.
    constructor. 3: eauto.
    all: eapply peta_star_conv. all: eassumption.
  - eapply peta_star_inv_pi1 in h as (A0 & B0 & t0 & -> & hA & hB & ht).
    apply type_inv in hv. inversion hv. subst.
    constructor. 3: eauto.
    all: eapply peta_star_conv. all: eassumption.
  - eapply peta_star_inv_pi2 in h as (A0 & B0 & t0 & -> & hA & hB & ht).
    apply type_inv in hv. inversion hv. subst.
    constructor. 3: eauto.
    all: eapply peta_star_conv. all: eassumption.
  - eapply peta_star_inv_rec in h as (P0 & t0 & a0 & b0 & -> & hP & ht & ha & hb).
    apply type_inv in hv. inversion hv. subst.
    constructor. 2: eauto.
    all: eapply peta_star_conv. all: eassumption.
Qed.

(** ** Terms convertible to a term with a known head (Lemma 10.8) *)

(** Lemma 10.8(1) *)
Lemma canonical_pred_beta Γ l T C :
  Γ ⊢< lsucc l > T ≡ C : Sort l →
  canonical C →
  ∃ C'', T ⇛β* C'' ∧ canonical C'' ∧ canonical_conv Γ C'' C.
Proof.
  intros h hC.
  destruct (church_rosser _ _ _ _ _ h) as (w & hTw & hCw).
  assert (hCt : Γ ⊢< lsucc l > C : Sort l) by (eapply validity_conv_right ; eassumption).
  destruct (canonical_reducts _ _ _ _ hC (red_be_star_pred_be _ _ _ _ _ hCw) hCt) as (hwc & _).
  destruct (postponement_gen _ _ _ _ _ (validity_conv_left _ _ _ _ _ h) (red_be_star_pred_be _ _ _ _ _ hTw))
    as (C'' & s1 & s2 & hTC'' & hC''s1 & hws2 & hs12).
  destruct (canonical_shape _ hwc) as (s & hws).
  pose proof (pred_beta_star_shape _ _ _ hws2 hws) as hs2.
  assert (hC'' : shape C'' = Some s).
  { eapply peta_star_inv_shape. 1: eassumption.
    rewrite (annirr_shape _ _ _ _ _ hs12). assumption. }
  pose proof (shape_canonical _ _ hC'') as hcan.
  exists C''. split. 1: assumption. split. 1: assumption.
  eapply injectivity. 1,2: assumption.
  eapply conv_trans. 2: exact h.
  apply conv_sym. eapply pred_beta_star_conv. 2: eassumption.
  eapply validity_conv_left. eassumption.
Qed.

(** Lemma 10.8(2), for [zero] *)
Lemma zero_pred_beta Γ t :
  Γ ⊢< lzero > t ≡ zero : Nat →
  t ⇛β* zero.
Proof.
  intros h.
  destruct (church_rosser _ _ _ _ _ h) as (w & htw & hzw).
  pose proof (zero_reducts _ _ _ (red_be_star_pred_be _ _ _ _ _ hzw) eq_refl). subst.
  destruct (postponement_gen _ _ _ _ _ (validity_conv_left _ _ _ _ _ h) (red_be_star_pred_be _ _ _ _ _ htw))
    as (v & s1 & s2 & htv & hvs1 & hs2 & hs12).
  pose proof (pred_beta_star_zero _ _ hs2 eq_refl). subst.
  pose proof (ai_atom_inv _ _ _ _ _ (annirr_sym _ _ _ _ _ hs12)) as e. cbn in e. subst.
  pose proof (peta_star_inv_zero _ _ _ _ hvs1). subst.
  assumption.
Qed.

(** Lemma 10.8(2), for successors *)
Lemma succ_pred_beta Γ t u :
  Γ ⊢< lzero > t ≡ succ u : Nat →
  ∃ v, t ⇛β* succ v ∧ Γ ⊢< lzero > v ≡ u : Nat.
Proof.
  intros h.
  assert (ht : Γ ⊢< lzero > t : Nat) by (eapply validity_conv_left ; eassumption).
  assert (hsu : Γ ⊢< lzero > succ u : Nat) by (eapply validity_conv_right ; eassumption).
  destruct (church_rosser _ _ _ _ _ h) as (w & htw & huw).
  destruct (succ_reducts _ _ _ (red_be_star_pred_be _ _ _ _ _ huw) u eq_refl hsu) as (w1 & -> & huw1).
  destruct (postponement_gen _ _ _ _ _ ht (red_be_star_pred_be _ _ _ _ _ htw))
    as (v & s1 & s2 & htv & hvs1 & hs2 & hs12).
  destruct (pred_beta_star_succ _ _ hs2 w1 eq_refl) as (s2' & -> & hw1s2').
  destruct (ai_succ_inv _ _ _ _ _ (annirr_sym _ _ _ _ _ hs12)) as (s1' & -> & hs1' & _ & _).
  destruct (peta_star_inv_succ _ _ _ _ _ hvs1) as (v1 & -> & hv1).
  assert (hv : Γ ⊢< lzero > succ v1 : Nat).
  { eapply validity_conv_right. eapply pred_beta_star_conv. 1: exact ht. exact htv. }
  assert (hv1t : Γ ⊢< lzero > v1 : Nat) by (apply type_inv in hv ; inversion hv ; assumption).
  assert (hw1 : Γ ⊢< lzero > w1 : Nat) by (eapply validity_conv_right ; eassumption).
  exists v1. split. 1: assumption.
  eapply conv_trans. 1: (eapply peta_star_conv ; eassumption).
  eapply conv_trans. 1: (apply annirr_conv ; apply annirr_sym ; eassumption).
  eapply conv_trans. 2: (apply conv_sym ; eassumption).
  apply conv_sym. eapply pred_beta_star_conv. all: eassumption.
Qed.

(** A term that reduces to a spine [R] β-reduces to a spine compared with [R] (used
  twice in the proof of Lemma 10.8(3)). *)
Lemma reduct_spine_cmp Γ l T t R :
  Γ ⊢< l > t : T →
  spine R →
  rtc pred_be Γ l T t R →
  ∃ V, t ⇛β* V ∧ Γ ⊢ V ∼ R.
Proof.
  intros ht hR h.
  destruct (postponement_gen _ _ _ _ _ ht h) as (V & s' & s'' & htV & hVs' & hRs'' & hs's'').
  assert (hRt : Γ ⊢< l > R : T).
  { eapply validity_conv_right. eapply rtc_be_sound. 1: exact ht.
    eapply rtc_pred_be_red_be. exact h. }
  assert (hs'' : spine s'') by (eapply pred_beta_star_spine ; eassumption).
  assert (hs' : spine s').
  { eapply erase_spine. 1: exact hs''. symmetry. eapply annirr_erase. eassumption. }
  assert (hV : Γ ⊢< l > V : T).
  { eapply validity_conv_right. eapply pred_beta_star_conv. 1: exact ht. exact htV. }
  exists V. split. 1: assumption.
  eapply spine_cmp_trans. 1: (eapply peta_star_spine_cmp ; eassumption).
  eapply spine_cmp_trans. 1: (eapply annirr_spine_cmp ; eassumption).
  apply spine_cmp_sym. eapply pbeta_star_spine_cmp. all: eassumption.
Qed.

(** Lemma 10.8(3) *)
Lemma spine_pred_beta Γ l T t S :
  (∀ h, ¬ neg Γ T h) →
  Γ ⊢< l > t ≡ S : T →
  spine S →
  ∃ S', t ⇛β* S' ∧ Γ ⊢ S' ∼ S.
Proof.
  intros hT h hS.
  assert (ht : Γ ⊢< l > t : T) by (eapply validity_conv_left ; eassumption).
  assert (hSt : Γ ⊢< l > S : T) by (eapply validity_conv_right ; eassumption).
  destruct (church_rosser _ _ _ _ _ h) as (w & htw & hSw).
  apply red_be_star_pred_be in htw, hSw.
  destruct (spine_reducts _ _ _ _ _ hT hSw hS) as (R & hwR & hR).
  assert (hw : Γ ⊢< l > w : T).
  { eapply validity_conv_right. eapply rtc_be_sound. 1: exact hSt.
    eapply rtc_pred_be_red_be. exact hSw. }
  assert (hwR' : rtc pred_be Γ l T w R).
  { apply typed_pbeta_star_pred_be. apply pbeta_star_typed. all: assumption. }
  destruct (reduct_spine_cmp Γ l T t R ht hR (rt_trans _ _ _ _ _ htw hwR')) as (V & htV & hVR).
  destruct (reduct_spine_cmp Γ l T S R hSt hR (rt_trans _ _ _ _ _ hSw hwR')) as (V' & hSV' & hV'R).
  exists V. split. 1: assumption.
  eapply spine_cmp_trans. 1: exact hVR. apply spine_cmp_sym.
  eapply spine_cmp_trans. 2: exact hV'R.
  eapply pbeta_star_spine_cmp. all: eassumption.
Qed.

(** ** Non-confusion of spines and canonical types (Corollary 10.9) *)

Lemma spine_canonical_conv Γ l S C :
  Γ ⊢< lsucc l > S ≡ C : Sort l →
  spine S →
  canonical C →
  False.
Proof.
  intros h hS hC.
  destruct (canonical_pred_beta _ _ _ _ h hC) as (C'' & hSC'' & hcan & _).
  pose proof (pred_beta_star_spine _ _ hS hSC'') as hs.
  destruct hs. all: inversion hcan.
Qed.

(** Universes, [Nat] and the types convertible to a positive canonical type or a spine
  are non-negative. *)
Lemma pos_or_spine_nonneg Γ l T V :
  Γ ⊢< lsucc l > T ≡ V : Sort l →
  pos_or_spine V →
  ∀ h, ¬ neg Γ T h.
Proof.
  intros hTV hV h hh.
  pose proof (neg_conv _ _ _ _ _ hh hTV) as hV'.
  destruct hV as [| k | V hs].
  - eapply neg_nat. 1: exact hV'. apply conv_refl. constructor.
    eapply validity_ty_ctx. eapply validity_conv_left. eassumption.
  - eapply neg_sort. 1: exact hV'. apply conv_refl. constructor.
    eapply validity_ty_ctx. eapply validity_conv_left. eassumption.
  - destruct hV' as [hh' hV'].
    eapply spine_canonical_conv. 1: exact hV'. 1: exact hs.
    destruct hh'. all: constructor.
Qed.

End Canonical.

End Make.
