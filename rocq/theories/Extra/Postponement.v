(** * η-postponement

  Not used by the report. *)

From Stdlib Require Import Utf8 List Arith Lia Relation_Definitions Relation_Operators
  Operators_Properties.
From DTT Require Import core unscoped Util RAsimpl Levels.
From DTT.Extra Require Import AbstractRewriting.
From DTT.Extra Require Simulation.

Module Make (Import L : Levels).

Include Simulation.Make L.


Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

(** Auxiliary lemmas, used only in this part of the development. *)

Lemma unit_on_star Γ l k T :
  Γ ⊢< l > star k : T →
  unit_on = true.
Proof.
  intros h. remember (star k) as u eqn:e. induction h. all: try discriminate.
  all: auto.
Qed.

(** ** Complete developments and renamings *)

Definition is_lam (t : term) : bool :=
  match t with
  | lam _ _ _ _ _ => true
  | _ => false
  end.

Definition is_pair (t : term) : bool :=
  match t with
  | pair _ _ _ _ _ _ => true
  | _ => false
  end.

Definition is_nat_intro (t : term) : bool :=
  match t with
  | zero | succ _ => true
  | _ => false
  end.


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

(** ** Complete developments absorb expansions *)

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

Lemma cd_eta_intro Γ l m T h :
  Γ ⊢< l > m : T →
  neg Γ T h →
  is_intro m = true →
  Γ ⊢< l > cd (eta_exp h m) ≈ cd m : T.
Proof.
  intros hm hTh hi.
  pose proof (neg_inv _ _ _ hTh) as hc.
  pose proof (neg_lvl _ _ _ _ _ hm hTh) as ->.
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
    apply annirr_refl. constructor. 2: eauto using validity_ty_ctx.
    eapply unit_on_star. eassumption.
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

(** For applications. *)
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

(** For projections. *)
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

(** ** Parallel η-postponement *)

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
    pose proof (validity_conv_left _ _ _ _ _ hA1) as hA.
    pose proof (validity_conv_left _ _ _ _ _ hB1) as hB.
    exists (lam l0 l1 (cd t1) (cd t2) ws). split.
    + cbn. eapply peta_conv_ty_sym. 2: exact hT.
      eapply peta_lam_at. 5: eassumption.
      all: first [ apply cd_conv ; assumption | apply peta_refl ; apply cd_typing ; assumption ].
    + cbn. eapply annirr_conv_ty_sym. 2: exact hT.
      eapply ai_lam_at. 5: eassumption.
      1,2: apply cd_conv ; assumption.
      all: eapply conv_trans ; [ eassumption | apply cd_conv ; eauto using validity_conv_right ].
  - (* application *)
    destruct (pc_app_inv _ _ _ _ _ _ _ _ _ _ hc) as (A1 & B1 & s1 & q1 & -> & hA1 & hB1 & hs1 & hq1 & -> & hT).
    pose proof (validity_conv_left _ _ _ _ _ hA1) as hA.
    pose proof (validity_conv_left _ _ _ _ _ hB1) as hB.
    pose proof (peta_typing_l _ _ _ _ _ hq1) as hq.
    assert (hAA : Γ ⊢< lsucc l0 > t1 ≡ A1 : Sort l0) by assumption.
    assert (hBB : Γ ,, (l0, t1) ⊢< lsucc l1 > t2 ≡ B1 : Sort l1) by assumption.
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
    pose proof (validity_conv_left _ _ _ _ _ hA1) as hA.
    pose proof (validity_conv_left _ _ _ _ _ hB1) as hB.
    pose proof (peta_typing_l _ _ _ _ _ ha1) as ha.
    exists (pair l0 l1 (cd t1) (cd t2) wa wb). split.
    + cbn. eapply peta_conv_ty_sym. 2: exact hT.
      eapply peta_pair_at. 6,7: eassumption.
      all: first [ apply cd_conv ; assumption | apply peta_refl ; apply cd_typing ; assumption ].
    + cbn. eapply annirr_conv_ty_sym. 2: exact hT.
      eapply ai_pair_at. 6,7: eassumption.
      1,2: apply cd_conv ; assumption.
      1,2: eapply conv_trans ; [ eassumption | apply cd_conv ; eauto using validity_conv_right ].
      eapply conv_trans. 1: (apply cd_conv ; eassumption). apply peta_conv_sound. assumption.
  - (* first projection *)
    destruct (pc_pi1_inv _ _ _ _ _ _ _ _ _ hc) as (A1 & B1 & s1 & -> & hA1 & hB1 & hs1 & -> & hT).
    pose proof (validity_conv_left _ _ _ _ _ hA1) as hA.
    pose proof (validity_conv_left _ _ _ _ _ hB1) as hB.
    assert (hAA : Γ ⊢< lsucc l0 > t1 ≡ A1 : Sort l0) by assumption.
    assert (hBB : Γ ,, (l0, t1) ⊢< lsucc l1 > t2 ≡ B1 : Sort l1) by assumption.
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
    pose proof (validity_conv_left _ _ _ _ _ hA1) as hA.
    pose proof (validity_conv_left _ _ _ _ _ hB1) as hB.
    pose proof (peta_typing_l _ _ _ _ _ hs1) as hs0.
    assert (hAA : Γ ⊢< lsucc l0 > t1 ≡ A1 : Sort l0) by assumption.
    assert (hBB : Γ ,, (l0, t1) ⊢< lsucc l1 > t2 ≡ B1 : Sort l1) by assumption.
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

(** ** η-postponement in reduction sequences *)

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

Lemma postpone_normal_n n :
  ∀ Γ l t u v T,
    Γ ⊢< l > t ⇛η u : T →
    nsteps pred_beta n u v →
    ∃ v' s' s'', t ⇛β* v' ∧ Γ ⊢< l > v' ⇛η s' : T ∧ v ⇛β* s'' ∧ Γ ⊢< l > s' ≈ s'' : T.
Proof.
  induction n as [| n IH] ; intros Γ l t u v T htu huv.
  - inversion huv. subst.
    exists t, v, v. split. 1: apply rt_refl. split. 1: assumption.
    split. 1: apply rt_refl.
    apply annirr_refl. eapply peta_typing_r. eassumption.
  - inversion huv as [| ? ? c ? huc hcv]. subst.
    destruct (parallel_postponement _ _ _ _ _ _ htu huc) as (htcd & hcu & w & htw & hwu).
    destruct (strip_nsteps _ _ _ (proj1 (diamond_commute _) ltac:(intros ? ? ? ? ? ; eapply pred_beta_diamond ; eassumption))
      _ _ _ hcu hcv) as (d & hud & hvd).
    destruct (annirr_pbeta_nsteps _ _ _ _ _ _ _ hwu hud) as (d' & hwd' & hd'd).
    destruct (IH _ _ _ _ _ _ htw hwd') as (v' & s' & f & htv' & hv's' & hd'f & hs'f).
    destruct (annirr_pbeta_star _ _ _ _ _ _ (annirr_sym _ _ _ _ _ hd'd) hd'f) as (s'' & hds'' & hs''f).
    exists v', s', s''. split. 2: split. 3: split.
    + eapply rt_trans. 2: eassumption. apply rt_step. assumption.
    + assumption.
    + eapply rt_trans. 2: eassumption. apply rt_step. assumption.
    + eapply annirr_trans. 1: eassumption. apply annirr_sym. assumption.
Qed.

Lemma postpone_normal Γ l t u v T :
  Γ ⊢< l > t ⇛η u : T →
  u ⇛β* v →
  ∃ v' s' s'', t ⇛β* v' ∧ Γ ⊢< l > v' ⇛η s' : T ∧ v ⇛β* s'' ∧ Γ ⊢< l > s' ≈ s'' : T.
Proof.
  intros htu huv. apply star_nsteps in huv as (n & huv).
  eapply postpone_normal_n. all: eassumption.
Qed.

Lemma pbeta_star_typed Γ l T a b :
  Γ ⊢< l > a : T →
  a ⇛β* b →
  Γ ⊢< l > a ⇛β* b : T.
Proof.
  intros ha h. apply clos_rt_rt1n_iff in h.
  induction h as [a | a a1 b h1 h ih].
  - apply rt_refl.
  - eapply rt_trans. 1: (apply rt_step ; split ; [ eapply pred_beta_conv ; eassumption | eassumption ]).
    apply ih. eapply pred_beta_typing. all: eassumption.
Qed.


Lemma typed_pbeta_star Γ l T a b :
  Γ ⊢< l > a ⇛β* b : T →
  a ⇛β* b.
Proof.
  intros h. induction h as [a b [_ h] | | ].
  - apply rt_step. assumption.
  - apply rt_refl.
  - eapply rt_trans. all: eassumption.
Qed.


(** η-postponement for arbitrary targets, up to β-reducts of the target. *)
Lemma postponement_gen Γ l T t s :
  Γ ⊢< l > t : T →
  Γ ⊢< l > t ⇛βη* s : T →
  ∃ v s' s'', t ⇛β* v ∧ Γ ⊢< l > v ⇛η* s' : T ∧ s ⇛β* s'' ∧ Γ ⊢< l > s' ≈ s'' : T.
Proof.
  intros ht h. apply clos_rt_rt1n_iff in h.
  induction h as [t | t a s ha h ih].
  - exists t, t, t. split. 1: apply rt_refl. split. 1: apply rt_refl. split. 1: apply rt_refl.
    apply annirr_refl. assumption.
  - assert (hat : Γ ⊢< l > a : T).
    { destruct ha as [[_ ha] | ha].
      - eapply pred_beta_typing. all: eassumption.
      - eapply peta_typing_r. eassumption. }
    destruct (ih hat) as (b & s1 & s1'' & hab & hbs1 & hs1'' & hs1s1'').
    destruct ha as [[_ ha] | ha].
    + exists b, s1, s1''. refine (conj _ (conj hbs1 (conj hs1'' hs1s1''))).
      eapply rt_trans. 2: eassumption. apply rt_step. assumption.
    + destruct (postpone_normal _ _ _ _ _ _ ha hab) as (v & c & c' & htv & hvc & hbc' & hcc').
      assert (hb : Γ ⊢< l > b : T).
      { eapply validity_conv_right. eapply pred_beta_star_conv. all: eassumption. }
      destruct (commute_star _ _ (pbeta_peta_commute Γ l T) _ _ _
        (pbeta_star_typed _ _ _ _ _ hb hbc') hbs1) as (d & hc'd & hs1d).
      destruct (peta_simulation_star _ _ _ _ _ _ hc'd (annirr_sym _ _ _ _ _ hcc')) as (s' & hcs' & hds').
      destruct (annirr_pbeta_star _ _ _ _ _ _ (annirr_sym _ _ _ _ _ hs1s1'')
        (typed_pbeta_star _ _ _ _ _ hs1d)) as (s'' & hs1''s'' & hs''d).
      exists v, s', s''. refine (conj htv (conj _ (conj _ _))).
      * eapply rt_trans. 2: exact hcs'. apply rt_step. assumption.
      * eapply rt_trans. all: eassumption.
      * eapply annirr_trans. 1: (apply annirr_sym ; exact hds'). apply annirr_sym. assumption.
Qed.

(** ** η-postponement towards a long normal form

  A long normal form (Definition 3.3) has no β-redex outside the annotations of its
  abstractions, applications, pairs and projections, which are arbitrary. Hence its
  parallel β-reducts only differ from it in these annotations, up to conversion. *)

Lemma nf_pbeta_annirr :
  (∀ Γ l v T, Γ ⊢nf< l > v : T → ∀ v', v ⇛β v' → Γ ⊢< l > v ≈ v' : T) ∧
  (∀ Γ l n T, Γ ⊢ne< l > n : T → ∀ n', n ⇛β n' → Γ ⊢< l > n ≈ n' : T).
Proof.
  apply nf_mutind.
  all: intros ; try (match goal with h : _ ⇛β _ |- _ => inversion h ; subst end).
  all: try solve [ apply annirr_refl ; eauto using nf_typing, ne_typing, nf, ne ].
  all: try solve [
    exfalso ;
    match goal with h : _ ⊢ne< _ > _ : _ |- _ => apply ne_spine in h ; inversion h end ].
  all: try solve [ eapply annirr_conv_ty ; eauto ].
  all: try solve [ eauto ].
  all: econstructor ; eauto using pred_beta_conv.
Qed.

(** Along a sequence of parallel β-steps. *)
Lemma nf_pbeta_star_annirr Γ l v T s :
  Γ ⊢nf< l > v : T →
  v ⇛β* s →
  Γ ⊢< l > v ≈ s : T.
Proof.
  intros hv h. apply clos_rt_rt1n_iff in h.
  assert (hw : Γ ⊢< l > v ≈ v : T) by (apply annirr_refl ; apply nf_typing ; assumption).
  enough (hgen : ∀ w, Γ ⊢< l > v ≈ w : T → clos_refl_trans_1n term pred_beta w s →
    Γ ⊢< l > v ≈ s : T) by eauto.
  clear hw h. intros w hw h.
  induction h as [| w w1 s h1 h ih] in hw |- *. 1: assumption.
  apply ih.
  destruct (annirr_pbeta_r _ _ _ _ _ _ hw h1) as (v' & hv' & hv'w1).
  eapply annirr_trans. 2: exact hv'w1.
  eapply (proj1 nf_pbeta_annirr). all: eassumption.
Qed.

(** η-postponement towards a long normal form: a βη-reduction from [t] to a long
  normal form [v] can be reordered into β-steps followed by η-expansions, up to
  annotation irrelevance. *)
Corollary postponement_nf Γ l T t v :
  Γ ⊢< l > t : T →
  Γ ⊢< l > t ⇛βη* v : T →
  Γ ⊢nf< l > v : T →
  ∃ u s, t ⇛β* u ∧ Γ ⊢< l > u ⇛η* s : T ∧ Γ ⊢< l > s ≈ v : T.
Proof.
  intros ht h hv.
  destruct (postponement_gen _ _ _ _ _ ht h) as (u & s & s'' & htu & hus & hvs'' & hss'').
  exists u, s. split. 1: assumption. split. 1: assumption.
  eapply annirr_trans. 1: exact hss''.
  apply annirr_sym. eapply nf_pbeta_star_annirr. all: eassumption.
Qed.

End Postponement.

End Make.
