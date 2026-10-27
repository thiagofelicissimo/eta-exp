(** * η-postponement (Section 10) *)

From Stdlib Require Import Utf8 List Arith Lia Relation_Definitions Relation_Operators
  Operators_Properties.
From DTT Require Import
  core unscoped Util Ast SubstNotations RAsimpl Ast_rasimpl BasicAST Typing BasicMetaTheory
  MetaUtil Injectivity LongNormalForms Heads AnnotIrr Reduction ParallelEta ParallelBeta
  Commutation AbstractRewriting Simulation.

Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

Set Default Goal Selector "!".

(** Introductions *)
Definition is_intro (t : term) : bool :=
  match t with
  | lam _ _ _ _ _ | pair _ _ _ _ _ _ | star _ => true
  | _ => false
  end.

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

Fixpoint last_heads (H : list term) (m : term) : list term :=
  match H with
  | [] => []
  | [h] => if is_intro m then [] else [h]
  | _ :: H' => last_heads H' m
  end.

Lemma last_heads_incl H m :
  incl (last_heads H m) H.
Proof.
  induction H as [| h [| h' H] ih].
  - intros x [].
  - cbn. destruct (is_intro m). 1: intros x []. apply incl_refl.
  - change (last_heads (h :: h' :: H) m) with (last_heads (h' :: H) m).
    intros x hx. right. apply ih. assumption.
Qed.

Lemma neghs_incl Γ T H H' :
  neghs Γ T H →
  incl H' H →
  neghs Γ T H'.
Proof.
  intros hH hi. unfold neghs in *. rewrite Forall_forall in *.
  intros x hx. apply hH. apply hi. assumption.
Qed.

Lemma is_intro_eta h t :
  is_head h →
  is_intro (eta_exp h t) = true.
Proof.
  intros []. all: reflexivity.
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

Lemma cd_head_conv Γ T h :
  Γ ⊢ T ▹ h →
  Γ ⊢ T ▹ cd h ∧ canonical_conv Γ (cd h) h.
Proof.
  intros hTh. pose proof (negh_inv _ _ _ hTh) as hc.
  destruct hTh as [hh hT]. destruct hh as [i j A B | i j A B | k]. all: cbn in *.
  - destruct hc as [hA hB].
    assert (hA' : Γ ⊢< S i > A ≡ cd A : Sort i) by (apply cd_conv ; assumption).
    assert (hB' : Γ ,, (i , A) ⊢< S j > B ≡ cd B : Sort j) by (apply cd_conv ; assumption).
    split.
    + split. 1: constructor. cbn. eapply conv_trans. 1: eassumption. apply conv_pi'. all: assumption.
    + constructor. 1: apply conv_sym ; assumption.
      eapply conv_conv_ext. 2: eassumption. apply conv_sym. assumption.
  - destruct hc as [hA hB].
    assert (hA' : Γ ⊢< S i > A ≡ cd A : Sort i) by (apply cd_conv ; assumption).
    assert (hB' : Γ ,, (i , A) ⊢< S j > B ≡ cd B : Sort j) by (apply cd_conv ; assumption).
    split.
    + split. 1: constructor. cbn. eapply conv_trans. 1: eassumption. apply conv_sigma'. all: assumption.
    + constructor. 1: apply conv_sym ; assumption.
      eapply conv_conv_ext. 2: eassumption. apply conv_sym. assumption.
  - split. 1: split. 1: constructor. 1: assumption. constructor.
Qed.

(** Lemma 10.2(1) *)
Lemma cd_eta_intro Γ l m T h :
  Γ ⊢< l > m : T →
  Γ ⊢ T ▹ h →
  is_intro m = true →
  Γ ⊢< l > cd (eta_exp h m) ≈ cd m : T.
Proof.
  intros hm hTh hi.
  pose proof (negh_inv _ _ _ hTh) as hc.
  destruct (eta_typing _ _ _ _ _ hm hTh) as (-> & _ & _).
  destruct hTh as [hh hT].
  eapply annirr_conv_ty_sym. 2: eassumption.
  eapply type_conv in hm. 2: eassumption.
  destruct hh as [i j C D | i j C D | k]. all: cbn [hlvl eta_exp] in hc, hT, hm |- *.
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
    assert (hCC : Γ ⊢< S i > C ≡ cd C : Sort i) by (apply cd_conv ; assumption).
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
  is_head h →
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
  Γ ⊢ T ▹ h →
  is_intro m = false →
  cd (eta_exp h m) = eta_exp (cd h) (cd m) ∧
  Γ ⊢< l > cd (eta_exp h m) ≈ eta_exp h (cd m) : T.
Proof.
  intros hm hTh hi.
  assert (e : cd (eta_exp h m) = eta_exp (cd h) (cd m)).
  { apply cd_eta_nointro_eq. 2: assumption. apply hTh. }
  split. 1: assumption.
  rewrite e. destruct (cd_head_conv _ _ _ hTh) as [hTh' hc].
  eapply annirr_eta_gen. 1: apply hTh'. 2,3: eassumption.
  apply cd_refl. assumption.
Qed.

(** Lemma 10.2(3) *)
Lemma cd_etas Γ l m T H :
  Γ ⊢< l > m : T →
  neghs Γ T H →
  Γ ⊢< l > cd (etas H m) ≈ etas (last_heads H m) (cd m) : T.
Proof.
  intros hm hH. induction hH as [| h H hh hH ih].
  - cbn. apply cd_refl. assumption.
  - destruct H as [| h' H].
    + cbn. destruct (is_intro m) eqn:e.
      * apply cd_eta_intro. all: assumption.
      * apply cd_eta_nointro. all: assumption.
    + change (last_heads (h :: h' :: H) m) with (last_heads (h' :: H) m).
      eapply annirr_trans. 2: exact ih.
      cbn [etas]. apply cd_eta_intro. 2: assumption.
      * exact (proj1 (etas_typing _ _ _ _ (h' :: H) hm hH)).
      * apply is_intro_eta. inversion hH. apply H2.
Qed.

(** Lemma 10.2(4), for applications. *)
Lemma etas_pi_lam Γ i j A B H m :
  neghs Γ (Pi i j A B) H →
  H ≠ [] →
  is_lam (etas H m) = true.
Proof.
  intros hH hne. destruct hH as [| h H hh hH]. 1: contradiction.
  pose proof (negh_canonical _ _ _ _ _ hh (canonical_pi i j A B)
    (conv_refl _ _ _ _ (validity_conv_left _ _ _ _ _ (proj2 hh)))) as hc.
  inversion hc. subst. reflexivity.
Qed.

Lemma cd_app_etas Γ i j A B H m q :
  Γ ⊢< max i j > m : Pi i j A B →
  neghs Γ (Pi i j A B) H →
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
  - pose proof (negh_canonical _ _ _ _ _ hh (canonical_pi i j A B)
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
      assert (hBc : Γ ,, (i , A) ⊢< S j > B ≡ cd B' : Sort j).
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

End CdEta.
