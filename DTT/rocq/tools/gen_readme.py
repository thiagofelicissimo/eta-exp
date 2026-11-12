"""Generates the README of DTT, with the table linking the paper and the formalisation.

Run from the DTT directory: python3 rocq/tools/gen_readme.py > README.md
"""
import re, sys

T = 'rocq/theories/'

# (paper item, [(file, declaration)]); a declaration None links to the file.
TABLE = [
  ('Section 2: the type system', None),
  ('Definition 2.1 (level structures)', [('Levels.v', 'Levels')]),
  ('Definition 2.1 (terms and contexts)', [('autosubst/Ast.sig', None), ('Typing.v', 'ctx')]),
  ('Remark 2.2 (level structures: natural numbers and type-in-type)', [('Instances.v', 'NatLevels'), ('Instances.v', 'DTTNat'), ('Instances.v', 'TypeInType'), ('Instances.v', 'DTTTypeInType')]),
  ('Definition 2.3 (typing and conversion)', [('Typing.v', 'varty'), ('Typing.v', 'typing'), ('Typing.v', 'ConvCtx')]),
  ('Proposition 2.5(1) (weakening)', [('BasicMetaTheory.v', 'type_ren'), ('BasicMetaTheory.v', 'conv_ren')]),
  ('Proposition 2.5(2) (substitution)', [('BasicMetaTheory.v', 'subst_ty'), ('BasicMetaTheory.v', 'subst_conv')]),
  ('Proposition 2.5(3) (context conversion)', [('BasicMetaTheory.v', 'conv_in_ctx_ty'), ('BasicMetaTheory.v', 'conv_in_ctx_conv')]),
  ('Proposition 2.5(4) (validity)', [('BasicMetaTheory.v', 'validity_ty_ctx'), ('BasicMetaTheory.v', 'validity_ty_ty'), ('BasicMetaTheory.v', 'validity_conv_left'), ('BasicMetaTheory.v', 'validity_conv_right')]),
  ('Proposition 2.5(5) (inversion)', [('BasicMetaTheory.v', 'type_inv_data'), ('BasicMetaTheory.v', 'type_inv')]),
  ('Proposition 2.5(6) (uniqueness of types)', [('BasicMetaTheory.v', 'var_unique'), ('BasicMetaTheory.v', 'type_sort_unique')]),
  ('Definition 2.7 (componentwise conversion)', [('Injectivity.v', 'canonical_conv')]),
  ('Hypothesis 2.8 (injectivity and non-confusion of type formers)', [('Injectivity.v', 'canonical'), ('Injectivity.v', 'is_neg_canonical'), ('Injectivity.v', 'Injectivity')]),
  ('Section 3: η-long β-normal forms and annotation irrelevance', None),
  ('Definition 3.1 (η-long β-normal forms)', [('LongNormalForms.v', 'spine'), ('LongNormalForms.v', 'pos_or_spine'), ('LongNormalForms.v', 'nf')]),
  ('Definition 3.3 (annotation irrelevance)', [('AnnotIrr.v', 'annirr')]),
  ('Lemma 3.4 (basic properties of annotation irrelevance)', [('AnnotIrr.v', 'annirr_refl'), ('AnnotIrr.v', 'annirr_ren'), ('AnnotIrr.v', 'annirr_conv_ctx'), ('AnnotIrr.v', 'annirr_conv')]),
  ('Lemma 3.5 (symmetry and transitivity)', [('AnnotIrr.v', 'annirr_sym'), ('AnnotIrr.v', 'annirr_trans')]),
  ('Lemma 3.6 (substitution for annotation irrelevance)', [('AnnotIrr.v', 'annirr_subst')]),
  ('Definition 3.7 (erasure)', [('Erasure.v', 'eterm'), ('Erasure.v', 'erase')]),
  ('Lemma 3.8', [('Erasure.v', 'annirr_erase')]),
  ('Proposition 3.9', [('Erasure.v', 'erase_nf'), ('Erasure.v', 'erase_ne')]),
  ('Weak head normal forms (Section 3.4)', [('HeadComparison.v', 'whnf')]),
  ('Definition 3.10 (spine comparison and head comparison)', [('HeadComparison.v', 'spine_cmp'), ('HeadComparison.v', 'head_cmp'), ('HeadComparison.v', 'head_cmp_canonical_conv'), ('HeadComparison.v', 'canonical_conv_head_cmp')]),
  ('Lemma 3.11 (basic properties of spine and head comparison)', [('HeadComparison.v', 'spine_cmp_spine'), ('HeadComparison.v', 'spine_cmp_sym'), ('HeadComparison.v', 'spine_cmp_trans'), ('HeadComparison.v', 'spine_cmp_sound'), ('HeadComparison.v', 'annirr_spine_cmp'), ('HeadComparison.v', 'head_cmp_spine'), ('HeadComparison.v', 'head_cmp_spine_cmp'), ('HeadComparison.v', 'head_cmp_whnf'), ('HeadComparison.v', 'head_cmp_sym'), ('HeadComparison.v', 'head_cmp_trans'), ('HeadComparison.v', 'head_cmp_sound'), ('HeadComparison.v', 'annirr_head_cmp')]),
  ('Section 4: reduction', None),
  ('Definition 4.1 (β-reduction)', [('Reduction.v', 'red_beta')]),
  ('Definition 4.2 (negative types)', [('NegativeTypes.v', 'nlvl'), ('NegativeTypes.v', 'neg')]),
  ('Definition 4.3 (η-expansion of a term along a negative canonical type)', [('NegativeTypes.v', 'eta_exp')]),
  ('Lemma 4.4 (typing of η-expansions)', [('NegativeTypes.v', 'eta_typing')]),
  ('Lemma 4.5 (compatibility with expansions)', [('AnnotIrr.v', 'annirr_eta'), ('AnnotIrr.v', 'annirr_eta_inj')]),
  ('Definition 4.7 (iterated expansions)', [('NegativeTypes.v', 'etas'), ('NegativeTypes.v', 'neg_forms')]),
  ('Lemma 4.8 (properties of iterated expansions)', [('NegativeTypes.v', 'etas_app'), ('NegativeTypes.v', 'etas_subst'), ('NegativeTypes.v', 'neg_forms_subst'), ('NegativeTypes.v', 'etas_typing'), ('Reduction.v', 'app_etas'), ('Reduction.v', 'pi1_etas'), ('Reduction.v', 'pi2_etas')]),
  ('Definition 4.9 (η-expansion)', [('Reduction.v', 'red_eta')]),
  ('Lemma 4.10', [('Reduction.v', 'red_eta_conv'), ('Reduction.v', 'red_eta_typing_l'), ('Reduction.v', 'red_eta_typing_r')]),
  ('Definition 4.11 (βη-reduction)', [('BetaEta.v', 'red_be'), ('BetaEta.v', 'convr')]),
  ('Lemma 4.12 (conversion and βη-reduction)', [('BetaEta.v', 'conv_convr_gen'), ('BetaEta.v', 'conv_convr')]),
  ('Section 5: parallel η-expansion', None),
  ('Definition 5.1 (parallel η-expansion)', [('ParallelEta.v', 'peta')]),
  ('Lemma 5.2 (basic properties of ⇛η)', [('ParallelEta.v', 'peta_refl'), ('ParallelEta.v', 'peta_conv_sound'), ('ParallelEta.v', 'peta_ren'), ('ParallelEta.v', 'peta_conv_ctx'), ('ParallelEta.v', 'red_eta_peta'), ('ParallelEta.v', 'peta_red_eta')]),
  ('Lemma 5.3 (stacking expansions)', [('ParallelEta.v', 'peta_stack_r'), ('ParallelEta.v', 'peta_stack')]),
  ('Lemma 5.4 (inversion for ⇛η)', [('ParallelEta.v', 'pcong'), ('ParallelEta.v', 'peta_inv')]),
  ('Theorem 5.5 (diamond property for ⇛η)', [('ParallelEta.v', 'peta_diamond')]),
  ('Lemma 5.6 (substitution for ⇛η)', [('ParallelEta.v', 'peta_subst')]),
  ('Remark 5.7 (no expansions at ℕ)', [('ParallelEta.v', 'peta_nat_cong'), ('ParallelEta.v', 'peta_zero_inv'), ('ParallelEta.v', 'peta_succ_inv')]),
  ('Lemma 5.8(1) (inversion of ⇛η*)', [('ParallelEta.v', 'shape'), ('ParallelEta.v', 'peta_star_inv_shape')]),
  ('Lemma 5.8(2)', [('ParallelEta.v', 'peta_star_inv_var'), ('ParallelEta.v', 'peta_star_inv_zero'), ('ParallelEta.v', 'peta_star_inv_succ'), ('ParallelEta.v', 'peta_star_inv_app'), ('ParallelEta.v', 'peta_star_inv_pi1'), ('ParallelEta.v', 'peta_star_inv_pi2'), ('ParallelEta.v', 'peta_star_inv_rec')]),
  ('Lemma 5.8(3)', [('ParallelEta.v', 'peta_star_spine')]),
  ('Lemma 5.9 (expansions of spines)', [('ParallelEta.v', 'peta_spine_etas')]),
  ('Section 6: parallel β-reduction', None),
  ('Definition 6.1 (parallel β-reduction)', [('ParallelBeta.v', 'pred_beta')]),
  ('Lemma 6.2 (basic properties of ⇛β)', [('ParallelBeta.v', 'pred_beta_refl'), ('ParallelBeta.v', 'red_beta_pred_beta'), ('ParallelBeta.v', 'pred_beta_red_beta_star'), ('ParallelBeta.v', 'pred_beta_pi_inv'), ('ParallelBeta.v', 'pred_beta_lam_inv'), ('ParallelBeta.v', 'pred_beta_subst'), ('ParallelBeta.v', 'pred_beta_etas')]),
  ('Lemma 6.3 (subject reduction)', [('ParallelBeta.v', 'pred_beta_conv'), ('ParallelBeta.v', 'pred_beta_typing')]),
  ('Definition 6.4 (complete development)', [('ParallelBeta.v', 'cd')]),
  ('Lemma 6.5 (triangle property)', [('ParallelBeta.v', 'triangle')]),
  ('Theorem 6.6 (diamond property for ⇛β)', [('ParallelBeta.v', 'pred_beta_diamond')]),
  ('Section 7: commutation', None),
  ('Definition 7.1 (head reduction)', [('Commutation.v', 'red_head')]),
  ('Lemma 7.2 (inversion for ⇛η on introductions)', [('Commutation.v', 'peta_lam_inv'), ('Commutation.v', 'peta_pair_inv')]),
  ('Lemma 7.3 (variable substitution reflects ⇛β)', [('Commutation.v', 'pred_beta_ren_reflect'), ('Commutation.v', 'pred_beta_var_reflect')]),
  ('Lemma 7.4 (⇛β absorbs head reduction)', [('Commutation.v', 'absorption')]),
  ('Theorem 7.6 (commutation)', [('Commutation.v', 'commutation')]),
  ('Section 8: confluence', None),
  ('Lemma 8.1 (strip)', [('AbstractRewriting.v', 'strip'), ('AbstractRewriting.v', 'strip_nsteps')]),
  ('Lemma 8.2 (tiling)', [('AbstractRewriting.v', 'tiling')]),
  ('Lemma 8.3 (Hindley–Rosen)', [('AbstractRewriting.v', 'hindley_rosen')]),
  ('Definition 8.4', [('Confluence.v', 'tpbeta'), ('Confluence.v', 'pred_be')]),
  ('Theorem 8.5 (confluence)', [('Confluence.v', 'confluence')]),
  ('Corollary 8.6 (Church–Rosser)', [('Confluence.v', 'church_rosser')]),
  ('Section 9: transporting reductions along annotation irrelevance', None),
  ('Proposition 9.1 (simulation)', [('Simulation.v', 'peta_simulation')]),
  ('Lemma 9.2 (simulation of ⇛β)', [('Simulation.v', 'annirr_pbeta')]),
  ('Section 10: η-postponement', None),
  ('Lemma 10.2 (complete developments absorb expansions)', [('Postponement.v', 'cd_eta_intro'), ('Postponement.v', 'cd_eta_nointro'), ('Postponement.v', 'last_forms'), ('Postponement.v', 'cd_etas'), ('Postponement.v', 'cd_app_etas'), ('Postponement.v', 'cd_pi1_etas'), ('Postponement.v', 'cd_pi2_etas')]),
  ('Theorem 10.3 (parallel η-postponement)', [('Postponement.v', 'peta_cd_core'), ('Postponement.v', 'parallel_postponement')]),
  ('Lemma 10.4', [('Postponement.v', 'postpone_normal_n'), ('Postponement.v', 'postpone_normal')]),
  ('Lemma 10.5 (η-postponement up to β-reducts of the target)', [('Postponement.v', 'postponement_gen')]),
  ('Section 11: weak head normal forms at non-negative types', None),
  ('Weak head normal forms at non-negative types', [('WeakHeadNormalForms.v', 'whnf_nonneg')]),
  ('Lemma 11.1 (head comparison of reducts)', [('WeakHeadNormalForms.v', 'pbeta_spine_cmp'), ('WeakHeadNormalForms.v', 'pbeta_head_cmp'), ('WeakHeadNormalForms.v', 'pbeta_star_head_cmp'), ('WeakHeadNormalForms.v', 'peta_star_spine_cmp'), ('WeakHeadNormalForms.v', 'peta_star_head_cmp')]),
  ('Lemma 11.2 (postponement to weak head normal forms)', [('WeakHeadNormalForms.v', 'postponement_head')]),
  ('Lemma 11.3 (reducts of spines at non-negative types)', [('WeakHeadNormalForms.v', 'pred_be_spine_step'), ('WeakHeadNormalForms.v', 'spine_reducts')]),
  ('Lemma 11.4 (reducts of weak head normal forms)', [('WeakHeadNormalForms.v', 'canonical_reducts'), ('WeakHeadNormalForms.v', 'zero_reducts'), ('WeakHeadNormalForms.v', 'succ_reducts'), ('WeakHeadNormalForms.v', 'reducts_head')]),
  ('Lemma 11.5 (terms convertible to a weak head normal form)', [('WeakHeadNormalForms.v', 'conv_head')]),
  ('Corollary 11.6 (non-confusion of spines and canonical types)', [('WeakHeadNormalForms.v', 'spine_canonical_conv'), ('WeakHeadNormalForms.v', 'pos_or_spine_nonneg')]),
  ('Section 12: weak head factorisation', None),
  ('Definition 12.1 (weak head reduction)', [('WeakHeadFactorisation.v', 'red_w'), ('WeakHeadFactorisation.v', 'red_w_red_beta')]),
  ('Definition 12.2 (internal parallel reduction)', [('WeakHeadFactorisation.v', 'pred_iota')]),
  ('Lemma 12.3', [('WeakHeadFactorisation.v', 'pred_iota_pred_beta'), ('WeakHeadFactorisation.v', 'iota_inv'), ('WeakHeadFactorisation.v', 'pred_iota_star_inv')]),
  ('Lemma 12.4 (substitution with size)', [('WeakHeadFactorisation.v', 'pbs_subst'), ('WeakHeadFactorisation.v', 'pbs_subst_one')]),
  ('Lemma 12.5 (weak head factorisation of ⇛β)', [('WeakHeadFactorisation.v', 'w_factorisation_pbs'), ('WeakHeadFactorisation.v', 'w_factorisation_pred_beta')]),
  ('Lemma 12.6', [('WeakHeadFactorisation.v', 'pred_iota_red_w')]),
  ('Lemma 12.7', [('WeakHeadFactorisation.v', 'pred_iota_red_w_star')]),
  ('Theorem 12.8 (weak head factorisation)', [('WeakHeadFactorisation.v', 'w_factorisation')]),
  ('Section 13: completeness of type-directed normalisation', None),
  ('Definition 13.1 (normalisation algorithm)', [('Algorithm.v', 'wnf'), ('Algorithm.v', 'red_w_nf'), ('Algorithm.v', 'red_w_det'), ('Algorithm.v', 'red_w_nf_det'), ('Algorithm.v', 'whnf_ntype'), ('Algorithm.v', 'algo')]),
  ('Lemma 13.2 (weak head normalisation at non-negative types)', [('Algorithm.v', 'pred_iota_star_whnf'), ('Algorithm.v', 'wnf_whnf'), ('Algorithm.v', 'head_whnf'), ('Algorithm.v', 'canonical_whnf'), ('Algorithm.v', 'zero_whnf'), ('Algorithm.v', 'succ_whnf'), ('Algorithm.v', 'spine_whnf')]),
  ('Theorem 13.3 (completeness of the algorithm)', [('Algorithm.v', 'algo_complete_gen'), ('Algorithm.v', 'algo_complete')]),
  ('Remark 13.4 (type-in-type)', [('Instances.v', 'DTTTypeInType')]),
  ('Lemma 13.5 (soundness of the algorithm)', [('Algorithm.v', 'wnf_typed'), ('Algorithm.v', 'whnf_ntype_pos_or_spine'), ('Algorithm.v', 'algo_sound_gen'), ('Algorithm.v', 'algo_sound')]),
  ('Lemma 13.6 (determinism of the algorithm)', [('Algorithm.v', 'algo_det')]),
  ('Corollary 13.7 (uniqueness of η-long β-normal forms)', [('Algorithm.v', 'long_unique')]),
  ('Corollary 13.8', [('Algorithm.v', 'erasure_conv')]),
  ('Corollary 13.9 (reduction-free normalisation implies algorithmic normalisation)', [('Algorithm.v', 'algo_total')]),
  ('Corollary 13.10 (deciding conversion)', [('Algorithm.v', 'decide_conversion')]),
  ('Section 14.1 (bonus): injectivity of spines at non-negative types', None),
  ('Theorem 14.1 (injectivity of spines at non-negative types)', [('SpineInjectivity.v', 'spine_injectivity')]),
]

DECL = r'^\s*(Inductive|Lemma|Theorem|Corollary|Proposition|Definition|Fixpoint|Class|Example|Module Type|Module)\s+%s\b'

def link(f, name):
    path = T + f
    if name is None:
        return '[`%s`](%s)' % (f, path)
    lines = open(path).read().split('\n')
    for i, l in enumerate(lines):
        if re.match(DECL % re.escape(name), l):
            return '[`%s`](%s#L%d)' % (name, path, i + 1)
    sys.exit('not found: %s in %s' % (name, f))

out = []
for item, decls in TABLE:
    if decls is None:
        out.append('| **%s** | |' % item)
    else:
        out.append('| %s | %s |' % (item, ', '.join(link(f, n) for f, n in decls)))
tpl = open('rocq/tools/README.template.md').read()
print(tpl.replace('{{TABLE}}', '\n'.join(out)), end='')
