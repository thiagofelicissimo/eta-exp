"""Generates the README of the repository, with the table linking the paper and the formalisation.

Run from the root of the repository: python3 rocq/tools/gen_readme.py > README.md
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
  ('Section 3: algorithmic normalisation', None),
  ('Weak head normal forms (Section 3.1)', [('HeadComparison.v', 'whnf')]),
  ('Definition 3.1 (weak head reduction)', [('WeakHeadFactorisation.v', 'red_w'), ('WeakHeadFactorisation.v', 'red_w_pred_beta')]),
  ('Weak head normal forms have no weak head reduction step, and are unique (Section 3.1)', [('WeakHeadFactorisation.v', 'wnf'), ('WeakHeadFactorisation.v', 'red_w_nf'), ('WeakHeadFactorisation.v', 'red_w_det'), ('WeakHeadFactorisation.v', 'red_w_nf_det'), ('WeakHeadFactorisation.v', 'wnf_whnf'), ('WeakHeadFactorisation.v', 'pred_iota_star_whnf')]),
  ('Definition 3.2 (normalisation algorithm)', [('Algorithm.v', 'whnf_ntype'), ('Algorithm.v', 'algo')]),
  ('Definition 3.3 (η-long β-normal forms)', [('LongNormalForms.v', 'spine'), ('LongNormalForms.v', 'pos_or_spine'), ('LongNormalForms.v', 'nf')]),
  ('Definition 3.5 (erasure)', [('Erasure.v', 'eterm'), ('Erasure.v', 'erase')]),
  ('Proposition 3.6', [('Erasure.v', 'erase_nf_ne'), ('Erasure.v', 'erase_nf'), ('Erasure.v', 'erase_ne')]),
  ('Section 4: completeness of the algorithm', None),
  ('Definition 4.1 (negative types)', [('NegativeTypes.v', 'nlvl'), ('NegativeTypes.v', 'neg')]),
  ('Definition 4.2 (spine comparison and head comparison)', [('HeadComparison.v', 'spine_cmp'), ('HeadComparison.v', 'head_cmp'), ('HeadComparison.v', 'head_cmp_canonical_conv')]),
  ('Lemma 4.3 (basic properties of spine and head comparison)', [('HeadComparison.v', 'spine_cmp_spine'), ('HeadComparison.v', 'spine_cmp_sym'), ('HeadComparison.v', 'spine_cmp_trans'), ('HeadComparison.v', 'spine_cmp_sound'), ('HeadComparison.v', 'head_cmp_spine'), ('HeadComparison.v', 'head_cmp_spine_cmp'), ('HeadComparison.v', 'head_cmp_whnf'), ('HeadComparison.v', 'canonical_conv_sym'), ('HeadComparison.v', 'canonical_conv_trans'), ('HeadComparison.v', 'canonical_conv_sound'), ('HeadComparison.v', 'head_cmp_sym'), ('HeadComparison.v', 'head_cmp_trans'), ('HeadComparison.v', 'head_cmp_sound')]),
  ('Lemma 4.4 (key lemma: weak head normalisation at non-negative types)', [('WeakHeadNormalForms.v', 'known_head_whnf')]),
  ('Instances of Lemma 4.4 used in Theorem 4.9', [('Algorithm.v', 'canonical_whnf'), ('Algorithm.v', 'zero_whnf'), ('Algorithm.v', 'succ_whnf'), ('Algorithm.v', 'spine_whnf')]),
  ('Corollary 4.5 (non-confusion of spines and canonical types)', [('WeakHeadNormalForms.v', 'spine_canonical_conv'), ('WeakHeadNormalForms.v', 'pos_or_spine_nonneg')]),
  ('Lemma 4.6 (subject reduction for weak head reduction)', [('WeakHeadNormalForms.v', 'red_w_conv'), ('WeakHeadNormalForms.v', 'red_w_star_conv')]),
  ('Lemma 4.7 (soundness of the algorithm)', [('Algorithm.v', 'wnf_typed'), ('Algorithm.v', 'whnf_ntype_pos_or_spine'), ('Algorithm.v', 'algo_sound_gen'), ('Algorithm.v', 'algo_sound')]),
  ('Lemma 4.8 (determinism of the algorithm)', [('Algorithm.v', 'algo_det')]),
  ('Theorem 4.9 (completeness of the algorithm)', [('Algorithm.v', 'algo_complete_gen'), ('Algorithm.v', 'algo_complete')]),
  ('Remark 4.10 (type-in-type)', [('Instances.v', 'DTTTypeInType')]),
  ('Corollary 4.11 (uniqueness of η-long β-normal forms)', [('Algorithm.v', 'long_unique'), ('Algorithm.v', 'erasure_conv')]),
  ('Corollary 4.12 (deciding conversion)', [('Algorithm.v', 'algo_total'), ('Algorithm.v', 'decide_conversion')]),
  ('Section 5: reduction', None),
  ('Definition 5.1 (parallel β-reduction)', [('Reduction.v', 'pred_beta'), ('Reduction.v', 'pred_beta_refl')]),
  ('Definition 5.2 (η-expansion of a term along a negative canonical type)', [('NegativeTypes.v', 'eta_exp')]),
  ('Lemma 5.3 (typing of η-expansions)', [('NegativeTypes.v', 'eta_typing')]),
  ('Definition 5.5 (iterated expansions)', [('NegativeTypes.v', 'etas'), ('NegativeTypes.v', 'neg_forms')]),
  ('Lemma 5.6 (properties of iterated expansions)', [('NegativeTypes.v', 'etas_app'), ('NegativeTypes.v', 'etas_subst'), ('NegativeTypes.v', 'neg_forms_subst'), ('NegativeTypes.v', 'etas_typing')]),
  ('Definition 5.7 (parallel η-expansion)', [('Reduction.v', 'peta')]),
  ('Lemma 5.8 (basic properties of ⇛η)', [('Reduction.v', 'peta_refl'), ('Reduction.v', 'peta_conv_sound'), ('Reduction.v', 'peta_ren'), ('Reduction.v', 'peta_conv_ctx')]),
  ('Definition 5.9 (βη-reduction)', [('BetaEta.v', 'tpbeta'), ('BetaEta.v', 'pred_be'), ('BetaEta.v', 'rstc')]),
  ('Lemma 5.10 (conversion equals βη-equality)', [('BetaEta.v', 'conv_convr_gen'), ('BetaEta.v', 'conv_convr')]),
  ('Lemma 5.11 (stacking expansions)', [('ParallelEta.v', 'peta_stack_r'), ('ParallelEta.v', 'peta_stack')]),
  ('Congruence steps ⇛η° (Section 5.6)', [('ParallelEta.v', 'pcong')]),
  ('Lemma 5.12 (inversion for ⇛η)', [ ('ParallelEta.v', 'peta_inv')]),
  ('Lemma 5.13 (substitution for ⇛η)', [('ParallelEta.v', 'peta_subst')]),
  ('Remark 5.14 (no expansions at ℕ)', [('ParallelEta.v', 'peta_nat_cong'), ('ParallelEta.v', 'peta_zero_inv'), ('ParallelEta.v', 'peta_succ_inv')]),
  ('Lemma 5.15 (basic properties of ⇛β)', [('ParallelBeta.v', 'pred_beta_pi_inv'), ('ParallelBeta.v', 'pred_beta_lam_inv'), ('ParallelBeta.v', 'pred_beta_subst'), ('ParallelBeta.v', 'pred_beta_etas')]),
  ('Lemma 5.16 (subject reduction)', [('ParallelBeta.v', 'pred_beta_conv'), ('ParallelBeta.v', 'pred_beta_typing')]),
  ('Section 6: weak head factorisation', None),
  ('Definition 6.1 (internal parallel reduction)', [('WeakHeadFactorisation.v', 'pred_iota')]),
  ('Lemma 6.2 (basic properties of ⇛ι)', [('WeakHeadFactorisation.v', 'pred_iota_pred_beta'), ('WeakHeadFactorisation.v', 'iota_inv'), ('WeakHeadFactorisation.v', 'pred_iota_star_inv')]),
  ('Lemma 6.3 (substitution with size)', [('WeakHeadFactorisation.v', 'pbs_subst'), ('WeakHeadFactorisation.v', 'pbs_subst_one')]),
  ('Lemma 6.4 (weak head factorisation of ⇛β)', [('WeakHeadFactorisation.v', 'w_factorisation_pbs'), ('WeakHeadFactorisation.v', 'w_factorisation_pred_beta')]),
  ('Lemma 6.5 (merge)', [('WeakHeadFactorisation.v', 'pred_iota_red_w')]),
  ('Lemma 6.6 (merge along weak head reductions)', [('WeakHeadFactorisation.v', 'pred_iota_red_w_star')]),
  ('Proposition 6.7 (weak head factorisation)', [('WeakHeadFactorisation.v', 'w_factorisation')]),
  ('Section 7: proof of the key lemma', None),
  ('Weak head normal forms at non-negative types', [('WeakHeadNormalForms.v', 'whnf_nonneg')]),
  ('Lemma 7.1 (head comparison of reducts)', [('WeakHeadNormalForms.v', 'pbeta_spine_cmp'), ('WeakHeadNormalForms.v', 'pbeta_head_cmp'), ('WeakHeadNormalForms.v', 'pbeta_star_head_cmp'), ('WeakHeadNormalForms.v', 'peta_spine_cmp'), ('WeakHeadNormalForms.v', 'peta_head_cmp'), ('WeakHeadNormalForms.v', 'peta_star_head_cmp')]),
  ('Lemma 7.2 (commutation of →w and ⇛β)', [('WeakHeadNormalForms.v', 'w_pbeta'), ('WeakHeadNormalForms.v', 'w_pbeta_star')]),
  ('Lemma 7.3 (eliminations of iterated expansions)', [('WeakHeadNormalForms.v', 'app_etas_w'), ('WeakHeadNormalForms.v', 'pi1_etas_w'), ('WeakHeadNormalForms.v', 'pi2_etas_w'), ('WeakHeadNormalForms.v', 'app_etas_w_conv'), ('WeakHeadNormalForms.v', 'pi1_etas_w_conv'), ('WeakHeadNormalForms.v', 'pi2_etas_w_conv')]),
  ('Lemma 7.4 (commutation of →w with congruence steps of ⇛η)', [('WeakHeadNormalForms.v', 'peta_w')]),
  ('Lemma 7.6 (expansions of spines)', [('WeakHeadNormalForms.v', 'spine_expansions')]),
  ('Lemma 7.7 (commutation, to weak head normal forms)', [('WeakHeadNormalForms.v', 'w_eta_comm')]),
  ('Lemma 7.8 (postponement of congruence steps of ⇛η after →w)', [('WeakHeadNormalForms.v', 'pc_app_inv_r'), ('WeakHeadNormalForms.v', 'w_peta')]),
  ('Lemma 7.9 (postponement, to weak head normal forms)', [('WeakHeadNormalForms.v', 'w_eta_post')]),
  ('Section 8.1: type-directed checkers', None),
  ('Proposition 8.1 (injectivity of spines at non-negative types)', [('SpineInjectivity.v', 'spine_injectivity')]),
  ('Section 8 (the variant without unit types)', [('Levels.v', 'Levels'), ('Instances.v', 'NatLevelsNoUnit'), ('Instances.v', 'DTTNatNoUnit')]),
  ('Definition 8.3 (weak head normalisation)', [('LazyChecking.v', 'whn')]),
  ('Theorem 8.4 (weak head normalisation without unit types)', [('LazyChecking.v', 'algo_whn'), ('LazyChecking.v', 'whn_no_unit')]),
  ('Section 8.2: untyped checker', None),
  ('Section 8.2 (injectivity of spines fails with unit types)', [('LazyChecking.v', 'x_app_conv'), ('LazyChecking.v', 'x_app_not_spine_cmp')]),
  ('Lemma 8.5 (strengthening for reduction-free normalisable terms)', [('LazyChecking.v', 'algo_ren_inv'), ('LazyChecking.v', 'strengthening_norm'), ('LazyChecking.v', 'strengthening_conv')]),
  ('Proposition 8.6 (injectivity of spines at all types, without unit types)', [('LazyChecking.v', 'spine_injectivity_all_gen'), ('LazyChecking.v', 'spine_injectivity_all')]),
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
