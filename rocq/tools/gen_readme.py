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
  ('Remark 2.3 (unit types)', [('UnitTypes.v', 'UnitTypes'), ('Instances.v', 'UnitsOff'), ('Instances.v', 'DTTNatNoUnit')]),
  ('Definition 2.4 (typing and conversion)', [('Typing.v', 'varty'), ('Typing.v', 'typing'), ('Typing.v', 'ConvCtx')]),
  ('Remark 2.5 (lifting)', [('Lift.v', 'lle'), ('Instances.v', 'lle_nat'), ('Lift.v', 'Lift'), ('Lift.v', 'type_Lift'), ('Lift.v', 'type_lift'), ('Lift.v', 'type_lower'), ('Lift.v', 'Lift_beta'), ('Lift.v', 'Lift_eta')]),
  ('Proposition 2.6(1) (weakening)', [('BasicMetaTheory.v', 'type_ren'), ('BasicMetaTheory.v', 'conv_ren')]),
  ('Proposition 2.6(2) (substitution)', [('BasicMetaTheory.v', 'subst_ty'), ('BasicMetaTheory.v', 'subst_conv')]),
  ('Proposition 2.6(3) (context conversion)', [('BasicMetaTheory.v', 'conv_in_ctx_ty'), ('BasicMetaTheory.v', 'conv_in_ctx_conv')]),
  ('Proposition 2.6(4) (validity)', [('BasicMetaTheory.v', 'validity_ty_ctx'), ('BasicMetaTheory.v', 'validity_ty_ty'), ('BasicMetaTheory.v', 'validity_conv_left'), ('BasicMetaTheory.v', 'validity_conv_right')]),
  ('Proposition 2.6(5) (inversion)', [('BasicMetaTheory.v', 'type_inv_data'), ('BasicMetaTheory.v', 'type_inv')]),
  ('Proposition 2.6(6) (uniqueness of types)', [('BasicMetaTheory.v', 'var_unique'), ('BasicMetaTheory.v', 'type_sort_unique')]),
  ('Definition 2.8 (componentwise conversion)', [('Injectivity.v', 'canonical_conv')]),
  ('Hypothesis 2.9 (injectivity and non-confusion of type formers)', [('Injectivity.v', 'canonical'), ('Injectivity.v', 'is_neg_canonical'), ('Injectivity.v', 'Injectivity')]),
  ('Inversion of introductions and of β-redexes, by Hypothesis 2.9 (proofs of Lemmas 2.12 and 5.3)', [('Injectivity.v', 'lam_pi_inv'), ('Injectivity.v', 'pair_sigma_inv'), ('Injectivity.v', 'app_lam_inv'), ('Injectivity.v', 'pi1_pair_inv'), ('Injectivity.v', 'pi2_pair_inv')]),
  ('Definition 2.10 (negative types)', [('Injectivity.v', 'nlvl'), ('Injectivity.v', 'neg')]),
  ('Whnes and whnfs (Section 2.5)', [('WeakHeadReduction.v', 'whne'), ('WeakHeadReduction.v', 'whnf')]),
  ('Definition 2.11 (weak head reduction)', [('WeakHeadReduction.v', 'red_w'), ('WeakHeadFactorisation.v', 'red_w_pred_beta')]),
  ('Whnfs have no weak head reduction step, and are unique (Section 2.5)', [('WeakHeadReduction.v', 'whnf_red_w'), ('WeakHeadReduction.v', 'red_w_det'), ('WeakHeadReduction.v', 'red_w_nf'), ('WeakHeadReduction.v', 'red_w_nf_det')]),
  ('Lemma 2.12 (subject reduction for weak head reduction)', [('WeakHeadReduction.v', 'red_w_conv'), ('WeakHeadReduction.v', 'red_w_star_conv')]),
  ('Section 3: algorithmic normalisation', None),
  ('Definition 3.1 (normalisation algorithm)', [('Algorithm.v', 'algo')]),
  ('Definition 3.2 (η-long β-normal forms)', [('Algorithm.v', 'pos_or_whne'), ('LongNormalForms.v', 'nf')]),
  ('Definition 3.3 (reduction-free normalisation)', [('LongNormalForms.v', 'rfn')]),
  ('Definition 3.5 (erasure)', [('Erasure.v', 'eterm'), ('Erasure.v', 'erase')]),
  ('Proposition 3.6', [('Erasure.v', 'erase_nf_ne'), ('Erasure.v', 'erase_nf'), ('Erasure.v', 'erase_ne')]),
  ('Section 4: completeness of the algorithm', None),
  ('Definition 4.1 (whne comparison and head comparison)', [('HeadComparison.v', 'whne_cmp'), ('HeadComparison.v', 'head_cmp'), ('HeadComparison.v', 'head_cmp_canonical_conv')]),
  ('Lemma 4.2 (basic properties of whne and head comparison)', [('HeadComparison.v', 'whne_cmp_whne'), ('HeadComparison.v', 'whne_cmp_per'), ('HeadComparison.v', 'whne_cmp_sound'), ('HeadComparison.v', 'whne_cmp_typing'), ('HeadComparison.v', 'head_cmp_whne'), ('HeadComparison.v', 'head_cmp_whne_cmp'), ('HeadComparison.v', 'head_cmp_whnf'), ('HeadComparison.v', 'canonical_conv_sym'), ('HeadComparison.v', 'canonical_conv_trans'), ('HeadComparison.v', 'head_cmp_per'), ('HeadComparison.v', 'whne_cmp_refl'), ('HeadComparison.v', 'head_cmp_refl')]),
  ('Lemma 4.3 (key lemma: weak head normalisation at non-negative types)', [('KeyLemma.v', 'known_head_whnf'), ('Completeness.v', 'key_lemma')]),
  ('Instances of Lemma 4.3 used in Theorem 4.7', [('Completeness.v', 'canonical_whnf'), ('Completeness.v', 'zero_whnf'), ('Completeness.v', 'succ_whnf'), ('Completeness.v', 'whne_whnf')]),
  ('Corollary 4.4 (injectivity of whnfs)', [('Completeness.v', 'whnf_injectivity')]),
  ('Non-confusion of whnes and canonical types, non-negative types (Section 4.2)', [('Completeness.v', 'whne_canonical_conv'), ('Completeness.v', 'pos_or_whne_nonneg')]),
  ('Lemma 4.5 (soundness of the algorithm)', [('Completeness.v', 'algo_sound_gen'), ('Completeness.v', 'algo_sound')]),
  ('Lemma 4.6 (determinism of the algorithm)', [('Completeness.v', 'algo_det')]),
  ('Theorem 4.7 (completeness of the algorithm)', [('Completeness.v', 'algo_complete_ne'), ('Completeness.v', 'algo_complete')]),
  ('Remark 4.8 (type-in-type)', [('Instances.v', 'DTTTypeInType')]),
  ('Corollary 4.9 (uniqueness of η-long β-normal forms)', [('Completeness.v', 'long_unique'), ('Completeness.v', 'erasure_conv')]),
  ('Corollary 4.10 (deciding conversion)', [('Completeness.v', 'algo_total'), ('Completeness.v', 'decide_conversion')]),
  ('Section 5: reduction', None),
  ('Definition 5.1 (parallel β-reduction)', [('Reduction.v', 'pred_beta'), ('Reduction.v', 'pred_beta_refl')]),
  ('Lemma 5.2 (basic properties of ⇛β)', [('ParallelBeta.v', 'pred_beta_lam_inv'), ('ParallelBeta.v', 'pred_beta_subst')]),
  ('Lemma 5.3 (subject reduction)', [('ParallelBeta.v', 'pred_beta_conv')]),
  ('Definition 5.5 (η-expansion of a term along a negative canonical type)', [('NegativeTypes.v', 'eta_exp')]),
  ('Lemma 5.6 (typing of η-expansions)', [('NegativeTypes.v', 'eta_typing')]),
  ('Stability under substitution (Section 5.2)', [('NegativeTypes.v', 'eta_exp_subst'), ('NegativeTypes.v', 'neg_subst')]),
  ('Definition 5.7 (iterated expansions)', [('NegativeTypes.v', 'etas'), ('NegativeTypes.v', 'neg_forms')]),
  ('Definition 5.8 (parallel η-expansion)', [('Reduction.v', 'peta')]),
  ('Lemma 5.9 (basic properties of ⇛η)', [('Reduction.v', 'peta_refl'), ('Reduction.v', 'peta_conv_sound'), ('Reduction.v', 'peta_ren'), ('ParallelEta.v', 'peta_subst')]),
  ('Lemma 5.10 (stacking expansions)', [('ParallelEta.v', 'peta_stack_r')]),
  ('Inner steps ⇛η° (Section 5.3)', [('ParallelEta.v', 'pcong')]),
  ('Lemma 5.11 (inversion for ⇛η)', [ ('ParallelEta.v', 'peta_inv')]),
  ('Lemma 5.12 (no expansions at ℕ)', [('ParallelEta.v', 'peta_nat_cong'), ('ParallelEta.v', 'peta_zero_inv'), ('ParallelEta.v', 'peta_succ_inv')]),
  ('Definition 5.13 (βη-reduction)', [('BetaEta.v', 'tpbeta'), ('BetaEta.v', 'pred_be'), ('BetaEta.v', 'stc')]),
  ('Lemma 5.14 (conversion equals βη-equality)', [('BetaEta.v', 'conv_convr_gen'), ('BetaEta.v', 'conv_convr')]),
  ('Section 6: weak head factorisation', None),
  ('Definition 6.1 (internal parallel reduction)', [('WeakHeadFactorisation.v', 'pred_iota')]),
  ('Lemma 6.2 (basic properties of ⇛ι)', [('WeakHeadFactorisation.v', 'pred_iota_pred_beta'), ('WeakHeadFactorisation.v', 'pred_iota_whne'), ('WeakHeadFactorisation.v', 'pred_iota_whnf'), ('WeakHeadFactorisation.v', 'pred_iota_star_whnf')]),
  ('Lemma 6.3 (substitution with size)', [('WeakHeadFactorisation.v', 'pbs_subst'), ('WeakHeadFactorisation.v', 'pbs_subst_one')]),
  ('Lemma 6.4 (weak head factorisation of ⇛β)', [('WeakHeadFactorisation.v', 'w_factorisation_pbs'), ('WeakHeadFactorisation.v', 'w_factorisation_pred_beta')]),
  ('Lemma 6.5 (merge)', [('WeakHeadFactorisation.v', 'pred_iota_red_w')]),
  ('Lemma 6.6 (factorisation along weak head reductions)', [('WeakHeadFactorisation.v', 'pred_beta_red_w_star')]),
  ('Proposition 6.7 (weak head factorisation)', [('WeakHeadFactorisation.v', 'w_factorisation')]),
  ('Section 7: proof of the key lemma', None),
  ('Lemma 7.1 (head comparison of β-reducts)', [('KeyLemma.v', 'pbeta_whne_cmp'), ('KeyLemma.v', 'pbeta_head_cmp'), ('KeyLemma.v', 'pbeta_star_head_cmp')]),
  ('Lemma 7.2 (transport across backward β-steps)', [('KeyLemma.v', 'w_factorisation_whnf')]),
  ('Lemma 7.3 (commutation of →w and ⇛β)', [('KeyLemma.v', 'w_pbeta'), ('KeyLemma.v', 'w_pbeta_star')]),
  ('Lemma 7.4 (transport across forward β-steps)', [('KeyLemma.v', 'w_pbeta_whnf')]),
  ('Lemma 7.5 (eliminations of iterated expansions)', [('KeyLemma.v', 'app_etas_w'), ('KeyLemma.v', 'pi1_etas_w'), ('KeyLemma.v', 'pi2_etas_w')]),
  ('Lemma 7.6 (commutation of →w with inner steps of ⇛η)', [('KeyLemma.v', 'peta_w')]),
  ('Whnfs at non-negative types', [('KeyLemma.v', 'whnf_nonneg')]),
  ('Lemma 7.8 (expansions of whnfs)', [('KeyLemma.v', 'peta_whnf_expansions'), ('KeyLemma.v', 'peta_head_cmp_l'), ('KeyLemma.v', 'whne_expansions')]),
  ('Lemma 7.9 (transport across forward η-steps)', [('KeyLemma.v', 'peta_w_star'), ('KeyLemma.v', 'w_eta_comm')]),
  ('Lemma 7.10 (postponement of ⇛η after →w)', [('KeyLemma.v', 'pc_app_inv_r'), ('KeyLemma.v', 'w_peta_cong'), ('KeyLemma.v', 'w_peta')]),
  ('Lemma 7.11 (expansions to whnfs)', [('KeyLemma.v', 'peta_whnf_head_cmp'), ('KeyLemma.v', 'peta_head_cmp_r'), ('KeyLemma.v', 'peta_whne_cmp')]),
  ('Lemma 7.12 (transport across backward η-steps)', [('KeyLemma.v', 'w_peta_star'), ('KeyLemma.v', 'w_eta_post')]),
  ('Section 8: conversion checkers', None),
  ('Section 8 (soundness of the type-first checker)', [('TypeFirst.v', 'tf_sound_gen'), ('TypeFirst.v', 'tf_sound')]),
  ('Section 8 (soundness of the term-first checker)', [('TermFirst.v', 'lz_sound_gen'), ('TermFirst.v', 'lz_sound')]),
  ('Section 8 (soundness of the untyped checker)', [('Untyped.v', 'ut_sound_gen'), ('Untyped.v', 'ut_sound')]),
  ('Section 8.1: type-first checker', None),
  ('Figure 4 (type-first checker)', [('TypeFirst.v', 'tf')]),
  ('Section 8.1 (completeness of the type-first checker)', [('TypeFirst.v', 'tf_complete_gen'), ('TypeFirst.v', 'tf_complete')]),
  ('Section 8.2: term-first checker', None),
  ('Figures 5 and 6 (term-first checker)', [('TermFirst.v', 'lz')]),
  ('Definition 8.2 (weak head normalisation)', [('LazyChecking.v', 'whn')]),
  ('Theorem 8.3 (weak head normalisation without unit types)', [('LazyChecking.v', 'algo_whn'), ('LazyChecking.v', 'whn_no_unit')]),
  ('Section 8.2 (completeness of the term-first checker)', [('TermFirst.v', 'lz_complete_ne'), ('TermFirst.v', 'lz_complete_gen'), ('TermFirst.v', 'lz_complete'), ('TermFirst.v', 'lz_of_tf'), ('TermFirst.v', 'lz_complete_no_unit')]),
  ('Section 8.3: untyped checker', None),
  ('Figure 7 (untyped checker)', [('Untyped.v', 'ut')]),
  ('Section 8.3 (the untyped checker succeeds whenever the term-first checker does, and is complete without unit types)', [('Untyped.v', 'ut_ren_inv'), ('Untyped.v', 'ut_of_lz'), ('Untyped.v', 'ut_complete')]),
  ('Section 8.3 (injectivity of whnes fails with unit types)', [('LazyChecking.v', 'x_app_conv'), ('LazyChecking.v', 'x_app_not_whne_cmp')]),
  ('Lemma 8.4 (injectivity of neutral normalisation)', [('LazyChecking.v', 'algo_ne_inj')]),
  ('Proposition 8.5 (injectivity of whnes at all types, without unit types)', [('LazyChecking.v', 'algo_ren_inv'), ('LazyChecking.v', 'algo_whne_ne'), ('LazyChecking.v', 'whne_injectivity_all')]),
]

DECL = r'^\s*(?:#\[[^\]]*\]\s*)?(Inductive|Lemma|Theorem|Corollary|Proposition|Definition|Fixpoint|Class|Instance|Example|Module Type|Module)\s+%s\b'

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
# The files of the development, in the order of _CoqProject, with the title of their
# header comment; the generated files of autosubst/ are grouped in one row.
files = []
for l in open('rocq/_CoqProject').read().split('\n'):
    if not l.startswith('theories/') or l.startswith('theories/Extra/'):
        continue
    f = l[len('theories/'):]
    if f.startswith('autosubst/'):
        if not any(r.startswith('| [`autosubst/`]') for r in files):
            files.append('| [`autosubst/`](%sautosubst/) | Syntax and substitutions, generated by Autosubst from [`Ast.sig`](%sautosubst/Ast.sig) (Definition 2.1) |' % (T, T))
        continue
    m = re.match(r'\(\*\* \* (.*?)( \*\))?$', open(T + f).readline().strip())
    if not m:
        sys.exit('no title: %s' % f)
    files.append('| [`%s`](%s%s) | %s |' % (f, T, f, m.group(1)))
tpl = open('rocq/tools/README.template.md').read()
# The table of contents, from the sections (##) of the template, with GitHub's anchors.
def anchor(h):
    return re.sub(r'[^\w\- ]', '', h.lower()).replace(' ', '-')
toc = ['**Contents**', '']
for l in tpl.split('\n'):
    if l.startswith('## '):
        toc.append('- [%s](#%s)' % (l[3:], anchor(l[3:])))
print(tpl.replace('{{TOC}}', '\n'.join(toc)).replace('{{TABLE}}', '\n'.join(out)).replace('{{FILES}}', '\n'.join(files)), end='')
