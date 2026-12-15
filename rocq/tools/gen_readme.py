"""Generates the README of the repository, with the table linking the report and the formalisation.

Run from the root of the repository: python3 rocq/tools/gen_readme.py > README.md
"""
import re, sys

T = 'rocq/theories/'

# (report item, [(file, declaration)]); a declaration None links to the file.
TABLE = [
  ('Section 2: the type theory', None),
  ('Definition 2.1 (level structures)', [('Levels.v', 'Levels')]),
  ('Definition 2.1 (terms and contexts)', [('autosubst/Ast.sig', None), ('Typing.v', 'ctx')]),
  ('Remark 2.2 (level structures: natural numbers and type-in-type)', [('Instances.v', 'NatLevels'), ('Instances.v', 'DTTNat'), ('Instances.v', 'TypeInType'), ('Instances.v', 'DTTTypeInType')]),
  ('Remark 2.3 (unit types)', [('UnitTypes.v', 'UnitTypes'), ('Instances.v', 'UnitsOff'), ('Instances.v', 'DTTNatNoUnit')]),
  ('Definition 2.4 (typing and conversion)', [('Typing.v', 'varty'), ('Typing.v', 'typing'), ('Typing.v', 'ConvCtx')]),
  ('Proposition 2.5(1) (weakening)', [('BasicMetaTheory.v', 'type_ren'), ('BasicMetaTheory.v', 'conv_ren')]),
  ('Proposition 2.5(2) (substitution)', [('BasicMetaTheory.v', 'subst_ty'), ('BasicMetaTheory.v', 'subst_conv')]),
  ('Proposition 2.5(3) (context conversion)', [('BasicMetaTheory.v', 'conv_in_ctx_ty'), ('BasicMetaTheory.v', 'conv_in_ctx_conv')]),
  ('Proposition 2.5(4) (validity)', [('BasicMetaTheory.v', 'validity_ty_ctx'), ('BasicMetaTheory.v', 'validity_ty_ty'), ('BasicMetaTheory.v', 'validity_conv_left'), ('BasicMetaTheory.v', 'validity_conv_right')]),
  ('Proposition 2.5(5) (inversion)', [('BasicMetaTheory.v', 'type_inv_data'), ('BasicMetaTheory.v', 'type_inv')]),
  ('Proposition 2.5(6) (uniqueness of types)', [('BasicMetaTheory.v', 'var_unique'), ('BasicMetaTheory.v', 'type_sort_unique')]),
  ('Remark 2.7 (lifting)', [('Lift.v', 'lle'), ('Instances.v', 'lle_nat'), ('Lift.v', 'Lift'), ('Lift.v', 'type_Lift'), ('Lift.v', 'type_lift'), ('Lift.v', 'type_lower'), ('Lift.v', 'Lift_beta'), ('Lift.v', 'Lift_eta')]),
  ('Definition 2.8 (componentwise conversion)', [('Injectivity.v', 'canonical_conv')]),
  ('Hypothesis 2.9 (injectivity and disjointness of type formers)', [('Injectivity.v', 'canonical'), ('Injectivity.v', 'is_neg_canonical'), ('Injectivity.v', 'Injectivity')]),
  ('Inversion of introductions and of β-redexes, by Hypothesis 2.9 (used for Lemmas 2.12 and 4.11)', [('Injectivity.v', 'lam_pi_inv'), ('Injectivity.v', 'pair_sigma_inv'), ('Injectivity.v', 'app_lam_inv'), ('Injectivity.v', 'pi1_pair_inv'), ('Injectivity.v', 'pi2_pair_inv')]),
  ('Definition 2.10 (negative types)', [('Injectivity.v', 'nlvl'), ('Injectivity.v', 'neg')]),
  ('Whnes and whnfs (Section 2.5)', [('WeakHeadReduction.v', 'whne'), ('WeakHeadReduction.v', 'whnf')]),
  ('Definition 2.11 (weak-head reduction)', [('WeakHeadReduction.v', 'red_w'), ('WeakHeadFactorisation.v', 'red_w_pred_beta')]),
  ('Whnfs have no weak-head reduction step, and are unique (Section 2.5)', [('WeakHeadReduction.v', 'whnf_red_w'), ('WeakHeadReduction.v', 'red_w_det'), ('WeakHeadReduction.v', 'red_w_nf'), ('WeakHeadReduction.v', 'red_w_nf_det')]),
  ('Lemma 2.12 (subject reduction for weak-head reduction)', [('WeakHeadReduction.v', 'red_w_conv'), ('WeakHeadReduction.v', 'red_w_star_conv')]),
  ('Section 3: algorithmic normalisation', None),
  ('Definition 3.1 (normalisation algorithm)', [('Algorithm.v', 'algo')]),
  ('Definition 3.2 (η-long β-normal forms)', [('Algorithm.v', 'pos_or_whne'), ('LongNormalForms.v', 'nf')]),
  ('Definition 3.3 (reduction-free normalisation)', [('LongNormalForms.v', 'rfn')]),
  ('Definition 3.4 (erasure)', [('Erasure.v', 'eterm'), ('Erasure.v', 'erase')]),
  ('Proposition 3.5', [('Erasure.v', 'erase_nf_ne'), ('Erasure.v', 'erase_nf'), ('Erasure.v', 'erase_ne')]),
  ('Definition 3.6 (whne comparison and head comparison)', [('HeadComparison.v', 'whne_cmp'), ('HeadComparison.v', 'head_cmp'), ('HeadComparison.v', 'head_cmp_canonical_conv')]),
  ('Lemma 3.7 (basic properties of whne and head comparison)', [('HeadComparison.v', 'whne_cmp_whne'), ('HeadComparison.v', 'whne_cmp_per'), ('HeadComparison.v', 'whne_cmp_sound'), ('HeadComparison.v', 'whne_cmp_typing'), ('HeadComparison.v', 'head_cmp_whne'), ('HeadComparison.v', 'head_cmp_whne_cmp'), ('HeadComparison.v', 'head_cmp_whnf'), ('HeadComparison.v', 'canonical_conv_sym'), ('HeadComparison.v', 'canonical_conv_trans'), ('HeadComparison.v', 'head_cmp_per'), ('HeadComparison.v', 'whne_cmp_refl'), ('HeadComparison.v', 'head_cmp_refl')]),
  ('Section 4: rewriting', None),
  ('Definition 4.1 (η-expansion of a term along a negative canonical type)', [('NegativeTypes.v', 'eta_exp')]),
  ('Lemma 4.2 (typing of η-expansions)', [('NegativeTypes.v', 'eta_typing')]),
  ('Stability under substitution (Section 4.1)', [('NegativeTypes.v', 'eta_exp_subst'), ('NegativeTypes.v', 'neg_subst')]),
  ('Definition 4.3 (iterated expansions)', [('NegativeTypes.v', 'etas'), ('NegativeTypes.v', 'neg_forms')]),
  ('Definition 4.4 (parallel η-expansion)', [('Reduction.v', 'peta')]),
  ('Lemma 4.5 (basic properties of ⇛η)', [('Reduction.v', 'peta_refl'), ('Reduction.v', 'peta_conv_sound'), ('Reduction.v', 'peta_ren'), ('ParallelEta.v', 'peta_subst')]),
  ('Lemma 4.6 (stacking expansions)', [('ParallelEta.v', 'peta_stack_r')]),
  ('Inner steps ⇛η° (Section 4.2)', [('ParallelEta.v', 'pcong')]),
  ('Lemma 4.7 (inversion for ⇛η)', [ ('ParallelEta.v', 'peta_inv')]),
  ('Lemma 4.8 (no expansions at ℕ)', [('ParallelEta.v', 'peta_nat_cong'), ('ParallelEta.v', 'peta_zero_inv'), ('ParallelEta.v', 'peta_succ_inv')]),
  ('Definition 4.9 (parallel β-reduction)', [('Reduction.v', 'pred_beta'), ('Reduction.v', 'pred_beta_refl')]),
  ('Lemma 4.10 (basic properties of ⇛β)', [('ParallelBeta.v', 'pred_beta_lam_inv'), ('ParallelBeta.v', 'pred_beta_subst')]),
  ('Lemma 4.11 (subject reduction)', [('ParallelBeta.v', 'pred_beta_conv')]),
  ('Definition 4.12 (βη-reduction)', [('BetaEta.v', 'tpbeta'), ('BetaEta.v', 'pred_be'), ('BetaEta.v', 'stc')]),
  ('Lemma 4.13 (conversion equals βη-equality)', [('BetaEta.v', 'conv_convr_gen'), ('BetaEta.v', 'conv_convr')]),
  ('Section 5: weak-head factorisation', None),
  ('Definition 5.1 (size of derivations of parallel β-reduction)', [('WeakHeadFactorisation.v', 'pbs')]),
  ('Lemma 5.2 (substitution with size)', [('WeakHeadFactorisation.v', 'pbs_subst'), ('WeakHeadFactorisation.v', 'pbs_subst_one')]),
  ('Definition 5.3 (internal parallel reduction)', [('WeakHeadFactorisation.v', 'pred_iota')]),
  ('Lemma 5.4 (basic properties of ⇛ι)', [('WeakHeadFactorisation.v', 'pred_iota_pred_beta'), ('WeakHeadFactorisation.v', 'pred_iota_whne'), ('WeakHeadFactorisation.v', 'pred_iota_whnf'), ('WeakHeadFactorisation.v', 'pred_iota_star_whnf')]),
  ('Lemma 5.5 (weak-head factorisation of ⇛β)', [('WeakHeadFactorisation.v', 'w_factorisation_pbs'), ('WeakHeadFactorisation.v', 'w_factorisation_pred_beta')]),
  ('Lemma 5.6 (merge)', [('WeakHeadFactorisation.v', 'pred_iota_red_w')]),
  ('Lemma 5.7 (factorisation along weak-head reductions)', [('WeakHeadFactorisation.v', 'pred_beta_red_w_star')]),
  ('Proposition 5.8 (weak-head factorisation)', [('WeakHeadFactorisation.v', 'w_fact')]),
  ('Section 6: the key lemma', None),
  ('Lemma 6.1 (key lemma: weak-head normalisation at non-negative types)', [('KeyLemma.v', 'known_head_whnf')]),
  ('Lemma 6.2 (head comparison of β-reducts)', [('KeyLemma.v', 'pbeta_whne_cmp'), ('KeyLemma.v', 'pbeta_head_cmp'), ('KeyLemma.v', 'pbeta_star_head_cmp')]),
  ('Lemma 6.3 (transport across backward β-steps)', [('KeyLemma.v', 'w_factorisation_whnf')]),
  ('Lemma 6.4 (commutation of →w and ⇛β)', [('KeyLemma.v', 'w_pbeta'), ('KeyLemma.v', 'w_pbeta_star')]),
  ('Lemma 6.5 (transport across forward β-steps)', [('KeyLemma.v', 'w_pbeta_whnf')]),
  ('Lemma 6.6 (eliminations of iterated expansions)', [('KeyLemma.v', 'app_etas_w'), ('KeyLemma.v', 'pi1_etas_w'), ('KeyLemma.v', 'pi2_etas_w')]),
  ('Lemma 6.7 (commutation of →w with inner steps of ⇛η)', [('KeyLemma.v', 'peta_w')]),
  ('Whnfs at non-negative types', [('KeyLemma.v', 'whnf_nonneg')]),
  ('Lemma 6.8 (expansions of whnfs)', [('KeyLemma.v', 'peta_whnf_expansions'), ('KeyLemma.v', 'peta_head_cmp_l'), ('KeyLemma.v', 'whne_expansions')]),
  ('Lemma 6.9 (transport across forward η-steps)', [('KeyLemma.v', 'peta_w_star'), ('KeyLemma.v', 'w_eta_comm')]),
  ('Lemma 6.10 (postponement of ⇛η after →w)', [('KeyLemma.v', 'pc_app_inv_r'), ('KeyLemma.v', 'w_peta_cong'), ('KeyLemma.v', 'w_peta')]),
  ('Lemma 6.11 (expansions to whnfs)', [('KeyLemma.v', 'peta_whnf_head_cmp'), ('KeyLemma.v', 'peta_head_cmp_r'), ('KeyLemma.v', 'peta_whne_cmp')]),
  ('Lemma 6.12 (transport across backward η-steps)', [('KeyLemma.v', 'w_peta_star'), ('KeyLemma.v', 'w_eta_post')]),
  ('Section 7: completeness of the algorithm', None),
  ('Lemma 6.1, as used in Section 7', [('Completeness.v', 'key_lemma')]),
  ('Instances of Lemma 6.1 used in Theorem 7.4', [('Completeness.v', 'canonical_whnf'), ('Completeness.v', 'zero_whnf'), ('Completeness.v', 'succ_whnf'), ('Completeness.v', 'whne_whnf')]),
  ('Corollary 7.1 (injectivity of whnfs)', [('Completeness.v', 'whnf_injectivity')]),
  ('Disjointness of whnes and canonical types, non-negative types (Section 7.1)', [('Completeness.v', 'whne_canonical_conv'), ('Completeness.v', 'pos_or_whne_nonneg')]),
  ('Lemma 7.2 (soundness of the algorithm)', [('Completeness.v', 'algo_sound_gen'), ('Completeness.v', 'algo_sound')]),
  ('Lemma 7.3 (determinism of the algorithm)', [('Completeness.v', 'algo_det')]),
  ('Theorem 7.4 (completeness of the algorithm)', [('Completeness.v', 'algo_complete_ne'), ('Completeness.v', 'algo_complete')]),
  ('Corollary 7.5 (uniqueness of η-long β-normal forms)', [('Completeness.v', 'long_unique'), ('Completeness.v', 'erasure_conv')]),
  ('Corollary 7.6 (deciding conversion)', [('Completeness.v', 'algo_total'), ('Completeness.v', 'decide_conversion')]),
  ('Section 8: conversion checkers', None),
  ('Section 8.1: type-first checker', None),
  ('Definition 8.1 and Figure 4 (type-first checker)', [('TypeFirst.v', 'ty')]),
  ('Lemma 8.2 (soundness of the type-first checker)', [('TypeFirst.v', 'ty_sound_gen'), ('TypeFirst.v', 'ty_sound'), ('TypeFirst.v', 'ty_ne_retype')]),
  ('Theorem 8.3 (completeness of the type-first checker)', [('TypeFirst.v', 'ty_complete_ne'), ('TypeFirst.v', 'ty_complete_gen'), ('TypeFirst.v', 'ty_complete')]),
  ('Section 8.2: term-first checker', None),
  ('Definition 8.4 (lazy types, forcing, contexts of lazy types)', [('TermFirst.v', 'ltype'), ('TermFirst.v', 'force'), ('TermFirst.v', 'lctx'), ('TermFirst.v', 'lrel')]),
  ('Definition 8.5 and Figures 5 and 6 (term-first checker)', [('TermFirst.v', 'tm')]),
  ('Lemma 8.6 (soundness of the term-first checker)', [('TermFirst.v', 'tm_sound_gen'), ('TermFirst.v', 'tm_sound'), ('TermFirst.v', 'tm_ne_retype')]),
  ('Definition 8.7 (weak-head normalisation)', [('TermFirst.v', 'whn')]),
  ('Theorem 8.8 (weak-head normalisation without unit types)', [('TermFirst.v', 'algo_whn'), ('TermFirst.v', 'whn_no_unit')]),
  ('Theorem 8.9 (completeness of the term-first checker)', [('TermFirst.v', 'tm_complete_ne'), ('TermFirst.v', 'tm_complete_gen'), ('TermFirst.v', 'tm_complete')]),
  ('Corollary 8.10 (completeness of the term-first checker without unit types)', [('TermFirst.v', 'tm_complete_no_unit')]),
  ('Section 8.3: untyped checker', None),
  ('Definition 8.11 and Figure 7 (untyped checker)', [('Untyped.v', 'ut')]),
  ('Lemma 8.12 (soundness of the untyped checker)', [('Untyped.v', 'ut_sound_gen'), ('Untyped.v', 'ut_sound')]),
  ('Lemma 8.13 (inversion)', [('Untyped.v', 'ut_whne_inv'), ('Untyped.v', 'ut_ren_inv')]),
  ('Theorem 8.14 (the untyped checker extends the term-first checker)', [('Untyped.v', 'ut_of_tm')]),
  ('Corollary 8.15 (completeness of the untyped checker without unit types)', [('Untyped.v', 'ut_complete')]),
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
