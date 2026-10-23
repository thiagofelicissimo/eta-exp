"""Generates the table of the README linking the paper and the formalisation.

Run from the repository root: python3 rocq/tools/gen_readme.py > README.md
"""
import re, sys

T = 'rocq/theories/'

# (paper item, file, [declarations])
TABLE = [
  ('Section 2: the type system', None, None),
  ('Definition 2.1 (types, terms, typing)', None, [('Types.v', 'ty'), ('autosubst/Ast.sig', None), ('Typing.v', 'typing')]),
  ('Uniqueness of types', None, [('Typing.v', 'typing_unique')]),
  ('Lemma 2.2 (weakening and substitution)', None, [('Typing.v', 'typing_ren'), ('Typing.v', 'typing_subst'), ('Typing.v', 'typing_subst_one'), ('Typing.v', 'typing_subst_two')]),
  ('Definition 2.3 (conversion)', None, [('Typing.v', 'conv'), ('Typing.v', 'conv_typing')]),
  ('Definition 2.4 (long normal forms)', None, [('Typing.v', 'long_nf'), ('LongNormalForms.v', 'long_nf_typing'), ('LongNormalForms.v', 'long_nf_beta_normal')]),
  ('Section 3: reduction', None, None),
  ('Definition 3.1 (η-expansion of a term)', None, [('Reduction.v', 'eta_exp'), ('ParallelEta.v', 'eta_n')]),
  ('Definition 3.2 (reduction)', None, [('Reduction.v', 'red_beta'), ('Reduction.v', 'red_eta'), ('Reduction.v', 'red_beta_eta'), ('Reduction.v', 'typing_red_beta'), ('Reduction.v', 'red_eta_typing')]),
  ('Lemma 3.3 (conversion and reduction)', None, [('Conversion.v', 'conv_iff_eqbe')]),
  ('Theorem 3.4 (confluence)', None, [('Confluence.v', 'confluence')]),
  ('Section 4: abstract rewriting', None, None),
  ('Lemma 4.2 (strip)', None, [('AbstractRewriting.v', 'strip'), ('AbstractRewriting.v', 'strip_nsteps')]),
  ('Lemma 4.3 (tiling)', None, [('AbstractRewriting.v', 'tiling')]),
  ('Corollary 4.4', None, [('AbstractRewriting.v', 'diamond_confluent')]),
  ('Section 5: parallel β-reduction', None, None),
  ('Definition 5.1 (parallel β-reduction)', None, [('ParallelBeta.v', 'pred_beta')]),
  ('Lemma 5.2', None, [('ParallelBeta.v', 'pred_beta_refl'), ('ParallelBeta.v', 'typing_pred_beta'), ('ParallelBeta.v', 'red_beta_pred_beta'), ('ParallelBeta.v', 'pred_beta_red_beta_star'), ('ParallelBeta.v', 'pred_beta_lam_inv')]),
  ('Lemma 5.3 (substitution)', None, [('ParallelBeta.v', 'pred_beta_subst'), ('ParallelBeta.v', 'pred_beta_subst_one'), ('ParallelBeta.v', 'pred_beta_subst_two')]),
  ('Definition 5.4 (complete development)', None, [('ParallelBeta.v', 'cd')]),
  ('Lemma 5.5 (triangle)', None, [('ParallelBeta.v', 'triangle')]),
  ('Proposition 5.6 (diamond)', None, [('ParallelBeta.v', 'pred_beta_diamond')]),
  ('Lemma 5.7 (variable substitution reflects ⇛β)', None, [('ParallelBeta.v', 'pred_beta_ren_reflect')]),
  ('Section 6: parallel η-expansion', None, None),
  ('Definition 6.1 (parallel η-expansion)', None, [('ParallelEta.v', 'pred_eta')]),
  ('Lemma 6.2', None, [('ParallelEta.v', 'pred_eta_refl'), ('ParallelEta.v', 'pred_eta_typing'), ('ParallelEta.v', 'red_eta_pred_eta'), ('ParallelEta.v', 'pred_eta_red_eta_star')]),
  ('Lemma 6.3 (stacking)', None, [('ParallelEta.v', 'pred_eta_eta_n'), ('ParallelEta.v', 'pred_eta_eta_n_cong'), ('ParallelEta.v', 'pred_beta_eta_n_cong')]),
  ('Lemma 6.4 (inversion)', None, [('ParallelEta.v', 'pred_eta_cong'), ('ParallelEta.v', 'pred_eta_inv')]),
  ('Lemma 6.5 (substitution)', None, [('ParallelEta.v', 'pred_eta_subst'), ('ParallelEta.v', 'pred_eta_subst_one'), ('ParallelEta.v', 'pred_eta_subst_two')]),
  ('Proposition 6.6 (diamond)', None, [('ParallelEta.v', 'pred_eta_diamond')]),
  ('Section 7: head reduction', None, None),
  ('Definition 7.1 (head reduction)', None, [('HeadReduction.v', 'red_head')]),
  ('Lemma 7.2 (inversion on introductions)', None, [('HeadReduction.v', 'pred_eta_lam_inv'), ('HeadReduction.v', 'pred_eta_pair_inv')]),
  ('Lemma 7.3 (absorption)', None, [('HeadReduction.v', 'pred_beta_absorb')]),
  ('Section 8: commutation', None, None),
  ('Theorem 8.1 (commutation)', None, [('Commutation.v', 'commutation')]),
  ('Section 9: confluence', None, None),
  ('Proof of Theorem 3.4', None, [('Confluence.v', 'pred_beta_eta_diamond'), ('Confluence.v', 'red_beta_eta_confluent')]),
  ('Section 10: η-postponement', None, None),
  ('Lemma 10.2 (complete developments absorb expansions)', None, [('Postponement.v', 'cd_eta_exp_intro'), ('Postponement.v', 'cd_eta_exp_nonintro'), ('Postponement.v', 'cd_eta_n'), ('Postponement.v', 'cd_app_eta_n'), ('Postponement.v', 'cd_pi1_eta_n'), ('Postponement.v', 'cd_pi2_eta_n')]),
  ('Proposition 10.3', None, [('Postponement.v', 'pred_eta_cd')]),
  ('Theorem 10.4 (parallel η-postponement)', None, [('Postponement.v', 'parallel_postponement')]),
  ('Lemma 10.5', None, [('Postponement.v', 'beta_normal_pred_beta')]),
  ('Lemma 10.6', None, [('Postponement.v', 'postpone_normal')]),
  ('Theorem 10.7', None, [('Postponement.v', 'normal_postponement')]),
  ('Section 11: reducts of η-long β-normal forms', None, None),
  ('Lemma 11.2', None, [('LongNormalForms.v', 'long_cd')]),
  ('Lemma 11.3', None, [('LongNormalForms.v', 'long_back')]),
  ('Theorem 11.4', None, [('LongNormalForms.v', 'long_nf_back')]),
  ('Lemma 11.5 (Church–Rosser)', None, [('LongNormalForms.v', 'church_rosser')]),
  ('Corollary 11.6 (uniqueness of long normal forms)', None, [('LongNormalForms.v', 'long_nf_unique')]),
  ('Theorem 11.7 (long factorisation)', None, [('LongNormalForms.v', 'long_factorisation')]),
  ('Section 12: leftmost-outermost reduction', None, None),
  ('Definition 12.1 (leftmost-outermost reduction)', None, [('LeftmostOutermost.v', 'red_lo')]),
  ('Definition 12.2 (weak head reduction)', None, [('LeftmostOutermost.v', 'red_w')]),
  ('Lemma 12.3', None, [('LeftmostOutermost.v', 'red_w_red_lo')]),
  ('Definition 12.4 (internal parallel reduction)', None, [('LeftmostOutermost.v', 'pred_iota')]),
  ('Lemma 12.5', None, [('LeftmostOutermost.v', 'pred_iota_pred_beta'), ('LeftmostOutermost.v', 'pred_iota_star_inv_app')]),
  ('Size of derivations', None, [('LeftmostOutermost.v', 'occ'), ('LeftmostOutermost.v', 'pbs')]),
  ('Lemma 12.6 (substitution with size)', None, [('LeftmostOutermost.v', 'pbs_subst')]),
  ('Lemma 12.7 (weak head factorisation of ⇛β)', None, [('LeftmostOutermost.v', 'w_factorisation_pbs')]),
  ('Lemma 12.8', None, [('LeftmostOutermost.v', 'pred_iota_red_w')]),
  ('Lemma 12.9', None, [('LeftmostOutermost.v', 'pred_iota_red_w_star')]),
  ('Theorem 12.10 (weak head factorisation)', None, [('LeftmostOutermost.v', 'w_factorisation')]),
  ('Theorem 12.11 (normalisation of leftmost-outermost reduction)', None, [('LeftmostOutermost.v', 'lo_normalisation')]),
  ('Section 13: completeness of type-directed normalisation', None, None),
  ('Definition 13.1 (normalisation algorithm)', None, [('Algorithm.v', 'algo')]),
  ('Lemma 13.2 (inversion of →η*)', None, [('Algorithm.v', 'red_eta_star_inv_var'), ('Algorithm.v', 'red_eta_star_inv_zero'), ('Algorithm.v', 'red_eta_star_inv_succ'), ('Algorithm.v', 'red_eta_star_inv_app'), ('Algorithm.v', 'red_eta_star_inv_pi1'), ('Algorithm.v', 'red_eta_star_inv_pi2'), ('Algorithm.v', 'red_eta_star_inv_rec')]),
  ('Theorem 13.3 (completeness)', None, [('Algorithm.v', 'algo_complete_mut'), ('Algorithm.v', 'algo_complete')]),
  ('Lemma 13.4 (soundness)', None, [('Algorithm.v', 'algo_ne_unique_ty'), ('Algorithm.v', 'algo_sound_mut'), ('Algorithm.v', 'algo_sound')]),
  ('Corollary 13.6 (reduction-free normalisation implies algorithmic normalisation)', None, [('Algorithm.v', 'algo_total')]),
]

DECL = r'^(Inductive|Lemma|Theorem|Corollary|Proposition|Definition|Fixpoint|Example)\s+%s\b'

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
for item, _, decls in TABLE:
    if decls is None:
        out.append('| **%s** | |' % item)
    else:
        out.append('| %s | %s |' % (item, ', '.join(link(f, n) for f, n in decls)))
tpl = open('rocq/tools/README.template.md').read()
print(tpl.replace('{{TABLE}}', '\n'.join(out)), end='')
