# Session history: β + η-expansion in System T: paper and Rocq formalization

Exported on 2026-10-23 from a Claude Code session, so that another session can continue the work.
Repository: `/Users/thiagofelicissimo/git/eta-exp` (author: Thiago Felicissimo).
The full raw transcript is at
`~/.claude/projects/-Users-thiagofelicissimo-git-eta-exp/308f4116-9e1c-4cf3-99f7-8e8c3213c75e.jsonl`.

---

## 1. Project goal

The project connects the *algebraic* notion of normalisation with the *algorithmic* one.
- Algebraic: every term is βη-convertible to an η-long β-normal form.
- Algorithmic: the type-directed normalisation algorithms used in proof assistants, which alternate η-expansion at negative types with weak-head reduction and decomposition.

The setting is the simply typed λ-calculus with base types, products, unit and natural numbers with a recursor (System T).
η is oriented as **unrestricted η-expansion**.
The paper conjectures that the argument scales to dependent type theories, assuming injectivity and non-confusion of type formers.

`beta-eta-confluence-session.md` is the very first chat, where the confluence proof sketch was checked.

## 2. The paper: `proof/doc.tex` (about 30 pages, compiles cleanly)

Title: *From Normal Forms to Normalisation Algorithms: β-Reduction and η-Expansion in System T*.
Build with `latexmk`. To check the log, use `/usr/bin/grep -c`: plain `grep` in this shell is a function that prints nothing.

Section structure, with the theorem numbers as they currently appear in `doc.aux`:

| § | Content |
|---|---------|
| 1 | Introduction: the two notions of normalisation, contributions, the dependent-types conjecture, sources and related work |
| 2 | Syntax. Church-style typed variables. Types `ι \| N \| A→B \| A×B \| 1`. Terms `x, λx.t, t u, ⟨t,u⟩, π_i t, ⋆, 0, S t, rec(n,a,b)` with `b : N→A→A`. Substitution is Lemma 2.2, confluence is Thm 2.5. β rules: `(λx.t)u → t[u/x]`, `π_i⟨t1,t2⟩ → t_i`, `rec(0,a,b) → a`, `rec(S n,a,b) → b n rec(n,a,b)`. η-expansion `t → η(t)` at negative types (arrow, product, unit) is unrestricted, and includes the trivial step `⋆ → ⋆` |
| 3 | Abstract rewriting: diamond, confluent, commute. Strip (3.2), Tiling (3.3), Cor 3.4 (`→ ⊆ R ⊆ →*` and R diamond imply → confluent) |
| 4 | Parallel β `⇛β` (Tait–Martin-Löf). Def 4.1; Lemma 4.2 (refl, typing, `→β ⊆ ⇛β ⊆ →β*`, inversion on introductions); Lemma 4.3 (substitution); Def 4.4 complete development `t•`; Lemma 4.5 triangle; Prop 4.6 diamond; Lemma 4.7 (variable substitution reflects `⇛β`) |
| 5 | Parallel η `⇛η`: nested expansions allowed via the rule `t ⇛η t' ⟹ t ⇛η η(t')`. Lemma 5.2 (basic), 5.3 (stacking), 5.4 (inversion), 5.5 (substitution), Prop 5.6 (diamond) |
| 6 | Root head reduction `→h` with variable arguments. Lemma 6.2 (inversion on introductions), 6.3 (absorption) |
| 7 | Thm 7.1: `⇛β` and `⇛η` commute (includes the rec cases) |
| 8 | Confluence of `→βη` (via Cor 3.4 with `R = ⇛β ∪ ⇛η`) |
| 9 | η-postponement: without products (9.1, 9.2; it fails with products, counterexample `⟨y1,y2⟩`), for parallel reductions, and for reductions to β-normal forms |
| 10 | Reducts of η-long β-normal forms; Church–Rosser lemma; uniqueness of long normal forms; long factorisation (t =βη u with u long-normal implies t →β* v →η* u) |
| 11 | Normalisation of leftmost-outermost reduction. Follows Takahashi's standardisation: weak head `→w`, internal parallel reduction `⇛ι`, and a size measure on derivations |
| 12 | Completeness of type-directed normalisation. Judgements `t ↘ v : A` and `m ↘ne n : A` (the user wants the type always present). Thm: if t =βη u with u : A long normal, then t ↘ u : A. Soundness lemma. Cor: algebraic normalisation implies algorithmic normalisation |
| (13) | Conversion-checking algorithm: commented out with `\iffalse … \fi` at the user's request |

Bibliography entries added from memory, which **the user should check**: `takahashi1995parallel`, `jay1995virtues`, `dicosmo1994simulating`, `accattoli2019factorization`.

## 3. Rocq formalization: `rocq/` (the current task)

The user asked to "autoformalize" the paper using **autosubst** (de Bruijn, unscoped) and **extrinsic typing**, starting from an old formalization.
The old formalization (a typed-confluence paper on dependent type theory) was moved to `rocq/old/`. It is gitignored and kept for reference only.

### Toolchain
- Rocq 9.0.1 in the active opam switch `rocq9`, with rocq-equations and stdlib available.
- `autosubst` (OCaml version) is **only** in the `autosubst-master` switch. To regenerate:
  `make autosubst AUTOSUBST=~/.opam/autosubst-master/bin/autosubst`.
  The generated `Ast.v`, `core.v` and `unscoped.v` are committed, so plain `make` works without it.
- Build: `cd rocq && make`. There are currently **no admits and no warnings**.
- Debugging a proof: dump a prefix of the file to the scratchpad, append `Show.`, and run
  `coqtop -q -R theories EtaExp < file.v`.

### Files (logical root `EtaExp`, `-R theories EtaExp`)
- `theories/Types.v`: `ty := tBase n | tNat | tArr A B | tProd A B | tUnit`, with notations `A ⇒ B` (level 55, right assoc) and `A ⊗ B` (level 50), in `ty_scope`.
- `theories/autosubst/Ast.sig`: `ty : Type` is external. Terms: `var`, `lam : ty -> (bind term in term) -> term`, `app`, `pair`, `pi1`, `pi2`, `star`, `zero`, `succ`, `rec : term -> term -> term -> term`. `Ast_preamble.v` imports `Types`.
- `theories/autosubst/{RAsimpl,SubstNotations,Ast_rasimpl}.v`: copied from the old development, with the library renamed to `EtaExp`. They provide notations `ρ ⋅ t` (rename), `t <[ σ ]` (substitute), `u ..` (single substitution `scons u ids`), `↑`, and the tactics `rasimpl` (preferred) and `asimpl`/`ssimpl`.
- `theories/Typing.v`:
  - `ctx := list ty`; `Γ ,, A` is `A :: Γ`; `Γ ∋ x : A` is `nth_error Γ x = Some A`.
  - `typing : ctx → term → ty → Prop`, written `Γ ⊢ t : A`. Γ is an index, not a parameter.
  - `typing_unique`; `ren_typing` and `subst_typing` (well-typed renamings and substitutions); `typing_ren`, `typing_shift`, `typing_subst`, `typing_subst_one`.
- `theories/Reduction.v`:
  - `red_beta` (`t →β u`), **untyped**, on raw terms. Root rules are `beta_app_lam`, `beta_pi1_pair`, `beta_pi2_pair`, `beta_rec_zero` and `beta_rec_succ`; congruence rules are `beta_lam`, `beta_app_l/r`, `beta_pair_l/r`, `beta_pi1/2`, `beta_succ` and `beta_rec_n/a/b`. `t →β* u` is `clos_refl_trans`.
  - `negative A`, and `eta_exp A t`, which is η(t): `lam A (app (S ⋅ t) (var 0))`, `pair (pi1 t) (pi2 t)` or `star`.
  - `red_eta` (`Γ ⊢ t →η u : A`), **typed**. The root rule is `eta_root : negative A → Γ ⊢ t : A → Γ ⊢ t →η eta_exp A t : A`. The congruence rules carry typing premises for the subterms that are not reduced.
  - `red_beta_eta Γ A` (`Γ ⊢ t →βη u : A`), together with `→βη*` and `=βη` (`clos_refl_sym_trans`).
  - Lemmas: `typing_eta_exp`, `typing_red_beta` (subject reduction), `typing_red_beta_star`, `red_eta_typing`, `red_beta_eta_typing`, `red_beta_eta_star_typing`.
- `theories/AbstractRewriting.v` (generic over `X`): `diamond`, `confluent`, `commute`, `union`; `commute_sym`, `diamond_commute`, `strip` (3.2), `commute_star_l`, `commute_star`, `tiling` (3.3), `star_incl`, `star_idem`, `diamond_ext`, `diamond_confluent` (3.4), and `diamond_union` (diamond of both relations plus commutation gives diamond of the union; needed in §8).
- `theories/ParallelBeta.v`:
  - Congruence lemmas `red_beta_star_{lam,app,pair,pi1,pi2,succ,rec}`.
  - `pred_beta` (`t ⇛β u`, untyped). Constructors: `pbeta_var/lam/app/pair/pi1/pi2/star/zero/succ/rec` and the β rules `pbeta_app_lam`, `pbeta_pi1_pair`, `pbeta_pi2_pair`, `pbeta_rec_zero`, `pbeta_rec_succ`. Also `pbeta_app_lam'`, which takes an equation on the target.
  - Lemma 4.2: `pred_beta_refl`, `typing_pred_beta`, `red_beta_pred_beta`, `pred_beta_red_beta_star`, and inversions `pred_beta_{lam,pair,star,zero,succ}_inv`. The free-variable part of 4.2 is **not** formalized; it hasn't been needed yet.
  - Lemma 4.3: `pred_beta_ren`, `pred_beta_subst_rel`, `pred_beta_subst_up`, `pred_beta_subst` (for related substitutions), `pred_beta_subst_one`.
  - `cd`: the complete development, a single `Fixpoint` with nested patterns. Then `triangle` (4.5), `pred_beta_cd`, `pred_beta_diamond` (4.6) and `red_beta_confluent`.
  - Lemma 4.7: `pred_beta_ren_reflect`, which holds for an **arbitrary renaming ρ**: if `ρ ⋅ s ⇛β p` then `p = ρ ⋅ s'` with `s ⇛β s'`. The paper's variable-for-variable substitution is the renaming `(y .: id)`. Helper tactic: `ren_inv`.

### Design decisions, with reasons
1. **λ is annotated with its domain type** (`lam A t`, Church style). This is needed for uniqueness of types. In Curry style, confluence of η-expansion actually **fails**. Example: in `rec(x, λy.c, λn r.r) (λw.w) : ι`, the type of `λw.w` is ambiguous, so it can be η-expanded at `ι→ι` in one reduction and at `1→1` in another, and the two results cannot be joined.
2. **β is untyped and η is typed.** η needs the type to choose the expansion; β does not. Subject reduction recovers typing for β. Typed statements take `Γ ⊢ t : A` as a hypothesis where needed.
3. **Judgement notations sit at level 70, with arguments at level 60**, so `A ⇒ B` parses without parentheses and judgements can appear under `∧` (level 80).
4. Proof style follows the old development: `Set Default Goal Selector "!"`, bullets, `Open Scope subst_scope`, comments `(** ... *)` that cite paper numbers (e.g. "Lemma 4.5").

### Proof-engineering gotchas met so far
- `eauto` never fails, so a branch it leaves unsolved only shows up as open goals at `Qed`. Some `typing` goals with evar types (rec-succ) needed explicit `econstructor` steps.
- `constructor` cannot instantiate a shelved evar target after `eexists`; use `eapply <constructor>` instead.
- In `ren_inv`, `injection` fails on nullary constructors, so use `inversion e; subst`. Also guard with `is_var` so the tactic does not loop.
- Automatically chosen names can clash after `ren_inv` destructs; use `?` patterns together with `eexists`.

## 3b. Progress in the cloud session of 2026-10-23 (§5–12 formalized)

All of §5–12 is now formalized, with no admits, no axioms and no warnings.
Toolchain in the cloud container: `apt-get install opam`, then `opam init --bare --disable-sandboxing`,
`opam switch create rocq9 ocaml-system`, and `opam install rocq-core.9.0.1 rocq-stdlib.9.0.0` from the default repository.
The rocq-prover.org repository and github.com are blocked by the network policy.
Compile with `ulimit -v` set: a looping tactic once caused an out-of-memory kill.

New files, in build order:
- `ParallelEta.v` (§5): `eta_n` (ηⁿ; `eta_exp` is the identity at non-negative types, so ηⁿ is always defined); typed `pred_eta` (`Γ ⊢ t ⇛η u : A`); 5.2 (`pred_eta_refl`, `pred_eta_typing`, `red_eta_pred_eta`, `pred_eta_red_eta_star`); 5.5 (`pred_eta_ren`, `pred_eta_subst`, `pred_eta_subst_one`); 5.3 (`pred_eta_eta_n`, `pred_eta_eta_n_cong`, `pred_beta_eta_n_cong`); 5.4 (`pred_eta_cong` = the congruence rules only, `pred_eta_inv`, `pred_eta_inv_not_negative`); 5.6 (`pred_eta_diamond`).
- `HeadReduction.v` (§6): `red_head` (`→h`); 6.2 (`pred_eta_lam_inv`, `pred_eta_pair_inv`; de Bruijn makes the α-renaming automatic); 6.3 (`pred_beta_absorb`).
- `Commutation.v` (§7): `commutation`.
- `Confluence.v` (§8): `pred_beta_ty`/`pred_eta_ty` (restricted to Γ, A), `red_beta_eta_confluent`, `confluence`.
- `Postponement.v` (§9): `red_beta_ren_reflect`, `red_eta_subst`; 9.2 `eta_postponement` for the fragment `prodfree_ctx Γ`/`prodfree t`; the counterexample of Remark 9.3 (`eta_postponement_products`); `cd_ren`; 9.4 (`cd_eta_exp_intro`, `cd_eta_exp_nonintro`, `cd_eta_n`, `cd_app_eta_n`, `cd_pi1/2_eta_n`); 9.5 `pred_eta_cd` (**by induction on `size t`**: the paper's "induction on t" applies the IH to sub-subterms); 9.6 `parallel_postponement`; `beta_normal t := ∀ u, ¬ t →β u`; 9.7–9.9 (`beta_normal_pred_beta`, `postpone_normal`, `normal_postponement`).
- `LongNormalForms.v` (§10): mutual typed `long_nf`/`neutral` (`Γ ⊢nf v : A`, `Γ ⊢ne n : A`; neutral at a non-negative type); 10.2 `long_cd`; 10.3 `long_back`; 10.4 `long_nf_back`; `church_rosser`; `long_nf_unique`; `long_factorisation`.
- `LeftmostOutermost.v` (§11): weighted occurrence counts `occ e t` (generalizing #ₓ so that counts go under binders), size-indexed parallel β `t ⇛β u # k`, 11.5 `pbs_subst`; `red_lo`, `red_w`, `pred_iota`; `w_factorisation_pbs` (strong induction on size, then on the derivation), `pred_iota_red_w`, `pred_iota_red_w_star`, `w_factorisation`, `lo_normalisation`.
- `Algorithm.v` (§12): `algo`/`algo_ne` (`Γ ⊢ t ↘ v : A`, `Γ ⊢ m ↘ne n : A`). **Each rule of `↘` has a premise `Γ ⊢ t : A`**, which makes the paper's "presuppose" explicit: without it the unit rule accepts any term, and soundness fails on degenerate derivations at mismatched types. Statement (Q) of 12.2 has the hypothesis `Γ ⊢ m : A`. 12.1 is typed (`red_eta_star_inv_*`); 12.2 `algo_complete` is by mutual induction on the long-normal-form derivation (no size measure is needed); 12.3 `algo_sound`; 12.4 `algo_total` (it takes algebraic normalisation as a hypothesis).
- `AbstractRewriting.v` gained `nsteps` (Rⁿ), `nsteps_star`, `star_nsteps` and `strip_nsteps`.
- In `Reduction.v`, the `→η*` notation now uses binders `x y`: the old binders `t u` clashed with the notation variables.

Not formalized: the free-variable parts of Lemmas 4.2 and 5.2 (not needed with de Bruijn indices); the remarks of §10 and §9.3; and the hypothesis of Corollary 12.4 (strong normalisation of System T).

## 3c. Revision requested by the user (done in the formalization, not yet in the paper)

- The recursor is `rec A n a b`, annotated with its result type (Church style, like λ), and its step case `b` is a term in `Γ, ℕ, A` (`Ast.sig`: `rec : ty -> term -> term -> (bind term, term in term) -> term`). β: `rec A (succ n) a b →β b <[ scons (rec A n a b) (n ..) ]`.
  The autosubst tool is not available in the cloud container, so `Ast.v` was extended by hand (each `up` lemma is applied twice for the double binder). `asimpl` handles these goals where `rasimpl` does not.
  In the size measure of §11, the second recursor rule now has size `|D_b| + occ2 (|D_n|+|D_a|+|D_b|) |D_n| b' + 1` (occurrences weighted, like the functional β rule).
- The algorithm `↘` has no typing premises. Soundness assumes `Γ ⊢ t : A`, and uses `algo_ne_unique_ty` (a spine derivation determines the type of the spine, thanks to the annotation).
  Without the annotation, soundness is false: with `Γ = x:ℕ, y:ι`, the term `rec(x, λz:1.y, b) ⋆ : ι` normalises to a long normal form whose spine is typed at `(ℕ→1)→ι` and which is not convertible to it.
- §9.1 (postponement without products, its lemma, Theorem 9.2 and Remark 9.3) was removed from the formalization.

## 3d. Restructuring requested in todo.md (done)

- Conversion is a typed equational theory `Γ ⊢ t ≡ u : A` (`conv`, in `Typing.v`, with the long normal forms). `Conversion.v` proves `conv_iff_eqbe` (Lemma 3.3), relating it to the closure `=βη` of reduction used in the proofs. The public theorems (Church–Rosser, uniqueness, long factorisation, algorithm completeness/soundness/totality) are stated with `≡`.
- The paper was rewritten: the title is now "From Reduction-Free Normalisation to the Certification of Normalisation Algorithms, in Simply Typed Theories" (technical report, with a footnote on authorship). §2 is the specification (typing, conversion, long normal forms, informal main result and proof outline), §3 is reduction, and the old §§3–12 are now §§4–13. The paper uses contexts and typed judgements, the annotated recursor `rec^A(n, a, x.y.b)`, and typed η-expansion `Γ ⊢ t →η u : A`.
- The README is generated by `python3 rocq/tools/gen_readme.py > README.md`, from the table in that script and `rocq/tools/README.template.md`. Rerun it after changing the numbering of the paper or the Rocq files.
- Literature check: Jay (LFCS 1991), Jay–Ghani (JFP 1995), Akama (TLCA 1993) and Di Cosmo–Kesner study β with η-expansion, mostly restricted and using normalisation. The originality claims of the introduction are hedged ("to the best of our knowledge"). The bibliography entries `jay1991long` and `akama1993mints` were added from memory and should be checked.

## 4. Next steps (original plan, now done up to §12)
- **§5 Parallel η** (`ParallelEta.v`), typed `Γ ⊢ t ⇛η u : A`:
  - rules: congruences, plus `Γ ⊢ t ⇛η t' : A → negative A → Γ ⊢ t ⇛η eta_exp A t' : A`;
  - η^n (`eta_exp` iterated);
  - Lemma 5.2: refl, typing, and `→η ⊆ ⇛η ⊆ →η*`;
  - 5.3 stacking, 5.4 inversion, 5.5 substitution (for typed substitutions; the variable case needs stacking), 5.6 diamond (join n and m root layers at n+m).
- §6 head reduction and absorption, which uses `pred_beta_ren_reflect`.
- §7 commutation, §8 confluence (`diamond_union` + `diamond_confluent`, at fixed Γ and A on well-typed terms), then §9–12.
- With typed relations, the abstract-rewriting lemmas are applied to relations restricted to well-typed terms of type A in Γ.

## 5. User preferences observed
- They want faithful step-by-step formalization following the paper, and to report mathematical problems in their statements (which happened several times in the paper).
- The type should always be present in judgements (e.g. `t ↘ v : A`).
- Don't over-expand scope: do what each step asks, then propose the next step.
- The git commits in the parent repo (`eta-exp`, messages ".") are made by the user. Don't commit unless asked.
