# Notes for Claude

This repository contains a technical report (`proof/doc.tex`) and its Rocq formalisation (`rocq/`). See `README.md` for the correspondence between the two.

- Formalise faithfully, following the paper. When a statement or proof in the paper is wrong or incomplete, report it rather than silently working around it.
- Keep the type in judgements (e.g. `Γ ⊢ t ↘ v : A`), and keep the paper and the formalisation aligned: when one changes, update the other, the Rocq comments citing paper numbers, and the README (`python3 rocq/tools/gen_readme.py > README.md`).
- Don't expand the scope: do what is asked, then propose next steps.
- The formalisation must stay free of axioms and admits (`Print Assumptions` at the end of `Algorithm.v`).
- The paper PDF is not tracked; build it with `latexmk -pdf doc.tex` in `proof/`.

## Developer notes

- **`Ast.v` was extended by hand.** When the recursor's step case became a term with two bound variables, Autosubst was not available, so the double binder was added to `Ast.v` by hand, applying each `up` lemma twice. Regenerate the three files from `Ast.sig` (`make autosubst AUTOSUBST=<path to autosubst>`) and check that `make` still succeeds; if it does not, the likely culprits are the hand-written `up` lemmas for `rec`.
- **Substitution tactics.** `rasimpl` fails on goals involving the double binder of `rec`; use `asimpl` there.
- **Complete developments.** `Postponement.v` declares `Arguments cd t : simpl nomatch`, since `cbn` otherwise unfolds its nested matches into unreadable terms.
- **Memory.** A looping `rewrite ?` or `erewrite` can exhaust memory; compiling under `ulimit -v 8000000` makes such loops fail quickly.
- **Debugging a proof.** Copy a prefix of the file, append `Show.`, and run `rocq repl -q -R theories EtaExp < file.v` from `rocq/`.
- **Conventions.** Proofs use `Set Default Goal Selector "!"` and bullets, and comments `(** ... *)` cite the paper's numbering; update them, and the README, when the paper is renumbered.
