# Notes for Claude

This repository contains two parts, described in `README.md`:

- `STT/`: a technical report on simply typed theories (`STT/proof/doc.tex`) and its Rocq formalisation (`STT/rocq/`). See `STT/README.md` for the correspondence between the two.
- `DTT/`: a second technical report (`DTT/doc.tex`) extending the development to dependent type theory, not formalised. It is developed gradually, one part at a time, as directed by the user.

Paths below are relative to `STT/` unless stated otherwise.

- Formalise faithfully, following the paper. When a statement or proof in the paper is wrong or incomplete, report it rather than silently working around it.
- Keep the type in judgements (e.g. `Γ ⊢ t ↘ v : A`), and keep the paper and the formalisation aligned: when one changes, update the other, the Rocq comments citing paper numbers, and `STT/README.md`.
- Don't expand the scope: do what is asked, then propose next steps.
- The formalisation must stay free of axioms and admits (`Print Assumptions` at the end of `Algorithm.v`).
- The PDFs are not tracked; build them with `latexmk -pdf doc.tex` in `STT/proof/` and in `DTT/`.

## Developer notes

- **README.** `STT/README.md` is generated: edit `rocq/tools/README.template.md` (text) or `rocq/tools/gen_readme.py` (table linking paper items to Rocq declarations), then run `python3 rocq/tools/gen_readme.py > README.md` from `STT/`. The top-level `README.md` is written by hand. Rerun it after any change that shifts line numbers in the Rocq files, since the links point to lines.
- **Regenerating `Ast.v`.** Use the `rocq-9.0` branch of [autosubst-ocaml](https://github.com/uds-psl/autosubst-ocaml): build it with `dune build -p rocq-autosubst-ocaml` (dependencies: `angstrom`, `ocamlgraph`, `ppx_deriving`, from the default opam repository), then run `make autosubst AUTOSUBST=<path>/_build/default/bin/main.exe` in `rocq/`. When installing the dependencies, check that opam does not upgrade `rocq-core` past 9.0.
- **Substitution tactics.** `rasimpl` fails on goals involving the double binder of `rec`; use `asimpl` there.
- **Complete developments.** `Postponement.v` declares `Arguments cd t : simpl nomatch`, since `cbn` otherwise unfolds its nested matches into unreadable terms.
- **Rocq.** Rocq 9.0 is installed in the opam switch `rocq9` (`eval $(opam env --switch=rocq9)`).
- **Memory.** A looping `rewrite ?` or `erewrite` can exhaust memory; compiling under `ulimit -v 8000000` makes such loops fail quickly.
- **Debugging a proof.** Copy a prefix of the file, append `Show.`, and run `rocq repl -q -R theories EtaExp < file.v` from `rocq/`.
- **Conventions.** Proofs use `Set Default Goal Selector "!"` and bullets, and comments `(** ... *)` cite the paper's numbering; update them, and the README, when the paper is renumbered.
