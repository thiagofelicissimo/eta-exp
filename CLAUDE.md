# Notes for Claude

This repository contains a technical report (`proof/doc.tex`) and its Rocq formalisation (`rocq/`). See `README.md` for the correspondence between the two and for developer notes.

- Formalise faithfully, following the paper. When a statement or proof in the paper is wrong or incomplete, report it rather than silently working around it.
- Keep the type in judgements (e.g. `Γ ⊢ t ↘ v : A`), and keep the paper and the formalisation aligned: when one changes, update the other, the Rocq comments citing paper numbers, and the README (`python3 rocq/tools/gen_readme.py > README.md`).
- Don't expand the scope: do what is asked, then propose next steps.
- The formalisation must stay free of axioms and admits (`Print Assumptions` at the end of `Algorithm.v`).
- The paper PDF is not tracked; build it with `latexmk -pdf doc.tex` in `proof/`.
