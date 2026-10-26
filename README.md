# From Reduction-Free Normalisation to the Certification of Normalisation Algorithms

Proof assistants rely on type-directed normalisation algorithms, which compute weak head normal forms and η-expand at negative types. This project shows, by purely syntactic means and without assuming normalisation, that such an algorithm is correct as soon as the type theory enjoys *reduction-free* normalisation: if a term is convertible to an η-long β-normal form, then the algorithm terminates on it and returns this normal form. Reduction-free normalisation is the kind of property obtained by semantic methods, such as the algebraic approach to normalisation proofs, so the result connects these methods with the algorithms used in proof assistants.

The proofs rest on a rewriting theory of β-reduction together with unrestricted, type-directed η-expansion: confluence, η-postponement, the fact that the reducts of η-long β-normal forms β-reduce back to them, and a weak head factorisation of β-reduction.

The repository has two parts.

- [`STT/`](STT/): the development for simply typed theories (System T with products and unit). It consists of a technical report ([`STT/proof/doc.tex`](STT/proof/doc.tex)) and its complete formalisation in the [Rocq prover](https://rocq-prover.org/) ([`STT/rocq/`](STT/rocq/)), which contains no axioms and no admitted lemmas. See [`STT/README.md`](STT/README.md) for building the formalisation and for the correspondence between the report and the formalisation.
- [`DTT/`](DTT/): the extension to dependent type theory with typed conversion, universes, dependent functions and pairs, unit and natural numbers, in the style of Felicissimo and Winterhalter. It consists of a technical report ([`DTT/doc.tex`](DTT/doc.tex)) and the beginning of its formalisation in Rocq ([`DTT/rocq/`](DTT/rocq/)), which so far covers the type system and its basic metatheory (Section 2 of the report) and follows the design of the [typed-confluence](https://github.com/thiagofelicissimo/typed-confluence) formalisation. The results assume injectivity and non-confusion of type formers, and hold up to the conversion of type annotations; in particular, conversion can be decided by normalising and comparing normal forms after erasing their annotations.

The reports are built with `latexmk -pdf doc.tex`, in [`STT/proof/`](STT/proof/) and in [`DTT/`](DTT/) respectively.
