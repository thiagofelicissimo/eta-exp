# TODO

- **Simplify the neutral case of Lemma 11.2** (complete developments undo expansions of long normal forms).
  In its proof, statement (2) about neutral forms currently says that if `Γ ⊢ne_l n : T` and `Γ ⊢_l n ⇛η u : T`, then `u = η_H(c)` with `neg(Γ, T, H)`, `c` not an introduction, `n ⇛η c` by a congruence rule followed by conversions, and `cd(c) ≈ n`.
  The first half is Lemma 5.4 (inversion for `⇛η`) restated, and "`c` is not an introduction" is automatic, since `c` has the same constructor as the spine `n`.
  Restate (2) as: if `Γ ⊢ne_l n : T` and `Γ ⊢_l n ⇛η c : T` by a congruence rule followed by conversions, then `Γ ⊢_l cd(c) ≈ n : T`.
  Apply Lemma 5.4 where the expansions occur:
  - in the application and projection cases, to the reduct `m₁ = η_K(d)` of the principal argument, using (2) for `d` and Lemma 10.2(4) to remove `K`;
  - in the recursor case, Lemma 5.7 gives `m₁ = d` directly;
  - in the case `v = n` of (1), Lemma 5.4 gives `u = η_H(c)`, Lemma 10.9 gives `H = ε`, and (2) concludes.

  In Rocq, the second conjunct of `long_cd_gen` (`LongForms.v`) becomes `∀ c, pcong Γ l n c T → Γ ⊢< l > cd c ≈ n : T`.
  Lemma 10.9 remains needed: if `T` had a negative head `h`, then `n ⇛η η_h(n)`, whose complete development is not related to `n`.
