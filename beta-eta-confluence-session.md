# Session history: confluence of β + η-expansion (simply typed λ-calculus)

Exported from a Claude chat session on 2026-10-22, for continuation in Claude Code.

---

## User

I would like some help to verify a proof sketch I have.

The goal is to prove confluence of beta reduction + eta expansion in the typed lambda calculus. In our setting, all terms are typed, therefore I take the eta rule to be t -->eta \x. t x for fresh x whenever t : A -> B.

To prove confluence, the strategy is the following. Both beta and eta are confluent on their own, therefore it suffices to show that they commute. For this, it suffices to show that simultaneous reduction (eg developments) with each of them commute. Writing ==>beta and ==>eta for each of these, we thus have to show that:

0) t ==>beta t' and t ==>eta t'' implies t' ==>eta t''' and t'' ==>beta t''' for some t'''. The proof is by induction on ==>beta.

The main lemmas we need are the following ones. To state them, let us define -h->beta to be the reflexive-transitive closure of the rule (\x.t)y -h->beta t[y/x]. In other words, t -h->beta u if we can only contract redexes in the top of the term to reach u, and all these redexes have variables as arguments.

1) If \x.t ==>eta u then u = \x.t'' and t ==>eta t' beta<-h- t'' for some t',t''

2) If t -h->beta u ==>beta v then t ==>beta v

These two lemmas are needed when treating the rules for abstraction and for beta, when doing the induction on ==>beta to prove (0).

Is this proof sketch correct?

---

## Claude

**Short answer: yes, the sketch is correct.** It goes through with the definitions below. The two lemmas are the right ones, and they cover exactly the two hard cases. A few auxiliary facts are left implicit, and one definition needs to be pinned down, because a slightly more liberal reading makes Lemma 2 false.

### Definitions that make it work

**Parallel β.** ==>β should be Tait–Martin-Löf parallel reduction. That is, a development of an *arbitrary* set of redexes, including the empty set. It should not be complete development, which is not reflexive, and (0) would fail for it.

**Parallel η.** ==>η must be reflexive, closed under λ and application, and allow nested expansions at the same position:

    t ==>η t′  and  t : A→B  ⟹  t ==>η λz. t′ z

Lemma 1 relies on the nested expansions. Note that its "-h->β" is a *chain*, not a single step.

**Head reduction.** -h->β must mean contraction at the root only: the rule (λx.t)y → t[y/x] with no context closure. If you allow contraction in head position under applications, Lemma 2 fails. For example:

    ((λx.λw.s) y) v → (λw.s[y/x]) v → s[y/x][v/w]

The second redex is *created*, so no single parallel step reaches the end result. With root-only contraction and variable arguments, no redex is ever created, because substituting a variable never produces an abstraction. That is why Lemma 2 holds.

### Checking the cases of (0), by induction on t ==>β t′

Write E[·] for a stack of n nested root expansions λz.(·) z. By inversion, any η-step out of t has the form E[congruence step].

**Variable.** x ==>η E[x]. Take t‴ = E[x].

**Application, no contraction at the root.** t = s u ==>β s′ u′, and t″ = E[s₁ u₁]. Apply the IH to both components, and take t‴ = E[s₂ u₂]. On the β side you just don't contract the redexes that E introduced.

**Abstraction.** This is where Lemma 1 is used. λx.s ==>β λx.s′, and by Lemma 1, t″ = λx.s″ with s ==>η s₁ and s″ -h->β s₁.
- The IH gives s′ ==>η s₂ and s₁ ==>β s₂.
- Lemma 2 gives s″ ==>β s₂.
- So t‴ = λx.s₂ works. The root expansions are simply β-reduced away on the right.

**β-redex.** Both lemmas are used here. t = (λx.s)u ==>β s′[u′/x], and t″ = E[v u₁] with λx.s ==>η v.
- Lemma 1 gives v = λx.s″, with s ==>η s₁ and s″ -h->β s₁.
- The IH and Lemma 2 give s′ ==>η s₂ and s″ ==>β s₂. The IH also gives u′ ==>η u₂ and u₁ ==>β u₂.
- So t″ ==>β E[s₂[u₂/x]], by contracting the residual redex (λx.s″)u₁.
- And t′ = s′[u′/x] ==>η s₂[u₂/x] ==>η E[s₂[u₂/x]].

### Auxiliary facts to state and prove

1. **Substitution for ==>η:** if s ==>η s′ and u ==>η u′, then s[u/x] ==>η s′[u′/x]. The interesting case is s = x, where x ==>η E[x] needs u ==>η E[u′]. This holds because expansions may be stacked on top of u ==>η u′.
2. **Substitution for ==>β:** the standard Tait–Martin-Löf lemma, used in the β-redex case.
3. **Variable substitution reflects ==>β:** if s[y/x] ==>β v, then v = s′[y/x] for some s ==>β s′. This is the heart of Lemma 2. Since y is a variable, the redexes of s[y/x] are exactly the images of those of s.
4. **Inversion for ==>η:** every η-step out of an application has the form E[s₁ u₁], and out of an abstraction it has the form E[λx.s₁]. Lemma 1 is the abstraction instance of this, after α-renaming the outer binder to x.
5. **The global argument:** ==>β* = →β* and ==>η* = →η*, so (0) tiles to commutation of →β* and →η*. Hindley–Rosen then gives confluence of the union. For confluence of η-expansion alone, ==>η has the diamond property: if the two sides add n and m root layers, join at n+m layers.

### Sanity check

In the simply typed setting, the result also follows non-syntactically. Every term reduces, by β-normalisation followed by η-expansion, to its η-long β-normal form, and this form is unique per βη-class. So any two reducts have a common reduct. The syntactic proof is more informative, though, because it doesn't use normalisation. It should therefore carry over to extensions where normalisation fails or is hard to prove, provided η is still type-directed.
