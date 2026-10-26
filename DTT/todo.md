- In Lemma 11.3, in each case (beta or eta), let us add a diagram illustrating the proof. Let also add a diagram in the statement of the lemma

- In Lemma 11.2, I think on the rest of the paper we only need the statement (1). So let's only have this one in the statement, and a diagram to illustrate it. The second statement only needs to be introduced in the proof

- We can unify Thm 10.4 with Prop 10.3. It suffices to start the proof by repeating the diagram with a dotted double arrow from t1 to cd(t1) and say that it suffices to prove the left part of the diagram, given that the right one follows by the triangle property. Therefore we can now move to the proof of prop 10.3

- I have the impression that Lemma 13.3 can be shown much easier. For this, we generalize a bit Lemma 10.6 so that we do not ask s to be nf. So at the end of the diagram we have a sequence of ==>*beta. Now this result can be used to treat the eta case of lemma 13.3. We will somewhere use the fact that eta expansions and beta reductions of canonical type formers lead to other canonical type formers with convertible arguments. Some previous auxiliary lemmas now can then be probably removed.

- (Idea, for later) Remove Lemma 2.6 (convertible premises). Its content follows from Proposition 2.4: if the subterms of c' are convertible to the ones of c at the premises of c, then c ≡ c' : T_c by the congruence rules of conversion, so c' is well typed by validity, its premises hold and T_c' ≡ T_c by inversion; the contexts of its premises are convertible since its annotations are, and the types of its premises are convertible to the ones of c by context conversion and uniqueness of types. Keep Definition 2.5, state this in one sentence after it, and replace the citations of lem:conv-premises.
