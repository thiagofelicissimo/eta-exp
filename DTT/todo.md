- In Lemma 4.4(2), no need for Gamma |- t : T and Gamma |- t' : T in the conclusion, this is a trivial consequence of gamma |- t \equiv t' : T and validity for conversion

- Regarding the remark right before 5.3: Point to remark 8.6 which explains that this use of injectivity/no-confusion is non-essential (see my comment below)

- For the relation of Def 8.3, let's replace the notation by Gamma |- t =>beta\/eta u : T

- In proof of Thm 8.4: where are the refs for the tiling and strip lemmas? They should be in this doc. Moreover, this is the hindley-rosen theorem (or lemma? i forgot) so it should be cited as such

- In remark 8.6, say regarding subject reduction of =>beta: alternatively we could have a typed parallel reduction relation (like in Adams, Siles & Herbelin, and in Felicissimo & Winterhalter) and check conversion of annotations, to avoid reliance on Hyp 2.5. However, this hypothesis is anyway really needed for showing the commutation of beta eta later, so there is no reason to pay the price of  further complicating the proof here.

- lemma 9.1 could be stated form terms satisfying the nf judgement, so we avoid the introduction of this normal-outside-annotations def. to do this, let us move the notion of nf and ne to the end of sec 2