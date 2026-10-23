
# after you finish what you're doing, do the following things. then, delete this todo file

- change the definition of beta+eta convertibility. I don't want it to be defined in terms of reduction. I want it as a typed equational theory, defined in the typing file, like we would do for a dependent type theory. Then update the paper to reflect this change: this def should be in the same sec as the def of the type system, because it is part of the specification. similarly, move the def of beta-short eta-long forms there. at the end of the sec, informally state the main result we want to show: assuming reduction free normalization, we show that the usual normalization algs that can be found in implementations indeed computes beta-short eta-long forms.

- change the title of the paper to "From Reduction-Free Normalisation to the Certification of Normalisation Algorithms, in Simply Typed Theories". remove the subtitle. add as a small subtitle that this is a technical report. add a star or another symbol linked to a footnote stating that this document has been written by claude opus 5.5 following my guidance and a proof strategy devised by me (Thiago Felicissimo, University of Gothenburg, thiagof@chalmers.se)

- replace "algebraic normalization" by "reduction-free normalization"

- in the contributions part, better higlight which parts are original. the proof of confluence for beta-eta uses a proof of commutation for their parallel reduction relations, which is original. the secs 9 and 10 are also original. note that an important part of the literature shows similar results by resting on strong normalization, a property that we never assume in this note. on the other hand, normalization of the left-outermost strategy extends a well known technique from takahasi/accatoli et al, so this is a ingredient from the literature rather then an original contribution. (PS: I'll let you look a bit into the literature to check that what I'm not overclaiming anything here. Everything that I say is original above seems original to me, but maybe I'm wrong?)

- remove the paragraph "towards dependent types" from intro. Instead, add a small phrase that we conjecture the argument extends to dependent type theories when assuming injectivity/non-confusion of type formers. This property can usually be shown with the algebraic approach to normalization proofs, together with reduction-free normalization. Therefore, this would bridge the gap between the properties that can be shown in an algebraic setting and the properties one wants to show of type theory implementations

- 