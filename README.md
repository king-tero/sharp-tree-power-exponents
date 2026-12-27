# Sharp extremal exponents for powers of balanced rooted trees

Bernardo Quintero

[Paper](sharp.pdf) · [LaTeX](sharp.tex) · [Formal proof](lean/SharpPowers.lean) · [Guide to the proof](PROOF.md) · [Verification](validation/README.md)

How large can the extremal exponent of a rooted tree power be at a given density? A power consists of copies with the corresponding roots identified and all interiors disjoint. We take the supremum of exponents of lower bounds over balanced trees and fixed positive powers, choosing both before the host order tends to infinity.

For every rational $\rho\ge 2$ this supremum equals

$$
 2-\frac{1}{\rho+(r+1-\rho)/r}, \qquad r=\lfloor\rho\rfloor.
$$

No fixed tree and power attain the value. At density two the supremum is $8/5$. Requiring each interior vertex to have a root neighbour reduces it to $3/2$. Allowing just one exception gives $11/7$. Theorem 2 treats any prescribed number of exceptions. The supremum is unchanged if this number is an upper bound or if the roots must be exactly the leaves. Theorem 3 compares strict and ordinary balance, including the distinct one-sided limits at integers.

The [earlier counterexample](https://doi.org/10.5281/zenodo.25672646) established failure of the conjectured bound at every rational density at least two. It gave the supremum at integer densities and in part of each intervening interval. The new construction imposes restrictions on adjacent vertices on opposite sides of a bipartite host. This gives the formula throughout the intervals and the finer bound with a fixed number of exceptions.

## Scope

The results concern suprema over trees. In particular $11/7$ need not be the exponent of any one example. The paper does not decide the conjectured bound at every density below two or determine the strict supremum at each nonintegral rational. The original [family theorem of Bukh and Conlon](https://doi.org/10.4171/JEMS/798) permits further identifications and remains valid.

The formal proofs verify the main conclusions. Some intermediate constructions differ from those in the text. The example showing sharpness after Lemma 9 is proved only in the paper.

## Reproduction

The [verification instructions](validation/README.md) cover the pinned Lean 4.34.1 project, the external checkers and their negative controls. The supplement includes proofs of the results it uses from the [one-neighbour theorem](https://doi.org/10.5281/zenodo.25664959) and the earlier counterexample. See the [printed statements](validation/report/statements.txt) for the precise hypotheses and the [claim map](validation/claims.json) for the main declarations.

From the project root, run `sha256sum --strict -c SHA256SUMS`. The [workflow](.github/workflows/verify.yml) checks the manifest, theorem inventory and coverage of the compressed proof export. A manual run can also rebuild the project and check it in a fresh Lean kernel. The three external checkers run separately as described in the verification instructions. To typeset the manuscript, run pdfLaTeX on `sharp.tex` three times with English Babel, Latin Modern, the AMS packages, booktabs, geometry, microtype and hyperref available.

[Citation metadata](CITATION.cff) · [Apache 2.0 licence](LICENSE)

AI assisted with research, literature searches, exposition and formal verification.
