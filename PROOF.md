# A guide to the Lean proof

[Main import](lean/SharpPowers.lean) · [Printed statements](validation/report/statements.txt) · [Verification](validation/README.md)

## What the suprema mean

The [basic definitions](lean/BalancedTreePowers/Defs.lean) specify copies by injective adjacency-preserving maps. A power has one shared vertex for each root and one vertex for each pair of a copy index and an interior vertex. The roots are independent. A set of interior vertices meets an edge if it contains at least one endpoint. The denominator of the density is the size of the interior.

`Density.LowerAt H γ` asks for a positive constant and an order threshold such that every larger order admits at least that constant times the order to the power γ as an extremal lower bound. In each spectrum the graph H is fixed before those quantifiers. `IsLUB S a` says that a is the least upper bound of S. Membership of a itself is a separate question.

| Statement | Declarations and sources |
| --- | --- |
| Theorem 1 | [Envelope.full and Envelope.nonattainment](lean/Envelope/Spectrum.lean) |
| Theorem 2 and the rate in Section 2 | [Envelope.profile_window and Envelope.window_bounds](lean/Envelope/Main.lean) |
| A single bare vertex can cause failure at every rational density at least two | [Envelope.one_bare_failure](lean/Envelope/Main.lean) |
| Integer densities, including the values 11/7 and 8/5 | [Envelope.integer_profile, Envelope.one_exception_two and Envelope.two](lean/Envelope/Integer.lean) |
| Theorem 3 between integers | [Envelope.strict_uniform and Envelope.common_limit](lean/Envelope/Continuity.lean) |
| Theorem 3 at an integer | [FromLeft.left_limit](lean/FromLeft/Main.lean) and [Endpoint.right_limit](lean/Endpoint/Main.lean) |
| Strict value at an integer | [Endpoint.strict_integer_value](lean/Endpoint/Value.lean) |
| Corollary 4 | [Envelope.finite_defects](lean/Envelope/Defect.lean) |

The argument `leaves = true` requires the roots to be exactly the leaves. With `leaves = false` no extra condition is imposed on the root set. In [Envelope.spectrum](lean/Envelope/ProfileDefs.lean), `exact = true` prescribes exactly b bare positions. The other value allows at most b.

[Envelope.Window](lean/Envelope/WindowDefs.lean) takes a finite maximum of the individual candidate slopes from Theorem 2. The additional candidate at index (0,0) has value ρ. It handles b = 0 and is strictly smaller than the maximum for positive b. The formal proof first optimizes using a presentation of the mass r + 1 − ρ as a positive fraction A/B. [Envelope.C_eq_window](lean/Envelope/Window.lean) proves that the same value is obtained using only 0 ≤ L < r, with no dependence on the chosen representation.

## How the lower bound is proved

The [pattern](lean/Filters/Pattern.lean) records the vertices retained in each copy, the edges between them and a count of adjacent roots per position. At a bare position it requests c roots at distance two. All root slots are distinct and the base positions are distinct and interior. For distance two only existence of an intermediate interior vertex is required. The lower-bound proof discards all those intermediate images in its counting argument, so it also works under this weaker requirement.

[Filters.Pattern.fragment_lower](lean/Filters/Lower.lean) applies to any rooted tree containing such a pattern after c has been chosen. It obtains a strictly larger lower exponent than the specified target below the limiting slope. [Caterpillar](lean/Caterpillar/) constructs a balanced tree with that pattern, the required density and the prescribed number of bare positions. [Envelope.realize](lean/Envelope/Lower.lean) combines the two.

The formal proof uses pairs of blocks of alternating forms over finite fields of characteristic two. The [symmetrization](lean/Exteriors/Sym.lean) and [rank amplification](lean/Exteriors/Amplify.lean) replace the single complementary-degree pairing in the text. [Exteriors.firstKill_card_bound](lean/Exteriors/Minimal.lean) proves the exponent in Lemma 9 for alternating maps, also allowing a prescribed initial subspace. The [parameter selection](lean/Filters/Parameters.lean) uses its weaker consequence with exponent dj + j². The sharpness construction following Lemma 9 is handwritten.

The formal projection argument uses real sums over annihilators and [subspace averages](lean/Shadows/AverageMix.lean). [Shadows.large_certificates](lean/Shadows/Design.lean) uses the counting bound to choose dimensions. [Incidence](lean/Incidence/) handles the estimates for the bilinear graph, and [Filters](lean/Filters/) passes to independent words. Thus the extremal results have full proofs even where an auxiliary estimate is stated with different field or rank parameters in the text.

## Upper bounds and strict balance

The package includes [the maximum-density one-neighbour theorem](lean/BalancedTreePowers/Main.lean) and the proof of the [earlier counterexample's upper estimate](lean/Density/). Section references in those sources concern the [one-neighbour paper](https://doi.org/10.5281/zenodo.25664959) and the [counterexample paper](https://doi.org/10.5281/zenodo.25672646), respectively.

Between integers, [strict perturbation](lean/StrictDensity/Perturb.lean) is applied to a tree encoded with its edge loads. One exponent and one fixed power threshold work throughout a sufficiently small punctured neighbourhood. The tree may depend on the density. At integers both formal limits use the construction in the [counterexample paper](https://doi.org/10.5281/zenodo.25672646). For the [left limit](lean/FromLeft/Main.lean), Section 6 of the present paper uses a path and Lemma 5 with z = 0. Lean instead applies Density.fragment_lower to a [double star](lean/FromLeft/Embed.lean). Both arguments choose a fixed fragment before varying the density. The [right limit](lean/Endpoint/Main.lean) reuses the earlier Theorem 5 with [two oppositely oriented copies](lean/Endpoint/Realize.lean) of the one-sided pattern. The argument for finiteness applies to both choices of the leaf condition.

## Earlier results used in the paper

The page references below are to the linked versions.

* Bukh and Conlon distinguish the [family bounds, Lemmas 1.1 and 1.2, p. 3](https://arxiv.org/pdf/1506.06406v2#page=3), from [Conjecture 3.1, p. 10](https://arxiv.org/pdf/1506.06406v2#page=10). Avoiding the family avoids the single power, which gives the lower bound for all sufficiently large powers. The upper bound has no such implication.
* Conlon and coauthors present the [rational exponents theorem, Theorem 1.2, p. 2](https://arxiv.org/pdf/2610.18713v1#page=2), credited there to Epoch AI. Its existential statement differs from the universal [rooted power conjecture, Conjecture 4.1, p. 13](https://arxiv.org/pdf/2610.18713v1#page=13).
* Liu and Dai first require that the roots be exactly the leaves in [Theorem 1.3, p. 3](https://arxiv.org/pdf/2612.34985v1#page=3). They explain the extension to independent root sets in [Remark 6.4, p. 26](https://arxiv.org/pdf/2612.34985v1#page=26). Both statements require at least two root neighbours at every interior vertex.
* In the [one-neighbour paper, Theorems 1 and 2, pp. 1–2](https://zenodo.org/records/25664959/files/powers.pdf#page=1), the second theorem allows an unbalanced tree. Adding a root at each bare vertex can destroy balance. This is why Section 2 of the present paper needs the maximum-density version.
* The [counterexample paper, Theorems 1–5, pp. 1–3](https://zenodo.org/records/25672646/files/powers.pdf#page=1), gives failure at every rational density at least two, and determines the supremum at integers and in certain intervals. See also [Corollary 13, p. 11](https://zenodo.org/records/25672646/files/powers.pdf#page=11). The [perturbation in Lemma 14, p. 13](https://zenodo.org/records/25672646/files/powers.pdf#page=13), is used between integers. The present paper recalls [the cut test and paths, pp. 5–6](https://zenodo.org/records/25672646/files/powers.pdf#page=5), and [the fixed-tree upper estimate, pp. 10–11](https://zenodo.org/records/25672646/files/powers.pdf#page=10). The gap at density 9/4 in [Section 8, p. 14](https://zenodo.org/records/25672646/files/powers.pdf#page=14), illustrates what the symmetric construction adds.

## Proof inventory

The [415 selected targets](validation/targets.txt) comprise 79 from Envelope, 53 from Filters, 55 from Exteriors, 119 from Shadows, 46 from Incidence, 38 from Caterpillar, 16 from FromLeft and nine from the included earlier libraries. The proof export contains the transitive dependencies of these targets. The count includes technical lemmas. [Checks.lean](lean/Checks.lean) checks the output of the axiom inspection and [Statements.lean](lean/Statements.lean) prints 212 definitions and structures along with the theorem signatures.
