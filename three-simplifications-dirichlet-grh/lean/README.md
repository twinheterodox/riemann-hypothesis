# Three simplifications in the Alpöge–Claude argument for Dirichlet GRH

[twinheterodox, Hexagon 2611.00828v1](https://hexagonmath.org/2611.00828v1) · [Paper](../output/pdf/three-simplifications-dirichlet-grh.pdf) · [Statements](ThreeSimplificationsChallenge.lean) · [Proofs](ThreeSimplifications.lean)

**Conditional result.** The last theorem rules out zeros of the selected Dirichlet L-functions in the strip $1/2 < \Re s < 1$ under two explicit hypotheses. The arithmetic hypothesis gives finite character data throughout arbitrarily late intervals. The analytic hypothesis describes the poles and supplies the oscillation theorem. Establishing those inputs for every character family is outside this project.

## What Lean proves

| Paper | Result | Declaration in ThreeSimplifications |
| --- | --- | --- |
| Proposition 2.1 | The integrated shortfall is at most $UH/(U+H)$, interpreted as zero when both parameters vanish. Integrating the rank inequality bounds the target mean. | [shortfall, integrated_rank](ThreeSimplifications/Slopes.lean) |
| Proposition 2.1 | A distribution on two points attains the loss. | [sharp](ThreeSimplifications/Sharp.lean) |
| Theorem 3.1 | The comparison at a single scale preserves the constants and the actual weights. | [common_scale](ThreeSimplifications/Average.lean) |
| Section 4 | Reweighting changes each Fourier coefficient by at most $1/(x-1)$. | [share_error](ThreeSimplifications/Shares.lean) |
| Section 4 | The error keeps the actual discarded coefficients. With the cyclic multiplicities the discarded factor is at most $3+3(o-1)\min(1,c+\eta+1/(x-1))$. | [retained](ThreeSimplifications/Retained.lean), [discarded](ThreeSimplifications/Discarded.lean) |
| Corollary 4.1 | For the fixed sum, the error of order $x^{1/2+(C+21/8)\varepsilon}$ is absorbed into $x^{1/2+(C+3)\varepsilon}$ on sufficiently late intervals. | [intervals](ThreeSimplifications/Interval.lean) |
| Proposition 5.1 | The pointwise window criterion rules out both the real principal parts and any remaining singularity to the right of the threshold. | [upper_window](ThreeSimplifications/Criterion.lean) |
| Theorem 1.1 | The zero-free conclusion for Mathlib’s Dirichlet L-functions follows from upper windows, or directly from the finite hosts and the analytic inputs. | [zero_free](ThreeSimplifications/Chain.lean), [from_hosts](ThreeSimplifications/Interval.lean) |

## Where the assumptions enter

The [finite sums](ThreeSimplifications/Primes.lean) use the von Mangoldt function. The finite cutoff must contain the terms needed at the scales in use to recover the paper’s sums. The proof works for arbitrary nonempty local sets and centering constants. It proves the character orthogonality calculation, [weight comparison](ThreeSimplifications/Weight.lean), [translation count](ThreeSimplifications/Translate.lean) and [projection](ThreeSimplifications/Fourier.lean). The [input record](ThreeSimplifications/Stages.lean) states positivity, spread, thick and thin estimates and the averaged divisibility bound. The slope comparison is proved separately. Its use in constructing the divisibility bound is external.

[HostAt](ThreeSimplifications/Data.lean) allows the group, orders and weights to vary with the point. The function, exponent constant and uniform estimates are fixed on each family of intervals. The hypothesis includes identification with the fixed sum, the unweighted Fourier error and bounds for the prime count, retained sums and discarded characters. The fixed constant dominates the order and the number discarded. This uses the coarser estimate for the discarded contribution in the interval proof. The sharper estimate is a separate target. The project assumes the arithmetic estimates and the construction of the theta lifts.

[PoleData](ThreeSimplifications/Chain.lean) supplies a regular remainder, positive real residues, a zero-to-singularity implication and the Kaczorowski–Pintz [sign-change implication](ThreeSimplifications/Window.lean) for the perturbed function and its transform. Lean proves the [pole displacement](ThreeSimplifications/Poles.lean) and the contradiction on power intervals. The Mellin transform calculation, the oscillation theorem itself, the integral variant and the functional equation are outside the verification.

The [Alpöge–Claude release](https://github.com/leanprover-community/riemann-hypothesis/tree/2f097b744a6460c73f3e4cc550baa83698409876) is a mathematical reference. All proof modules here depend only on Mathlib and Lean.

## Verification

With Lean and Mathlib 4.36.0, run the following from this directory.

~~~sh
lake exe cache get
lake build ThreeSimplificationsSolution
sh compare.sh
~~~

[Comparator configuration](comparator.json) · [Verification script](compare.sh) · [Formalization metadata](formalization.yaml) · [Apache License 2.0](LICENSE)

Only the [Challenge](ThreeSimplificationsChallenge.lean) uses placeholders. The [Solution](ThreeSimplificationsSolution.lean) proves all eleven targets with the three permitted axioms of Lean.
