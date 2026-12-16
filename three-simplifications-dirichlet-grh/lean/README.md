# Three simplifications in the Alpöge–Claude argument for Dirichlet GRH

[twinheterodox · Hexagon 2611.00828v1](https://hexagonmath.org/2611.00828v1) · [Manuscript](../output/pdf/three-simplifications-dirichlet-grh.pdf) · [Statements](ThreeSimplificationsChallenge.lean) · [Proofs](ThreeSimplifications.lean)

**Theorem 1.1 is conditional on the arithmetic estimates.** Fix a Dirichlet character. Suppose the specified finite character data and inequalities exist throughout arbitrarily late intervals $[Y,Y^{3/2}]$ for every sufficiently small positive $\varepsilon$. Then the Dirichlet $L$-function of each primitive representative of a power of that character has no zero in $1/2 < \Re s < 1$. Lean proves this implication, including the analytic argument. The project leaves the construction of the theta lifts and the existence of the required arithmetic intervals open.

Start with [cyclic_criterion and its hypotheses](ThreeSimplifications/CyclicHost.lean). The host may change at every point of an interval. The character family stays fixed. This distinction matters because a pole belongs to the transform of one fixed function. A different sum on each interval would give no such information.

## From the arithmetic data to a fixed function

| Paper | Step | Lean proof |
| --- | --- | --- |
| Proposition 2.1 | Integrating the rank inequality gives the sharp shortfall $UH/(U+H)$, including the zero case. A two-point distribution realizes it. The resulting allowance fits within the earlier logarithmic bound. | [Slopes](ThreeSimplifications/Slopes.lean) · [Sharpness](ThreeSimplifications/Sharp.lean) · [Allowance](ThreeSimplifications/Allowance.lean) |
| Theorem 3.1 | Average the characters before comparing weights. The resulting nonnegative prime kernel lets every term use the same argument $x$. | [Prime kernel](ThreeSimplifications/Primes.lean) · [Common scale](ThreeSimplifications/Average.lean) |
| Section 4 | Group the actual weights by coset. The total discrepancy $L$ is at most $o\rho+1/(x-1)$, even when several tops project to one coset. | [Grouped weights](ThreeSimplifications/CyclicWeights.lean) · [Retained bound](ThreeSimplifications/RetainedCosets.lean) |
| Section 4 | Count the extensions to the four-element sign factor. The upper bound for the discarded coefficient is $3+3(o-1)\min\{1,1/(3o+1)+L\}$ and tends to $12o/(3o+1)<4$ as $L$ tends to zero. | [Extension counts](ThreeSimplifications/Extensions.lean) · [Actual coefficient](ThreeSimplifications/DiscardedExact.lean) · [Limit](ThreeSimplifications/LimitCoefficient.lean) |
| Section 4 | Match the retained prime sums by their inertia cosets, local values and centering constants. The primitive representatives are distinct and paired by conjugation. | [Local factors](ThreeSimplifications/Cosets.lean) · [Realization](ThreeSimplifications/Realization.lean) · [Primitive powers](ThreeSimplifications/PrimitivePowers.lean) |
| Corollary 4.1 | Bound the four size terms, the finite prime count and the retained sums. First leave the discarded sum explicit. Absorbing it directly gives $x^{1/2+(C+3)\varepsilon}$, which implies the stated bound with $C+4$. | [Size estimates](ThreeSimplifications/SizeBounds.lean) · [Prime bounds](ThreeSimplifications/PrimeBound.lean) · [Character bounds](ThreeSimplifications/CharacterBound.lean) · [First inequality](ThreeSimplifications/BeforeAbsorption.lean) · [Uniform bound](ThreeSimplifications/CyclicBound.lean) |

The paper assumes a nonnegative frame error $e$. In [integrated_rank](ThreeSimplifications/Slopes.lean), Lean allows any real $e$. Its square root equals $\sqrt{\max(e,0)}$, so a negative input contributes zero to the frame term.

The [finite data](ThreeSimplifications/Stages.lean) encode the orders by $a_t=xv_t$. The group is written additively. The set $R$ consists of the labels outside the first half and has size $F$. The Lean sum $J$ includes the factor $F$ that the paper divides out. Its input inequality therefore has right side $EF|A_0|$ before normalization. Finite cutoffs can contain extra prime powers because the positive part vanishes above the argument.

The level fixes the order $o$ and the primitive powers. The arithmetic hypotheses include the local Euler factors of the retained characters, the sign and exceptional-character restrictions, the unweighted coset proportions, the bound on the translated mean, the thick and thin estimates and the bounds on the discarded characters. The exponent constant $C$ is fixed before $\varepsilon$. The weight constant may depend on $\varepsilon$ and is uniform over all the intervals for that choice.

## Why long intervals detect a pole

[real_mellin](ThreeSimplifications/RealFamily.lean) identifies the absolutely convergent Mellin transform to the right of one. The [centering](ThreeSimplifications/Center.lean) removes the pole at one. At a zero in the strip, each vanishing family member contributes its multiplicity with a positive weight. The [residue formula](ThreeSimplifications/Residues.lean) therefore detects shared zeros and gives positive residues at real zeros.

The paper invokes a [theorem of Kaczorowski and Pintz](https://doi.org/10.1007/BF01949062). Lean proves the [one-sided implication](ThreeSimplifications/Oscillation.lean) needed here by a separate argument. Arbitrarily late intervals on which the function is negative force growing blocks of small [logarithmic moments](ThreeSimplifications/MomentGap.lean). Those moments are [Taylor coefficients](ThreeSimplifications/Moments.lean) of a translated transform. At a pole, multiplying by a linear factor makes the partial sums telescope. The small coefficients would force the resulting analytic function to vanish where its leading coefficient is nonzero. The [proof for several poles](ThreeSimplifications/GapPole.lean) first clears the other poles in the disk. This works even if no pole attains the supremum of their real parts.

[Proposition 5.1](ThreeSimplifications/WindowTransform.lean) moves each real pole to a nonreal pair and applies this argument. The [integral variant](ThreeSimplifications/IntegralCriterion.lean) averages backwards over $[x/2,x]$, with the function zero below one. Its [multiplier](ThreeSimplifications/Preserve.lean) is $(1-2^{-s})/s$, which preserves poles in the positive half-plane. The [majorant](ThreeSimplifications/Majorant.lean) includes integrability so an undefined integral cannot satisfy the bound.

## Reproducing the comparison

Use the pinned Lean and Mathlib 4.36.0 versions. From this directory run

~~~sh
lake exe cache get
lake --wfail build ThreeSimplificationsSolution
sh compare.sh
~~~

The [Challenge](ThreeSimplificationsChallenge.lean) imports only Mathlib and uses placeholders for the 42 comparison statements. The [Solution](ThreeSimplificationsSolution.lean) imports the proof library. The [configuration](comparator.json) permits only `propext`, `Classical.choice` and `Quot.sound`. The [Alpöge–Claude release](https://github.com/leanprover-community/riemann-hypothesis/tree/2f097b744a6460c73f3e4cc550baa83698409876) supplies mathematical background. All proof modules here use Lean and Mathlib.

[Source and alignment metadata](formalization.yaml) · [Apache License 2.0](LICENSE)
