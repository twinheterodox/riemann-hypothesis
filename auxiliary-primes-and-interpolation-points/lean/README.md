# Auxiliary primes and interpolation points in the Alpöge–Claude argument for Dirichlet GRH

[twinheterodox, Hexagon 2611.00839v1](https://hexagonmath.org/2611.00839v1) · [Paper](../output/pdf/auxiliary-primes-and-interpolation-points.pdf) · [Statements](AuxiliaryPrimesChallenge.lean) · [Proofs](AuxiliaryPrimes.lean)

The formalization covers seven finite results. Its two main calculations are the local cost of repairing overcrowded windows and the high moment of a sum of quadratic characters. The application to the asymptotic parameters requires additional estimates.

## Interpolation points

[interpolation](AuxiliaryPrimes/Interpolation.lean) assumes a compulsory set inside an eligible set, with room in each fibre for the desired count. A [maximal disjoint family](AuxiliaryPrimes/Repair.lean) of short-window obstructions meets every obstruction. When at most two members meet the same run, the deletion removes at most $2(K+1)$ sites there. From $2(K+1)+1$ disjoint protected tiles at least [one survives](AuxiliaryPrimes/Marks.lean). The [completion](AuxiliaryPrimes/Fill.lean) fills the distinguished fibre to $4a$ and all others to $3a$, for a total of $(3g+1)a$ points across $g$ fibres.

[sampling](AuxiliaryPrimes/Reserve.lean) gives a sufficient probability inequality for this construction on a finite sample space. A joint inclusion bound controls the expected number of [eligible obstructions](AuxiliaryPrimes/Sampling.lean). The proof also counts the unions of [three disjoint obstructions](AuxiliaryPrimes/Obstructions.lean) hitting one run. The exponent for this term is $3(K+1)$.

The data specify the windows, runs and a mark predicate on the selected sites of each tile. They can encode the orbit origin, parity and cell restrictions. Instantiating the construction on all long orbits, estimating the probability of the protected marks and fibre margins, and checking the density and asymptotic size conditions of Theorem 2.1 remain external.

## Quadratic moments

For distinct odd primes $p_i\le Z$ and complex coefficients $b_i$, write $P(t)=\sum_i b_i (\frac{t}{p_i})$, $B_1=\sum_i |b_i|$ and $B_2=\sum_i |b_i|^2$. The theorem [quadratic_moment](AuxiliaryPrimes/Cancellation.lean) proves

$$
\sum_{t=1}^U |P(t)|^{2k}
\le U(2k-1)!! B_2^k + Z^{2k} B_1^{2k}.
$$

The [expansion](AuxiliaryPrimes/Moment.lean) uses $k$ coefficients and $k$ conjugates. [Pairings](AuxiliaryPrimes/Pairings.lean) bound the terms unchanged by every choice of signs on the primes. For each other term the [Chinese remainder theorem](AuxiliaryPrimes/Symbols.lean) supplies a unit that changes the product. A [complete period](AuxiliaryPrimes/Periods.lean) therefore sums to zero. The remainder uses the product of the moduli with repetitions, still at most $Z^{2k}$.

[all_heights](AuxiliaryPrimes/Grid.lean) uses [concavity](AuxiliaryPrimes/Chords.lean) between the endpoints and the prime breakpoints. [uniform_bound](AuxiliaryPrimes/Uniform.lean) proves that at most $2U^{1-\gamma}$ integers fail a test anywhere on the interval under explicit [coefficient and scale bounds](AuxiliaryPrimes/Saving.lean). This is the polynomial after reciprocity in Proposition 3.1. The reduction to that polynomial, the estimates for higher prime powers and the asymptotic verification of the inequalities are outside the formalization.

## Two successive choices

[two_primes and transfer](AuxiliaryPrimes/Selection.lean) check the successive selection from prescribed prime progressions with enough candidates relative to the [exception budgets](AuxiliaryPrimes/Tests.lean), and the signed remainder identity for the centered sum. The second set of tests can depend on the first prime. The transfer assumes upper bounds on the truncated sum and the scaled remainder. The progression counts, zero-density bound, primitive-character identifications, tail analysis and logarithmic derivative estimate in Corollary 4.1 are external.

The [Alpöge–Claude source](https://github.com/leanprover-community/riemann-hypothesis/tree/27ebae60c925d30d2283ff80d2e53ffb104ec753) provides the setting for the application. The proof modules use only Lean and Mathlib.

## Verification

With Lean and Mathlib 4.36.0, run the following from this directory.

~~~sh
lake exe cache get
lake build AuxiliaryPrimesSolution
sh compare.sh
~~~

[Comparator configuration](comparator.json) · [Verification script](compare.sh) · [Formalization metadata](formalization.yaml) · [Apache License 2.0](LICENSE)

Only the [Challenge](AuxiliaryPrimesChallenge.lean) uses placeholders. The [Solution](AuxiliaryPrimesSolution.lean) proves all seven targets with the three permitted axioms of Lean.
