# Auxiliary primes and interpolation points in the Alpöge–Claude argument for Dirichlet GRH

[twinheterodox, Hexagon 2611.00839v1](https://hexagonmath.org/2611.00839v1) · [Paper](../output/pdf/auxiliary-primes-and-interpolation-points.pdf) · [Statements](AuxiliaryPrimesChallenge.lean) · [Proofs](AuxiliaryPrimes.lean)

The proof constructs a single set of interpolation points that works on all long orbits, bounds the exceptional primes uniformly in the coefficients, and selects both auxiliary primes with the required character estimates. These are inputs to the Dirichlet GRH argument. The project makes no claim to verify that entire argument.

## What Lean checks

The [independent statements](AuxiliaryPrimesChallenge.lean) import only Mathlib. The [comparison list](comparator.json) contains twelve theorems in the `AuxiliaryPrimes` namespace.

### Theorem 2.1

[interpolation_points](AuxiliaryPrimes/Points.lean) gives a single threshold for all finite abelian groups satisfying the two order bounds, all subgroups of bounded index and all bounded short lengths. The distinguished coset gets $4a$ sites and each other coset gets $3a$, with a positive common integer $a$. The total lies between $δN/2$ and $δN$.

[Spaced](AuxiliaryPrimes/Geometry.lean) tests both window lengths and every cyclic run of full tiles, at every origin. The [orbit definitions](AuxiliaryPrimes/Orbit.lean) omit a partial last tile and test the parity of the index measured from the origin. Cell indices start at zero, so odd indices correspond to the even-numbered cells in the paper. Since every long orbit passes, the set of failed long orbits in Section 2 is empty.

[interpolation](AuxiliaryPrimes/Interpolation.lean) repairs and completes a finite sample. [sampling](AuxiliaryPrimes/Reserve.lean) gives the finite probability criterion. The full proof supplies the [independent labels](AuxiliaryPrimes/ProductLaw.lean), [quota margins](AuxiliaryPrimes/Margins.lean), [run estimates](AuxiliaryPrimes/Runs.lean) and [scale bounds](AuxiliaryPrimes/CombinedCost.lean). It uses an exponential moment of the number of successful tiles.

### Proposition 3.1

[mangoldt_bound](AuxiliaryPrimes/FiniteSum.lean) allows arbitrary complex coefficients of norm at most one. A single exceptional set of size at most $4U^{1-γ}$ works for every real height from $Y$ to $Y^B$. The proof takes $γ$ to be the smaller of $1/8$ and $(2τ-α)/(128D)$. It allows any real logarithmic exponent, including the stated nonnegative range.

[quadratic_moment](AuxiliaryPrimes/Cancellation.lean) bounds the integer moment, [all_heights](AuxiliaryPrimes/Grid.lean) passes from grid points to the full interval, and [uniform_bound](AuxiliaryPrimes/Uniform.lean) bounds the number of exceptions for the resulting prime polynomial. The proof treats [prime powers](AuxiliaryPrimes/PowerTail.lean) and uses [quadratic reciprocity](AuxiliaryPrimes/Reciprocity.lean).

### Corollary 4.1

[auxiliary_pair](AuxiliaryPrimes/Pair.lean) proves the two prime windows, coprimality, the simultaneous product congruence, uniqueness and nonprincipality of the primitive representatives, the centered prime sum bound, the logarithmic derivative bound and both zero-free heights.

- [progression_screen](AuxiliaryPrimes/Screen.lean) bounds the loss from any fixed number of tests and a separate set of exclusions. Here $γ=ε/(64000B)$.
- [sifted_progressions](AuxiliaryPrimes/Pair.lean) supplies the [progression count](AuxiliaryPrimes/Count.lean) and [zero-density exclusions](AuxiliaryPrimes/Sweep.lean). For every positive tolerance, at least one minus that fraction of candidates survives, uniformly over admissible classes and tests. [The second choice](AuxiliaryPrimes/PairChoice.lean) uses the first prime in its modulus and coefficient sequences.
- [two_primes and transfer](AuxiliaryPrimes/Selection.lean) record the finite budget argument and the signed remainder identity. The full proof uses the uniform surviving proportion, [exact conductors](AuxiliaryPrimes/Representative.lean) and the [analytic transfer](AuxiliaryPrimes/Boxes.lean). For prime denominators the Jacobi symbols in the statement equal the Legendre symbols.

## Dependencies and verification

Lean 4.36.0 and the [pinned packages](lake-manifest.json) are required. The solution uses [the Lean 4.36 port of the Alpöge proof](https://github.com/leanprover-community/riemann-hypothesis/tree/ce79d94f61a328de78dd5cbdb32ad541d5468e78) for results on primes in progressions, zero density, character twists, analytic tails and logarithmic derivatives. It derives the two-stage choice from the moment argument above. The upstream selection and mean-square theorems are outside the import closure.

The upstream checkout is large. Its [source notice](https://github.com/leanprover-community/riemann-hypothesis/blob/ce79d94f61a328de78dd5cbdb32ad541d5468e78/README.md#license) describes a verification mirror of a submission published without a license. This repository refers to that revision by its Git identifier. The [project license](LICENSE) covers our own files only.

With Lean, LeanExport and Comparator installed, run these commands from this directory.

~~~sh
lake build AuxiliaryPrimesSolution
sh compare.sh
~~~

The proof libraries treat warnings as errors. Some external modules emit linter notices. The statement templates contain the only placeholders in this project. The comparison permits only `propext`, `Classical.choice` and `Quot.sound`.

[Verification script](compare.sh) · [Formalization metadata](formalization.yaml)
