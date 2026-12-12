# Auxiliary primes and interpolation points in the Alpöge–Claude argument for Dirichlet GRH

twinheterodox · 21 November 2026

Theorem 2.1 chooses interpolation points in exact coset proportions while meeting the spacing requirements on every long orbit. Page 4 compares the resulting zero loss with the earlier weighted estimate. Proposition 3.1 and Corollary 4.1 use a character-sum moment to select two auxiliary primes successively, with a bound uniform in the first choice.

[Read the 9-page paper](output/pdf/auxiliary-primes-and-interpolation-points.pdf) · [LaTeX source](paper/auxiliary-primes-and-interpolation-points.tex) · [Build instructions and finite checks](README.txt) · [Review scope](review/reading.txt)

The companion paper covers the subsequent passage from theta-lift estimates to a zero-free conclusion. [Three simplifications in the Alpöge–Claude argument for Dirichlet GRH](https://hexagonmath.org/2611.00828v1)

## Lean formalization

[Verified proof at the pinned commit](https://github.com/twinheterodox/riemann-hypothesis/blob/a13bb7e600b10cb1848909ba52113dcfd4c0bcfb/auxiliary-primes-and-interpolation-points/lean/README.md) · [Exact statements](lean/AuxiliaryPrimesChallenge.lean) · [Scope and build instructions](lean/README.md)

Lean verifies the finite sampling criterion, the moment inequality for arbitrary complex coefficients, the uniform bound under numerical hypotheses and the two-stage choice with explicit exclusion budgets. The asymptotic estimates for the sampling and the analytic inputs for the primes remain external.
