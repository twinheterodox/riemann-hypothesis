# Auxiliary primes and interpolation points in the Alpöge–Claude argument for Dirichlet GRH

twinheterodox · 21 November 2026

Theorem 2.1 chooses interpolation points in exact coset proportions while meeting the spacing requirements on every long orbit. Page 4 compares the resulting zero loss with the earlier weighted estimate. Proposition 3.1 and Corollary 4.1 use a character-sum moment to select two auxiliary primes successively, with a bound uniform in the first choice.

[Read the 9-page paper](output/pdf/auxiliary-primes-and-interpolation-points.pdf) · [LaTeX source](paper/auxiliary-primes-and-interpolation-points.tex) · [Build instructions and finite checks](README.txt) · [Review scope](review/reading.txt)

The companion paper covers the subsequent passage from theta-lift estimates to a zero-free conclusion. [Three simplifications in the Alpöge–Claude argument for Dirichlet GRH](https://hexagonmath.org/2611.00828v1)

## Lean formalization

[Verified proof at the pinned commit](https://github.com/twinheterodox/riemann-hypothesis/blob/c21cf616468fcaf8f35ce1af4773900d781a4842/auxiliary-primes-and-interpolation-points/lean/README.md) · [Exact statements](lean/AuxiliaryPrimesChallenge.lean) · [Scope and build instructions](lean/README.md)

Lean proves the existence of one set of interpolation points with the specified counts and spacing on every long orbit. The uniform exceptional-set estimate then gives both prime choices, with the second progression and its character tests allowed to depend on the first prime. The proofs of the analytic inputs are pinned in the Lean guide.
