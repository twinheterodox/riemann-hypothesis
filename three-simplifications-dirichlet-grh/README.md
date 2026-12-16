# Three simplifications in the Alpöge–Claude argument for Dirichlet GRH

twinheterodox · 21 November 2026

[Read the 10-page paper](output/pdf/three-simplifications-dirichlet-grh.pdf) · [Hexagon 2611.00828v1](https://hexagonmath.org/2611.00828v1)

How can an upper bound for a prime sum, available only on selected intervals, rule out a zero of a Dirichlet L-function? The paper follows one centered prime sum from a lattice inequality to a zero-free criterion. The main result compares the character sums at a common scale and allows more variation in their weights while preserving the exponent in the upper bound. Two accompanying arguments remove a logarithmic loss from the lattice estimate and handle a possible real zero using an oscillation theorem. The construction of the theta lifts and the estimates producing the intervals are inputs.

- [LaTeX source](paper/three-simplifications-dirichlet-grh.tex)
- [Build instructions and exact checks](README.txt)
- [Mathematical and exposition review](review/reading.txt)

## Lean formalization

[Verified proof at the pinned commit](https://github.com/twinheterodox/riemann-hypothesis/blob/68c8e41a718dcf5db89b2a91d5c6b49446685897/three-simplifications-dirichlet-grh/lean/README.md) · [Exact statements](lean/ThreeSimplificationsChallenge.lean) · [Scope and build instructions](lean/README.md)

The proof covers the sharp slope bound, the common-scale comparison and the estimates for retained and discarded characters. Lean derives the Mellin transform and its pole data, proves the required oscillation step using logarithmic moments, and establishes both the pointwise and integral criteria. Theorem 1.1 still assumes the arithmetic estimates that produce the intervals. The construction of the theta lifts lies outside the paper's conditional result.
