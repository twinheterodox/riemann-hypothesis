Auxiliary primes and interpolation points in the Alpöge–Claude argument for Dirichlet GRH
twinheterodox
21 November 2026

Read output/pdf/auxiliary-primes-and-interpolation-points.pdf. The editable
source, including the diagram, is paper/auxiliary-primes-and-interpolation-points.tex.

The paper is for graduate readers familiar with finite character theory,
basic probability and Dirichlet L-functions. Theorem 2.1 constructs a
single set of interpolation points attaining exact coset counts and the
required spacing on every sufficiently long translation orbit. Section 2.3
identifies the exceptional-orbit loss this removes from the original local
divisibility bound. Proposition 3.1 bounds a family of exceptional quadratic
sums by an integer moment. Section 4 uses the bound twice, with the first
prime fixed before the second choice, to obtain the auxiliary primes at
the tolerance used for Dirichlet GRH. That application uses the original
zero-density and analytic transfer estimates.

This is a companion to “Three simplifications in the Alpöge–Claude argument
for Dirichlet GRH” (Hexagon 2611.00828v1). The present proofs concern the
field and point selections that preceded the comparison in that paper.
The papers may be read independently.

Build with pdfLaTeX, Latin Modern, PGF/TikZ and the packages listed in the
preamble. From this project directory run

  mkdir -p build output/pdf
  pdflatex -halt-on-error -interaction=nonstopmode -output-directory=build paper/auxiliary-primes-and-interpolation-points.tex
  pdflatex -halt-on-error -interaction=nonstopmode -output-directory=build paper/auxiliary-primes-and-interpolation-points.tex
  cp build/auxiliary-primes-and-interpolation-points.pdf output/pdf/

Run the finite examples from the same directory using Python 3.

  python3 checks/check_examples.py
  python3 checks/independent-checks.py

The first checker tests the protected tile under 7,008 completions, deletions and
run choices, and checks 1,134 physical spans on cycles with a remainder.
It verifies the two examples modulo 15, all 94 mixed patterns of total
degrees 2, 4, 6 and 8 on the primes 3, 5 and 7, and four moments with
nonreal coefficients in exact integer arithmetic. The general bounds are
proved in the manuscript.

The second checker, written independently for the audit of the 21 November
draft, requires Python 3.10 or later. It enumerates maximal disjoint
obstruction families in two directions on an eight-site cycle, tests
wraparound and exact coset completion, and checks character moments and the
signed remainder identity. See review/reading.txt for the scope of the
mathematical and exposition reviews.
