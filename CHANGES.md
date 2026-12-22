# What is different from OpenAI's release

This repository takes a fixed set of results from OpenAI's openai/math release and keeps only what their proofs
use, on Lean 4.36. The results are:
- the effective abc theorem;
- the Riemann hypothesis, the generalized Riemann hypothesis for Dirichlet L-functions of primitive characters,
  and the extended Riemann hypothesis for Dedekind zeta functions;
- for a finite-order Hecke character, with any finite set of Euler factors removed, an L-function that is
  holomorphic in the open critical strip and has all its zeros there on the critical line;
- for an Artin L-function, with any finite set of Euler factors removed, no zeros or poles in the open critical
  strip off the critical line;
- Schanuel's conjecture;
- an effective truncated Vojta height inequality for algebraic points of bounded degree;
- the Beal conjecture and Fermat's Last Theorem.

Each has a comparator configuration that checks the proof against the challenge statement. The challenge
statements are OpenAI's; OpenAI took four of them (Beal, FermatLastTheorem, Schanuel and
ExtendedRiemannHypothesis) from Formal Conjectures. Compared with openai/math at `d8a83e95f`, they are unchanged
here except for one added `noncomputable` in ExtendedRiemannHypothesis and three `Primcodable` shortcut instances
in EffectiveVojta, which replace a raised instance search limit.

The files under `OAI/` are modified versions of files from openai/math, released under the Apache License 2.0,
apart from the new files listed below. This file describes the modifications, as section 4(b) of that license asks.

New files, written for this repository: `OAI/NumberTheory/Vojta/Geometry/Birational/Strata.lean`,
`StrataBlowup.lean` and `StrataInduction.lean` in the same directory (simple normal crossings by blowing up
strata), `OAI/NumberTheory/Transcendence/Curves/SolEtale.lean` (étale maps as local biholomorphisms) and
`OAI/NumberTheory/Transcendence/Schanuel/PolynomialGap/Fixed.lean` (algebraic coordinates on the sheets).

## Schanuel builds
OpenAI's Schanuel proof imports six files whose kernel checks each used more than 80 GiB of memory when built on a
32-core machine with 123 GB of memory under a 90 GiB memory cap. Drew Sutherland's published build of OpenAI's
solution modules ([math.mit.edu/~drew/schanuel](https://math.mit.edu/~drew/schanuel/)) ran on a 192-core machine
with 384 GB of memory and took 4,891 s of wall time. One of the six asks the kernel to compare two descriptions of
the same object whose index category is spelled in two different ways. The Schanuel theorem uses nothing from any
of the six. Keeping only what the proof uses removes them. On the 123 GB machine, OpenAI's Schanuel build reached
the 90 GiB cap: three files, two of them among the six, were stopped for lack of memory, and the build failed
after 32 minutes. Ours builds in about 145 s
with a peak of about 10.8 GiB.

## Mathematical simplifications
- **Schanuel without the independence of logarithms.** OpenAI's proof first establishes, as a separate step, that
  logarithms of algebraic numbers which are linearly independent over Q are algebraically independent. That is an
  open conjecture in its own right, and its proof takes about 36,000 lines. It is used once: to show that a minimal
  counterexample to Schanuel has some e^{z_i} transcendental. The rest of the argument never needs this. When every
  e^{z_i} is algebraic, the algebraic coordinates stay fixed on the approximating sheets (the coordinate's minimal
  polynomial is too small there to be nonzero, by the sheets' gap bound, and its other roots are too far away),
  and the transversality condition holds automatically because every index is a pivot. So the main argument
  already covers the algebraic case, and the whole first step goes: 205 new lines and about 49,000 lines deleted
  (the 36,000 lines of that proof and about 13,000 lines that only it used), and Schanuel's build uses 20% less
  CPU. The independence of logarithms is a short corollary of Schanuel.
- **Vojta: simple normal crossings by blowing up strata.** The effective Vojta proof needs, for a normal-crossings
  divisor on a smooth proper variety, a proper birational model on which the divisor has simple normal crossings.
  OpenAI's proof gets this from Chow's lemma and general resolution of singularities. Here it comes from repeatedly
  blowing up the deepest stratum of the divisor, a classical lemma of Szabó (cited in `StrataInduction.lean`): about 1,000 new lines in place of
  about 10,200. The number of branches through a point is read off from prime local equations in an étale chart,
  which unique factorisation makes independent of the chart.
- **Vojta: the discrepancy of that model.** The proof then needs the log canonical bundle of the model to differ
  from the pullback of the original by an effective line bundle. OpenAI's proof gets this from a general statement
  about arbitrary morphisms, proved with the log cotangent sheaf. Only the birational case is used, and there it
  follows from a determinant identity: on each chart every pulled-back coordinate is a unit times a monomial in the
  coordinates upstairs, and taking determinants of diag(v) A = C diag(t), with A the Jacobian matrix, gives the
  divisibility directly. The log cotangent sheaf goes (about 340 lines net). The monomial form of the pulled-back
  coordinates is itself proved directly: a germ invertible off the simple normal crossings boundary divides a power
  of the boundary equation, and the chart coordinates through the point are prime, so it factors as a unit times a
  monomial. The divisorial log structures that used to give this go (about 1,270 lines net).
- **Schanuel: conjugate points by field theory.** A step showing that a point and its image under an automorphism
  of C fixing a number field are conjugate went through the Zariski closure of the orbit. It now uses the ideal of
  polynomials over the algebraic numbers vanishing at the point: it is finitely generated, so a number field
  contains all the coefficients of its generators, an automorphism fixing that field fixes the ideal, and two
  points with the same ideal are conjugate over the algebraic numbers (about 420 lines net).
- **Schanuel: Galois orbits by Artin's lemma.** The calibration step needs an ultrafilter on the automorphisms of C
  and the fact that orbits of a point span what they should; both went through the Zariski topology on affine
  groups. They now follow from Artin's lemma (conjugates of linearly independent numbers satisfy no linear
  relation over C) and the Nullstellensatz, and the affine-group topology goes (about 1,200 lines net).

## Lower-tech replacements
- An étale map is a local biholomorphism, now from Mathlib's standard local form of étale algebras and the analytic
  implicit function theorem, in place of a scheme-level argument through Henselian rings.
- Mathlib's Wiener-Ikehara theorem in place of the repository's own Tauberian argument.
- Hermite functions are needed only in degrees 0 and 1, once an unused property is deleted.
- Fermat's Last Theorem from Mathlib's exponents 3 and 4 and the prime-exponent case of the Beal argument, instead
  of through all of Beal.
- Direct proofs in place of single-use general theory, for example a short conjugate-embedding argument replacing
  a dimension theory of Zariski closures, and a 17-line clopen-subgroup argument replacing an identity-component API.
- Structure fields that no proof reads were deleted, with every proof that only filled them.

## Engineering
- Ported from Lean 4.34.1 to Lean 4.36.
- Build CPU 1.8 to 2.8 times lower than OpenAI's, on the same machine, for each of the six comparator targets
  whose original build finishes (Schanuel's original runs out of memory). The README compares OpenAI's build on Lean
  4.34.1 with upstream's options against this repository's build on Lean 4.36 with its own options (asynchronous
  elaboration and linters off). So the factor combines the port, the build options and the changes here: modules
  merged where they belong together, exact duplicate declarations merged, slow elaboration steps fixed.
- 341 proofs shortened by more than a quarter.
- A proof macro in Beal whose kernel replay stalled on Lean 4.36 was fixed.
- Beal's finite search (`Pair/Rectangles.lean`, the slowest file) uses about a quarter less CPU at the same peak
  memory: the kernel evaluates it with primitive `Nat` operations and recursors, reads its residue tables from
  literals checked once, and searches two smaller boxes, one cut by a new height bound for exponents (3, j, k) with
  j, k at least 7, and one starting where the sieve stops.
- One `set_option` remains, in that file: every other option that raised a limit or changed transparency was
  removed by fixing its cause (instances declared for large code types, statements typed at the right point type).
