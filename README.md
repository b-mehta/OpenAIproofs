# OpenAIproofs

Lean formalizations of a selection of the results from
[openai/math](https://github.com/openai/math), ported to Lean 4.36.0: the effective abc theorem,
the Riemann hypothesis and some of its extensions, Schanuel's conjecture, an effective form of Vojta's
height inequality in bounded degree, the Beal conjecture and Fermat's Last Theorem.

## Credit

The formalizations are OpenAI's, released in
[openai/math](https://github.com/openai/math) under the Apache License 2.0,
which this repository keeps. Starting from that release, this repository keeps
only what the results below use, ports it to Lean 4.36, and changes it: several
proofs are replaced by shorter or lower-tech arguments and large unused parts
are removed, as described in [CHANGES.md](CHANGES.md). The manuscripts and
reasoning summaries live in openai/math.

Four challenge statements (Beal, FermatLastTheorem, Schanuel and
ExtendedRiemannHypothesis) come from
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) (Google
DeepMind), under the Apache License 2.0, with their headers kept. So do the statements in
`OAI/NumberTheory/Beal/GCD.lean`, `OAI/NumberTheory/Beal/FermatLastTheorem.lean` and
`OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean`. The proofs in the first
and third are OpenAI's, and the proof in `FermatLastTheorem.lean` was written for this
repository. Some code is adapted from Mathlib and from Lean core, also with their headers
kept. From Lean core, `OAI/NumberTheory/Beal/Rate/Tactic.lean` adapts a helper from
`Lean.Expr`, and `OAI/NumberTheory/Beal/Tactic/PackedRing.lean` adapts parts of the `grind`
tactic.

This repository is not affiliated with or endorsed by OpenAI.

## What is here

Seven comparator targets covering five families:

| family | comparator configs |
|---|---|
| abc conjecture | EffectiveABC |
| Riemann hypothesis | ExtendedRiemannHypothesis, HeckeArtin |
| Vojta | EffectiveVojta |
| Schanuel | Schanuel |
| Beal and Fermat | Beal, FermatLastTheorem |

The import closure of those targets, trimmed to the declarations they use, is
2817 Lean modules, carved out of the 211584 in the upstream library, and every
one of them is checked into this repository. Mathlib is the only dependency.
Upstream's lakefile requires 34 packages besides Mathlib and patches some of them
for compatibility. None of these packages is in this closure, so neither they nor
the patches appear here, and building this repository fetches nothing from
openai/math.

`ComparatorChallenges/*.json` holds each target's declaration list and permitted
axioms, in the format the
[comparator](https://github.com/leanprover/comparator) tool reads.

## Compared with the original release

Building each target from scratch, with Mathlib prebuilt, against the same target in
openai/math. Wall and CPU are seconds, peak is GiB, lines are the project `.lean` lines in
the import closure of the target's solution and challenge modules.

| target | wall: original / here | CPU: original / here | peak: original / here | lines: original / here |
|---|--:|--:|--:|--:|
| EffectiveABC | 98 / 64 | 2164 / 1248 (1.73x) | 9.6 / 7.2 | 117428 / 105675 |
| ExtendedRiemannHypothesis | 320 / 123 | 4764 / 2561 (1.86x) | 13.6 / 8.8 | 199900 / 168327 |
| HeckeArtin | 287 / 119 | 4756 / 2562 (1.86x) | 13.2 / 9.2 | 199629 / 168015 |
| Schanuel | out of memory at 90 GiB / 150 | not finished / 3844 | over 90 / 10.5 | 1409441 / 291345 |
| EffectiveVojta | 407 / 116 | 6193 / 2358 (2.63x) | 18.8 / 8.3 | 298996 / 178122 |
| Beal | 391 / 289 | 4409 / 2508 (1.76x) | 15.6 / 13.6 | 176207 / 170361 |
| FermatLastTheorem | 370 / 260 | 4341 / 2018 (2.15x) | 15.8 / 9.3 | 176243 / 151323 |
| all six together | not buildable (Schanuel) / 507 | not buildable / 9323 | not buildable / 17.9 | 1717118 / 589652 |

The "here" wall, CPU and peak columns were measured before the later commits that delete
unimported modules and redundant options. The "here" line counts are for this commit. The
all-six row leaves out HeckeArtin because its proof is part of ExtendedRiemannHypothesis's:
the ExtendedRiemannHypothesis solution imports the HeckeArtin solution, so building the
first builds the second.

The whole upstream library (at `d8a83e95f`) is 211584 modules and about 37.8 million lines; this repository is
2817 modules and 588268 lines under `OAI/`. The per-target and all-six line counts also include the challenge
files in `ComparatorChallenges/`, so the all-six row is larger than this total.

Measured on m7i.8xlarge machines (32 logical CPUs, 123 GB of RAM). Separate machines of
this type differ by a few percent in CPU time, so the ratios carry that uncertainty.

Original: openai/math on Lean 4.34.1, commit `0a7d702ba` for EffectiveABC,
ExtendedRiemannHypothesis, HeckeArtin, Schanuel and EffectiveVojta, and `d8a83e95f` for Beal
and FermatLastTheorem, with upstream's lakefile options. The challenge files here are compared
with those at `d8a83e95f`. That commit adds five lines of local instance attributes to
EffectiveVojta's challenge file. The other four challenge files that exist at `0a7d702ba` are
the same at both commits. These builds ran on a machine of this
type that was also running other jobs; each build started only once the machine's load was
below a set threshold. HeckeArtin's original is the exception: it was measured on a dedicated
machine, 2 runs.

Here: Lean 4.36.0, on a dedicated machine of the same type running nothing else, the builds
one after another, with this repository's lakefile options (asynchronous elaboration and
linters off). Means of 2 to 5 runs for the original, 2 runs here (the two runs of each target
differ by at most 1.3% in CPU).

## Building

```sh
lake exe cache get
lake build
```

`lake build OAI.NumberTheory.ABC.Effective.Main` builds the effective abc target alone.
