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
2797 Lean modules, carved out of the 211584 in the upstream library, and every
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
| EffectiveABC | 94 / 60 | 2116 / 1154 (1.83x) | 9.2 / 7.3 | 117428 / 105606 |
| ExtendedRiemannHypothesis | 288 / 116 | 4641 / 2434 (1.91x) | 12.9 / 8.8 | 199900 / 168289 |
| HeckeArtin | 291 / 115 | 4851 / 2466 (1.97x) | 12.6 / 8.9 | 199629 / 167977 |
| Schanuel | failed, out of memory at 90 GiB, after 1937 / 145 | failed after 46309 / 3691 | 90 (the cap) / 10.8 | 1409441 / 275612 |
| EffectiveVojta | 411 / 111 | 6277 / 2259 (2.78x) | 18.7 / 8.3 | 298996 / 175983 |
| Beal | 337 / 275 | 4219 / 2399 (1.76x) | 15.0 / 13.5 | 176207 / 170496 |
| FermatLastTheorem | 382 / 283 | 4543 / 2090 (2.17x) | 14.9 / 9.2 | 176243 / 151458 |
| all six together | not buildable (Schanuel) / 471 | not buildable / 8844 | not buildable / 17.8 | 1717118 / 584724 |

The all-six row leaves out HeckeArtin because its proof is part of ExtendedRiemannHypothesis's:
the ExtendedRiemannHypothesis solution imports the HeckeArtin solution, so building the
first builds the second.

The whole upstream library (at `d8a83e95f`) is 211584 modules and about 37.8 million lines; this repository is
2797 modules and 583340 lines under `OAI/`. The per-target and all-six line counts also include the challenge
files in `ComparatorChallenges/`, so the all-six row is larger than this total.

All builds ran on one dedicated m7i.8xlarge (32 logical CPUs, 123 GB of RAM) running nothing
else, one after another in one sitting, each in a fresh build directory, under a 100 GiB memory
cap (90 GiB for the original Schanuel build). CPU is user plus system time of the build's control
group, and peak is its peak memory.

Original: openai/math on Lean 4.34.1, commit `0a7d702ba` for EffectiveABC,
ExtendedRiemannHypothesis, HeckeArtin, Schanuel and EffectiveVojta, and `d8a83e95f` for Beal
and FermatLastTheorem, with upstream's lakefile options. The challenge files here are compared
with those at `d8a83e95f`. That commit adds five lines of local instance attributes to
EffectiveVojta's challenge file. The other four challenge files that exist at `0a7d702ba` are
the same at both commits.

Here: this repository at `f27aa527`, Lean 4.36.0, with this repository's lakefile options
(asynchronous elaboration and linters off). The wall, CPU and peak columns were measured at
`f27aa527`; the line counts are for this commit.

Each cell is the mean of 2 runs (1 for the original Schanuel), and of 4 runs for EffectiveABC, HeckeArtin and EffectiveVojta,
with original and here builds alternating. Runs of one target differ by at most 3% in CPU,
except that the first two runs of HeckeArtin and EffectiveVojta (both sides) were up to 14%
above the last two.

## Building

```sh
lake exe cache get
lake build
```

`lake build OAI.NumberTheory.ABC.Effective.Main` builds the effective abc target alone.
