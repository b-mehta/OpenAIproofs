# OpenAIproofs

Lean formalizations of the Diophantine and transcendence results from
[openai/math](https://github.com/openai/math), ported to Lean 4.36.0.

## Credit

All Lean sources here were produced by OpenAI and released in
[openai/math](https://github.com/openai/math) under the Apache License 2.0,
which this repository keeps. The manuscripts the formalizations accompany, and
the reasoning summaries behind them, live in that repository. This repository
adds the toolchain port and the build configuration.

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
2860 Lean modules, carved out of the 211584 in the upstream library, and every
one of them is checked into this repository. Mathlib is the only dependency:
upstream's 27 third-party packages and their compatibility patches sit outside
this closure, so neither appears here, and building this repository fetches
nothing from openai/math.

`ComparatorChallenges/*.json` holds each target's declaration list and permitted
axioms, in the format the
[comparator](https://github.com/leanprover/comparator) tool reads.

## Compared with the original release

Building each target from scratch, with Mathlib prebuilt, against the same target in
openai/math. Wall and CPU are seconds, peak is GiB, lines are the project `.lean` lines in
the import closure of the target's solution and challenge modules.

| target | wall: original / here | CPU: original / here | peak: original / here | lines: original / here |
|---|--:|--:|--:|--:|
| EffectiveABC | 98 / 63 | 2164 / 1235 (1.75x) | 9.6 / 7.1 | 117428 / 105993 |
| ExtendedRiemannHypothesis | 320 / 121 | 4764 / 2527 (1.88x) | 13.6 / 9.1 | 199900 / 168606 |
| HeckeArtin | not measured | not measured | not measured | 199629 / 168297 |
| Schanuel | out of memory at 90 GiB / 162 | not finished / 4728 | over 90 / 10.8 | 1409441 / 293532 |
| EffectiveVojta | 407 / 126 | 6193 / 2491 (2.49x) | 18.8 / 8.3 | 298996 / 189712 |
| Beal | 391 / 277 | 4409 / 2415 (1.83x) | 15.6 / 14.4 | 176207 / 171226 |
| FermatLastTheorem | 370 / 276 | 4341 / 2425 (1.79x) | 15.8 / 13.9 | 176243 / 152064 |
| all six together | not buildable (Schanuel) / 522 | not buildable / 10206 | not buildable / 18.9 | 1717118 / 603916 |

The wall, CPU and peak columns were measured at commit f93fa57a and the lines at the landing
commit; the all-six row does not include HeckeArtin.

The whole upstream library is 211584 modules and about 37.8 million lines; this repository is
2860 modules and 602533 lines.

Measured on one machine with 32 logical CPUs and 123 GB of RAM. Original: openai/math on
Lean 4.34.1, commit `0a7d702ba` for the first four targets and `d8a83e95f` for Beal and
FermatLastTheorem. Here: Lean 4.36.0, times at commit f93fa57a (later commits change CPU within run-to-run noise), lines at the current commit. Each build here started only when no
other lean or lake process was running and the 1-minute load average was at most 4 (highest
at a start: 3.99; during the builds, which load the CPUs themselves, the mean was
14.8 and the highest 32.7). Means of 2 to 5 runs for the
original, 2 runs here.

## Building

```sh
lake exe cache get
lake build
```

`lake build OAI.NumberTheory.ABC.Effective.Main` builds the effective abc target alone.
