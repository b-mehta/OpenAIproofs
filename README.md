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
3074 Lean modules, carved out of the 211584 in the upstream library, and every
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
| EffectiveABC | 98 / 64 | 2164 / 1226 (1.77x) | 9.6 / 7.8 | 117428 / 107862 |
| ExtendedRiemannHypothesis | 320 / 130 | 4764 / 2501 (1.90x) | 13.6 / 9.3 | 199900 / 171288 |
| Schanuel | out of memory at 90 GiB / 168 | not finished / 4545 | over 90 / 11.6 | 1409441 / 349031 |
| EffectiveVojta | 407 / 136 | 6193 / 2402 (2.58x) | 18.8 / 8.5 | 298996 / 196946 |
| Beal | 391 / 273 | 4409 / 2617 (1.68x) | 15.6 / 13.7 | 176207 / 173816 |
| FermatLastTheorem | 370 / 275 | 4341 / 2618 (1.66x) | 15.8 / 13.5 | 176243 / 173852 |
| all six together | not buildable (Schanuel) / 519 | not buildable / 10211 | not buildable / 18.8 | 1717118 / 663913 |

The whole upstream library is 211584 modules and about 37.8 million lines; this repository is
3074 modules and 662530 lines.

Measured on one machine with 32 logical CPUs and 123 GB of RAM. Original: openai/math on
Lean 4.34.1, commit `0a7d702ba` for the first four targets and `d8a83e95f` for Beal and
FermatLastTheorem. Here: Lean 4.36.0, times at commit 29d49251 (later commits change CPU by under 1.2%), lines at the current commit. Each build here started only when no
other lean or lake process was running and the 1-minute load average was at most 4 (highest
at a start: 3.96; during the builds, which load the CPUs themselves, the mean was
15.0 and the highest 32.7). Means of 2 to 5 runs for the
original, 2 runs here.

## Building

```sh
lake exe cache get
lake build
```

`lake build OAI.NumberTheory.ABC.Effective.Main` builds the effective abc target alone.
