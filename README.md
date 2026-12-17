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
3984 Lean modules, carved out of the 211584 in the upstream library, and every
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
| EffectiveABC | 98 / 89 | 2164 / 1524 (1.42x) | 9.6 / 7.6 | 117428 / 107825 |
| ExtendedRiemannHypothesis | 320 / 156 | 4764 / 3184 (1.50x) | 13.6 / 9.9 | 199900 / 170753 |
| Schanuel | out of memory at 90 GiB / 212 | not finished / 5885 | over 90 / 11.3 | 1409441 / 347749 |
| EffectiveVojta | 407 / 131 | 6193 / 3186 (1.94x) | 18.8 / 8.9 | 298996 / 196310 |
| Beal | 391 / 295 | 4409 / 3184 (1.38x) | 15.6 / 14.1 | 176207 / 174314 |
| FermatLastTheorem | 370 / 301 | 4341 / 3182 (1.36x) | 15.8 / 13.7 | 176243 / 174350 |
| all six together | not buildable (Schanuel) / 634 | not buildable / 12914 | not buildable / 20.4 | 1717118 / 663075 |

The whole upstream library is 211584 modules and about 37.8 million lines; this repository is
3984 modules and 661692 lines.

Measured on one machine with 32 logical CPUs and 123 GB of RAM. Original: openai/math on
Lean 4.34.1, commit `0a7d702ba` for the first four targets and `d8a83e95f` for Beal and
FermatLastTheorem. Here: Lean 4.36.0, times measured at `7c29c9e8`, lines counted at the
current commit. The machine was shared during the runs here, which inflates their wall times;
CPU time and peak memory are the steadier comparison. Means of 2 to 5 runs.

## Building

```sh
lake exe cache get
lake build
```

`lake build OAI.NumberTheory.ABC.Effective.Main` builds the effective abc target alone.
