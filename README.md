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
| EffectiveABC | 98 / 62 | 2164 / 1193 (1.81x) | 9.6 / 7.2 | 117428 / 105993 |
| ExtendedRiemannHypothesis | 320 / 120 | 4764 / 2479 (1.92x) | 13.6 / 8.8 | 199900 / 168606 |
| HeckeArtin | 287 / 116 | 4756 / 2474 (1.92x) | 13.2 / 9.3 | 199629 / 168297 |
| Schanuel | out of memory at 90 GiB / 144 | not finished / 3713 | over 90 / 10.6 | 1409441 / 293532 |
| EffectiveVojta | 407 / 119 | 6193 / 2394 (2.59x) | 18.8 / 8.4 | 298996 / 189712 |
| Beal | 391 / 273 | 4409 / 2392 (1.84x) | 15.6 / 14.0 | 176207 / 171226 |
| FermatLastTheorem | 370 / 248 | 4341 / 1928 (2.25x) | 15.8 / 9.2 | 176243 / 152064 |
| all six together | not buildable (Schanuel) / 486 | not buildable / 9110 | not buildable / 17.8 | 1717118 / 603916 |

All the "here" columns were measured at commit 7ea851f8; the all-six row does not include
HeckeArtin.

The whole upstream library is 211584 modules and about 37.8 million lines; this repository is
2860 modules and 602533 lines.

Measured on one machine with 32 logical CPUs and 123 GB of RAM. Original: openai/math on
Lean 4.34.1, commit `0a7d702ba` for EffectiveABC, ExtendedRiemannHypothesis, HeckeArtin,
Schanuel and EffectiveVojta, and `d8a83e95f` for Beal and FermatLastTheorem (HeckeArtin's
original was measured at `0a7d702ba` on a dedicated m7i.8xlarge, 2 runs). Here: Lean 4.36.0, on a dedicated machine of the same instance type (m7i.8xlarge) running
nothing else, the builds one after another. Means of 2 to 5 runs for the original, 2 runs
here (the two runs of each target differ by at most 1.3% in CPU).

## Building

```sh
lake exe cache get
lake build
```

`lake build OAI.NumberTheory.ABC.Effective.Main` builds the effective abc target alone.
