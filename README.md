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

## Building

```sh
lake exe cache get
lake build
```

`lake build OAI.NumberTheory.ABC.Effective.Main` builds the effective abc target alone.
