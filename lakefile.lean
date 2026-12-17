import Lake

open Lake DSL

package OAI where
  version := v!"0.1.0"
  leanOptions := #[⟨`autoImplicit, false⟩]
  moreLeanArgs := #["-DElab.async=false", "-Dlinter.all=false"]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

@[default_target] lean_lib OAI where
  globs := #[`OAI.+]

lean_lib ComparatorChallenges where
  globs := #[`ComparatorChallenges.+]
