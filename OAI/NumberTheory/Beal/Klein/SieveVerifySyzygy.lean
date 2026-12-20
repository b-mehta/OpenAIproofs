module

public import OAI.NumberTheory.Beal.Klein.SieveSyzygy

/-! Verification by kernel reduction, task by task. -/

namespace OAI.NumberTheory.Beal.Klein.Sieve.Syzygy

public theorem verified : Run := by
  repeat' apply And.intro
  all_goals
    first
    | apply True.intro
    | decide +kernel

end OAI.NumberTheory.Beal.Klein.Sieve.Syzygy
