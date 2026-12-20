module

public import OAI.NumberTheory.Beal.Klein.SieveBoxes
public import OAI.NumberTheory.Beal.Klein.Definitions
public import OAI.NumberTheory.Beal.Klein.Params

/-! Verification by kernel reduction, task by task. -/

namespace OAI.NumberTheory.Beal.Klein.Sieve.Boxes

public theorem verified : Run := by
  repeat' apply And.intro
  all_goals
    first
    | apply True.intro
    | decide +kernel

end OAI.NumberTheory.Beal.Klein.Sieve.Boxes
