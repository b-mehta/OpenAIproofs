module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace OAI.NumberTheory.ABC

/-- The product of the distinct prime divisors. Only positive arguments
are used in the classical abc conjecture. -/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

end OAI.NumberTheory.ABC
