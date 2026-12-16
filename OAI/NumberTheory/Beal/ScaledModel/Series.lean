module
public import OAI.NumberTheory.Beal.ScaledModel
public import OAI.NumberTheory.Beal.Cone.PriceModel
public import OAI.NumberTheory.Beal.LocalModel
public import OAI.NumberTheory.Beal.ProbeCalculus.Series
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs

public section
noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel

variable {K : Type} [Field K] [NumberField K] {v : OAI.NumberTheory.Transcendence.Arith.FinPlace K} {κ : ℝ}

/-- Total series for the probe calculus in a zoom lab. -/
abbrev series (Z : ScaledModel v κ) : ProbeCalculus.Series Z.U :=
  ⟨fun j => (Z.lab j.1).toPriceAt.lab⟩

end OAI.NumberTheory.Beal.ScaledModel
