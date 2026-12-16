module

public import OAI.NumberTheory.Transcendence.Exponential.LogScaled
public import OAI.NumberTheory.Transcendence.Exponential.Headline
import OAI.NumberTheory.Transcendence.Arith.Scale.Quotient
import OAI.NumberTheory.Transcendence.Fields.Core

/-! Ordinary independence from scaled independence. -/

public section

namespace OAI.NumberTheory.Transcendence.Exponential

open Arith


open IntermediateField

theorem LogAI.assemblyStep.{u} (h : LogAIScaled.{u}) : LogAI.{u} := by
  intro ι ℓ hℓ li
  obtain ⟨σ⟩ := (inferInstance : Nonempty Scale)
  exact (ai_bot.mp ((h ι ℓ hℓ li σ).mono_base bot_le)).of_comp σ.ι

end OAI.NumberTheory.Transcendence.Exponential
