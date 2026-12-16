module

public import OAI.NumberTheory.Transcendence.Arith.CFT.Spec
public import OAI.NumberTheory.Transcendence.Arith.CFT.GalLocalLemmas

/-!
# Matching local values

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Arith.CFT.Match

open Local NumberField

variable [Reciprocity]
  {K : IntermediateField ℚ ℂ} [NumberField K]
  {χ : GalChar K} {ψ : Hecke K} (h : Match χ ψ)
include h

lemma isUnramified_iff (v : FinPlace K) : χ.IsUnramified v ↔ ψ.Unramified v := by
  rw [← finPlace_pointAt v, h.unramified_iff, χ.isUnramified_finPlace]
  refine ⟨fun le g hg => le ⟨_,hg,rfl⟩, ?_⟩
  rintro hh _ ⟨g,hg,rfl⟩
  exact hh g hg

lemma euler_eq_atPrime (v : FinPlace K) : ψ.euler v = χ.atPrime v := by
  classical
  rw [Char.atPrime, if_congr (h.isUnramified_iff v) rfl rfl]
  split
  · next hv =>
    have hv' : ψ.Unramified (finPlace K (pointAt v)) := by simpa
    simpa using h.euler _ hv' (arithFrobAt_spec K (pointAt v))
  · exact ite_eq_right (by assumption)

end Arith.CFT.Match

end OAI.NumberTheory.Transcendence
