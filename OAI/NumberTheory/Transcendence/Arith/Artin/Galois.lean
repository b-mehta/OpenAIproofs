module

public import OAI.NumberTheory.Transcendence.Arith.Artin.Defs
public import OAI.NumberTheory.Transcendence.Arith.CFT.Char
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import OAI.NumberTheory.Transcendence.Arith.Local.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation NumberField Arith

variable {k : Type} [Field k] {K L : IntermediateField ℚ ℂ}

theorem isOpenMap_inclusion_GK [NumberField L] (h : K ≤ L) :
    IsOpenMap (Subgroup.inclusion (GK_antitone h)) :=
  (isOpen_GK L).isOpenMap_subtype_val.subtype_mk _

namespace Artin

variable (A : Artin k (GK K))

/-- Restriction to larger field. -/
@[implicit_reducible] def res (h : K ≤ L) : Artin k (GK L) :=
  A.comp (Subgroup.inclusion (GK_antitone h)) (continuous_subtype_val.subtype_mk _)

variable [NumberField K]

/-- Induction to smaller field. -/
@[implicit_reducible] def ind (h : L ≤ K) : Artin k (GK L) :=
  A.coind (Subgroup.inclusion (GK_antitone h)) (isOpenMap_inclusion_GK h)

end Artin

namespace Arith.CFT.Char

variable {G : Type} [Group G] [TopologicalSpace G] (χ : CFT.Char G)

/-- Corresponding one-dimensional representation. -/
@[implicit_reducible] def toArtin : Artin qbar G where
  V := qbar
  ρ := (algebraMap qbar (Module.End qbar qbar)).toMonoidHom.comp χ.toMonoidHom
  isOpen_ker := by
    convert χ.isOpen_ker using 1
    ext
    simp

@[simp] theorem toArtin_dim : χ.toArtin.dim = 1 :=
  Module.finrank_self _

@[simp] theorem toArtin_ker : χ.toArtin.ρ.ker = χ.ker := by
  ext g
  change algebraMap qbar (Module.End qbar (↥qbar)) (χ g) = 1 ↔ χ g = 1
  simp

@[simp] theorem toArtin_character : χ.toArtin.character = χ := by
  funext g
  change LinearMap.trace qbar (↥qbar) (χ g • 1) = _
  simp

end Arith.CFT.Char

end OAI.NumberTheory.Transcendence
