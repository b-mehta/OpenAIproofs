module

public import OAI.NumberTheory.Transcendence.Arith.Artin.Line
public import OAI.NumberTheory.Transcendence.Arith.Relative
import Mathlib.RingTheory.Flat.Basic
public import OAI.NumberTheory.Transcendence.Arith.Artin.CoindCharacter
public import OAI.NumberTheory.Transcendence.Arith.Artin.Decompose

/-!
# Galois induction and parity

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Arith NumberField

variable {K L F : IntermediateField ℚ ℂ}

abbrev inclusion_GK (h : K ≤ L) :=
  Subgroup.inclusion (GK_antitone h)

theorem injective_inclusion_GK (h : K ≤ L) : Function.Injective (inclusion_GK h) :=
  Subgroup.inclusion_injective _

theorem continuous_inclusion_GK (h : K ≤ L) : Continuous (inclusion_GK h) :=
  continuous_subtype_val.subtype_mk _

theorem range_inclusion_GK (h : K ≤ L) : (inclusion_GK h).range = GKrel K L := by
  ext g; exact ⟨fun ⟨t,e⟩ => e ▸ t.prop, fun hg => ⟨⟨g,hg⟩,rfl⟩⟩

theorem Arith.CFT.GalChar.toArtin_baseChange (χ : CFT.GalChar K) (h : K ≤ L) :
    (χ.baseChange h).toArtin = χ.toArtin.res h := rfl

namespace Artin

variable {k : Type} [Field k]

section Ind

variable [NumberField L] (A A' : Artin k (GK L)) (B : Artin k (GK K)) (h : K ≤ L)

theorem dim_ind [NumberField K] : letI := incAlg h
    (A.ind h).dim = Module.finrank K L * A.dim := by
  let := incAlg h
  rw [ind, dim_coind _ _ _ (injective_inclusion_GK h), range_inclusion_GK, index_GKrel h]

abbrev homFromInd : (A.ind h).Hom B ≃ₗ[k] A.Hom (B.res h) :=
  A.homFromCoind B _ (isOpenMap_inclusion_GK h) (continuous_inclusion_GK h) (injective_inclusion_GK h)

abbrev homToInd : B.Hom (A.ind h) ≃ₗ[k] (B.res h).Hom A :=
  A.homToCoind B _ (isOpenMap_inclusion_GK h) (continuous_inclusion_GK h)

theorem pair_ind_right : B.pair (A.ind h) = (B.res h).pair A :=
  (A.homToInd B h).finrank_eq

theorem character_ind_eq :
    (A.ind h).character = induce _ (isOpenMap_inclusion_GK h) A.character :=
  character_coind_eq _ _ _ (injective_inclusion_GK h)


variable {A A'} in
theorem character_ind_congr (e : A.character = A'.character) :
    (A.ind h).character = (A'.ind h).character := by
  rw [character_ind_eq, character_ind_eq, e]

variable [CharZero k]

theorem character_ind_refl : (A.ind le_rfl).character = A.character :=
  character_coind_id A

theorem character_tensor_ind :
    ((A.tensor (B.res h)).ind h).character = ((A.ind h).tensor B).character :=
  character_tensor_coind _ _ _ _ (continuous_inclusion_GK h)


end Ind

/-- If a character extends the full number of ways, induction is their sum. -/
theorem character_ind_sum
    [NumberField K] [NumberField L] (h : K ≤ L)
    {ι : Type} [Fintype ι] (χ : ι → CFT.GalChar K) (θ : CFT.GalChar L)
    (hχ : ∀ i, (χ i).baseChange h = θ)
    (hi : Function.Injective χ)
    (hd : letI := incAlg h; Fintype.card ι = Module.finrank K L) :
    (θ.toArtin.ind h).character = ∑ i, (χ i : GK K → qbar) := by
  let := incAlg h
  rw [character_eq_sum_nsmul_of_le _ (fun i => (χ i).toArtin)
    (fun i => (χ i).toArtin_irred) _ (fun _ => 1)]
  · simp
  · intro i
    rw [pair_ind_right, ← CFT.GalChar.toArtin_baseChange, hχ, θ.toArtin_irred.pair_self]
  · rw [dim_ind]
    simp [hd]
  · exact fun i j he => hi ((CFT.Char.character_toArtin_inj ..).mp he)

end Artin

end OAI.NumberTheory.Transcendence
