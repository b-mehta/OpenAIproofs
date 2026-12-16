module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Topology.Algebra.Valued.LocallyCompact


/-!
# Local fields: standard instances

Our valued fields are always normed fields (rank-one), avoiding ambiguity in the choice of
valuation. `integers` is the valuation subring of elements of norm at most one; in any
extension of normed fields the valuation rings are canonically algebras.

Conventions:

* **Open `OAI.NumberTheory.Transcendence.Arith.Local` to activate scoped instances**, e.g. automatic
  `IsScalarTower ℚ_[p] _ _`, `NontriviallyNormedField` and `ProperSpace` on intermediate
  fields (the latter for finite extensions), finite dimensionality over `ℚ_[p]` from
  `ProperSpace`.
* In `ℂ_[p]`, opening this namespace fixes Mathlib's diamond on `SMul ℚ`, taking
  the instance from the canonical `Algebra ℚ`. This is **not** defeq to the SMul instance
  from completion. Don't add a `UniformContinuousConstSMul ℚ (Qpbar p)` global instance
  (would enable a conflicting completion module). Also note Mathlib selects `Algebra ℤ`
  (resp. ℕ) on `ℂ_[p]` which agrees in SMul but not algebraMap by definitional equality
  with `Ring.toIntAlgebra` (resp. the analogous instance).
* Whenever a `ℤ_[p]`-algebra structure on a `ℚ_[p]`-algebra A is needed, prefer
  accepting `[Algebra ℤ_[p] A] [IsScalarTower ℤ_[p] ℚ_[p] A]`. This avoids some
  instance diamonds. These are automatic for `Qpbar p`, `ℂ_[p]` and intermediate
  fields. For `Algebra ℤ_[p] (integers A)` these extra instances on A aren't needed.
* For `Algebra` diamonds on intermediate fields, see also
  `attribute [local implicit_reducible] RingHom.codRestrict Rat.castHom`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IsLocalRing

/-- Ring of integers, determined just by the norm (no choice of valuation). -/
def integers (K : Type*) [NormedField K] [IsUltrametricDist K] : ValuationSubring K :=
  NormedField.valuation.valuationSubring

/-- Residue field. -/
abbrev res (K : Type*) [NormedField K] [IsUltrametricDist K] :=
  ResidueField (integers K)

variable (p : ℕ) [Fact p.Prime]

/-- Fixed algebraic closure of the p-adics. -/
abbrev Qpbar := PadicAlgCl p

/-! ### Field instances -/

section IntermediateField
variable {K L M : Type*} [Field K] [NormedField L]
  [Algebra K L] [NormedField M] [NormedAlgebra L M]
  (F : IntermediateField K L)

scoped instance : NormedAlgebra F M where
  norm_smul_le x y := norm_smul_le (x : L) y

end IntermediateField

-- Use the same algebra instance as `IntermediateField.algebra'`, rather than going
-- through `SubalgebraClass`, to limit instance diamonds.
scoped instance {k K L : Type*} [NormedField k] [Field K] [NormedField L] [Algebra K L]
    [SMul k K] [NormedAlgebra k L] [IsScalarTower k K L]
    (F : IntermediateField K L) : NormedAlgebra k F where
  norm_smul_le x y := norm_smul_le x (y : L)

section IntermediateField
variable {K L : Type*} [NontriviallyNormedField K] [NormedField L] [NormedAlgebra K L]
  (F : IntermediateField K L)

scoped instance : NontriviallyNormedField F where
  non_trivial := by
    obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm K
    exact ⟨algebraMap K F x, by rwa [norm_algebraMap']⟩

scoped instance [ProperSpace K] [FiniteDimensional K F] : ProperSpace F :=
  FiniteDimensional.proper K F

end IntermediateField

section Padic

variable (K L M : Type*) [NormedField K] [NormedField L] [NormedField M]
  [NormedAlgebra ℚ_[p] K] [NormedAlgebra ℚ_[p] L] [NormedAlgebra ℚ_[p] M]

theorem norm_p : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', Padic.norm_p]

theorem norm_p_lt_one : ‖(p : K)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
  exact Padic.norm_p_lt_one

end Padic

/-! ### Intermediate fields

To enable an inclusion of intermediate fields as a typeclass instance use
`letI := inclusionAlgebra h`. In the p-adic setting the tower over `ℚ_[p]` is automatic.
-/

section Inclusion

variable {k L : Type*} [Field k] [NormedField L] [Algebra k L]
  {E F : IntermediateField k L}

/-- Normed algebra structure from inclusion. -/
abbrev inclusionAlgebra (h : E ≤ F) : NormedAlgebra E F :=
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  { norm_smul_le := fun x y => (norm_mul (x : L) (y : L)).le }

end Inclusion

variable {K L M : Type*} [NormedField K] [IsUltrametricDist K] [NormedField L]
  [IsUltrametricDist L] [NormedField M] [IsUltrametricDist M]

/-! ### The valuation ring and its topology -/

@[simp] theorem mem_integers {x : K} : x ∈ integers K ↔ ‖x‖ ≤ 1 := Iff.rfl

theorem norm_le_one (x : integers K) : ‖x‖ ≤ 1 := x.prop

theorem norm_coe_le_one (x : integers K) : ‖(x : K)‖ ≤ 1 := x.prop

theorem valuation_integers : Valuation.Integers (R := K) NormedField.valuation (integers K) :=
  Valuation.integer.integers _

theorem dvd_iff_norm_le {x y : integers K} : x ∣ y ↔ ‖y‖ ≤ ‖x‖ :=
  valuation_integers.dvd_iff_le

theorem mem_span_iff_norm_le {x y : integers K} : x ∈ Ideal.span {y} ↔ ‖x‖ ≤ ‖y‖ := by
  rw [Ideal.mem_span_singleton, dvd_iff_norm_le]

theorem isUnit_iff_norm {x : integers K} : IsUnit x ↔ ‖x‖ = 1 :=
  valuation_integers.isUnit_iff_valuation_eq_one.trans NNReal.coe_inj.symm

-- Prioritize over `Valued.integer.norm_coe_unit`, costly to try.
@[scoped simp high]
theorem norm_coe_unit (x : (integers K)ˣ) : ‖((x : integers K) : K)‖ = 1 :=
  isUnit_iff_norm.mp x.isUnit

theorem mem_maximalIdeal_iff_norm {x : integers K} :
    x ∈ maximalIdeal (integers K) ↔ ‖x‖ < 1 :=
  (not_congr isUnit_iff_norm).trans ⟨lt_of_le_of_ne (norm_le_one x), ne_of_lt⟩

theorem residue_eq_zero_iff_norm {x : integers K} :
    residue (integers K) x = 0 ↔ ‖x‖ < 1 :=
  (IsLocalRing.residue_eq_zero_iff _).trans mem_maximalIdeal_iff_norm

theorem residue_eq_iff_norm {x y : integers K} :
    residue (integers K) x = residue (integers K) y ↔ ‖x - y‖ < 1 := by
  rw [← residue_eq_zero_iff_norm, map_sub, sub_eq_zero]

variable (K) in
theorem coe_integers : (integers K : Set K) = Metric.closedBall 0 1 := by
  ext; simp

variable (K) in
theorem isOpen_integers : IsOpen (integers K : Set K) := by
  rw [coe_integers]
  exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero

variable (K) in
theorem isClosed_integers : IsClosed (integers K : Set K) := by
  rw [coe_integers]
  exact Metric.isClosed_closedBall

instance [CompleteSpace K] : CompleteSpace (integers K) :=
  letI := isClosed_integers K
  IsClosed.completeSpace_coe

instance [ProperSpace K] : CompactSpace (integers K) :=
  isCompact_iff_compactSpace.mp (show IsCompact (integers K : Set K) from by
    rw [coe_integers]
    exact isCompact_closedBall ..)

section Proper

open scoped NormedField

variable (F : Type*) [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F]

private theorem proper_arithmetic :
    IsDiscreteValuationRing (integers F) ∧ Finite (res F) := by
  let : Valuation.RankOne (Valued.v (R := F)) :=
    inferInstanceAs (Valuation.RankOne (NormedField.valuation (K := F)))
  exact ((Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField
      (K := F)).mp (inferInstanceAs (CompactSpace (integers F)))).2

instance : Finite (res F) := (proper_arithmetic F).2

end Proper

/-! ### Algebras on valuation rings -/

section Algebras
variable [NormedAlgebra K L]

theorem algebraMap_mem_integers {x : K} :
    algebraMap K L x ∈ integers L ↔ x ∈ integers K := by
  rw [mem_integers, mem_integers, norm_algebraMap']

instance algebraIntegers : Algebra (integers K) (integers L) where
  smul x y := ⟨x.val • y.val, by
    rw [Algebra.smul_def]
    exact mul_mem (algebraMap_mem_integers.mpr x.prop) y.prop⟩
  algebraMap :=
    { toFun := fun x => ⟨algebraMap K L x, algebraMap_mem_integers.mpr x.prop⟩
      map_zero' := Subtype.ext <| map_zero (algebraMap K L)
      map_one' := Subtype.ext <| map_one (algebraMap K L)
      map_add' x y := Subtype.ext <| map_add (algebraMap K L) x.val y.val
      map_mul' x y := Subtype.ext <| map_mul (algebraMap K L) x.val y.val }
  commutes' _ _ := mul_comm ..
  smul_def' x y := Subtype.ext <| Algebra.smul_def (x : K) (y : L)

theorem norm_algebraMap_integers (x : integers K) :
    ‖algebraMap (integers K) (integers L) x‖ = ‖x‖ := norm_algebraMap' L (x : K)

instance : IsLocalHom (algebraMap (integers K) (integers L)) :=
  ⟨fun _ h => isUnit_iff_norm.mpr
    ((norm_algebraMap_integers _).symm.trans (isUnit_iff_norm.mp h))⟩

variable [NormedAlgebra K M] [NormedAlgebra L M] [IsScalarTower K L M]

instance : IsScalarTower (integers K) (integers L) (integers M) :=
  IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply K L M (x : K))

end Algebras

/-! ### The p-adic integers -/

section Padic

variable [NormedAlgebra ℚ_[p] K]

/-- Identification of `ℤ_[p]` with `integers ℚ_[p]`.
They are definitionally equal, though not at instances transparency. -/
def equivZp : ℤ_[p] ≃+* integers ℚ_[p] :=
  RingEquiv.refl ℤ_[p]

instance : Algebra ℤ_[p] (integers K) :=
  Algebra.compHom (integers K) (equivZp p).toRingHom

variable [NormedAlgebra ℚ_[p] L] [NormedAlgebra K L]

/-- Residue field of `ℚ_[p]`. -/
def resQpEquiv : res ℚ_[p] ≃+* ZMod p :=
  (ResidueField.mapEquiv (equivZp p).symm).trans PadicInt.residueField

@[simp]
theorem card_res_qp : Nat.card (res ℚ_[p]) = p := by
  rw [Nat.card_congr (resQpEquiv p).toEquiv, Nat.card_eq_fintype_card, ZMod.card]

variable (K) in
theorem norm_p_integers : ‖(p : integers K)‖ = (p : ℝ)⁻¹ := norm_p p K

variable (K) in
theorem norm_p_integers_lt_one : ‖(p : integers K)‖ < 1 := norm_p_lt_one p K

variable (K) in
theorem p_mem_maximalIdeal : (p : integers K) ∈ maximalIdeal (integers K) :=
  mem_maximalIdeal_iff_norm.mpr (norm_p_integers_lt_one p K)

variable (K) in
theorem charP_res : CharP (res K) p := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime),
    ← map_natCast (residue (integers K)), residue_eq_zero_iff]
  exact p_mem_maximalIdeal p K

end Padic

/-! ### Functoriality -/

/-- Restriction of isometric embeddings to rings of integers. -/
def mapInt (f : K →+* L) (hf : Isometry f) : integers K →+* integers L :=
  (f.comp (algebraMap (integers K) K)).codRestrict _ fun x =>
    (hf.norm_map_of_map_zero (map_zero f) (x : K)).le.trans (norm_coe_le_one x)

instance (f : K →+* L) (hf : Isometry f) : IsLocalHom (mapInt f hf) := by
  refine ⟨fun x hx => isUnit_iff_norm.mpr ?_⟩
  exact (hf.norm_map_of_map_zero (map_zero f) (x : K)).symm.trans (isUnit_iff_norm.mp hx)

/-- Induced map on residue fields. Use this rather than `algebraMap` to minimize
instance diamonds, especially if specializing to trivial extensions. -/
def mapRes (f : K →+* L) (hf : Isometry f) : res K →+* res L :=
  ResidueField.map (mapInt f hf)

end OAI.NumberTheory.Transcendence.Arith.Local
