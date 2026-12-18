module

public import OAI.NumberTheory.Transcendence.Arith.Artin.Line
public import OAI.NumberTheory.Transcendence.Arith.Relative
import Mathlib.RingTheory.Flat.Basic
public import OAI.NumberTheory.Transcendence.Arith.Artin.Open
public import OAI.NumberTheory.Transcendence.Arith.Artin.Decompose
public import OAI.NumberTheory.Transcendence.Arith.Artin.Character
import Mathlib.LinearAlgebra.TensorProduct.Basis
public import OAI.NumberTheory.Transcendence.Arith.Artin.Euler
public import OAI.NumberTheory.Transcendence.Arith.Local.PointedFrob

section
-- merged from OAI.NumberTheory.Transcendence.Arith.Artin.GaloisAPI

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
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Arith.Artin.HomBaseChange

/-!
# Equivariant Hom and extension of scalars

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)
variable [IsTopologicalGroup G]
  (L : Type) [Field L] [Algebra k L]

open scoped TensorProduct

def tensorHomLinear :
    L ⊗[k] (A.Hom B) →ₗ[L] L ⊗[k] A.V →ₗ[L] L ⊗[k] B.V :=
  LinearMap.liftBaseChange L (LinearMap.baseChangeHom k L A.V B.V ∘ₗ
    IntertwiningMap.toLinearMapl A.ρ B.ρ)

omit [IsTopologicalGroup G] in
@[simp] lemma tensorHomLinear_tmul (c : L) (f : A.Hom B) :
    A.tensorHomLinear B L (c ⊗ₜ f) = c • f.toLinearMap.baseChange L := by
  rw [tensorHomLinear, LinearMap.liftBaseChange_tmul]
  rfl

def tensorHom : L ⊗[k] (A.Hom B) →ₗ[L] (A.baseChange L).Hom (B.baseChange L) where
  toFun x := ⟨A.tensorHomLinear B L x, by
    intro g
    induction x with
    | add x y ih ih' =>
      rw [map_add, LinearMap.add_comp, ih, ih', LinearMap.comp_add]
    | tmul c f =>
      rw [tensorHomLinear_tmul, baseChange_ρ, baseChange_ρ,
        LinearMap.smul_comp, LinearMap.comp_smul,
        ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, f.isIntertwining']⟩
  map_add' x y := IntertwiningMap.ext ((A.tensorHomLinear B L).map_add x y)
  map_smul' c x := IntertwiningMap.ext ((A.tensorHomLinear B L).map_smul c x)

section
open TensorProduct
variable {ι : Type} [DecidableEq ι] (b : Module.Basis ι k L)

private theorem tensorHom_coeff (x : L ⊗[k] A.Hom B) (i : ι) (v : A.V) :
    equivFinsuppOfBasisLeft b (A.tensorHom B L x (1 ⊗ₜ[k] v)) i =
      (equivFinsuppOfBasisLeft b x i) v := by
  change equivFinsuppOfBasisLeft b (A.tensorHomLinear B L x (1 ⊗ₜ v)) i = _
  induction x with
  | add x y ih ih' => simp [ih, ih']
  | tmul c f =>
    rw [tensorHomLinear_tmul, LinearMap.smul_apply, LinearMap.baseChange_tmul,
      smul_tmul', smul_eq_mul, mul_one,
      equivFinsuppOfBasisLeft_apply_tmul_apply, equivFinsuppOfBasisLeft_apply_tmul_apply]
    rfl

private theorem coeff_rho (g : G) (x : L ⊗[k] B.V) (i : ι) :
    equivFinsuppOfBasisLeft b ((B.baseChange L).ρ g x) i =
      B.ρ g (equivFinsuppOfBasisLeft b x i) := by
  induction x with
  | add x y ih ih' => simp [ih, ih']
  | tmul c v =>
    rw [baseChange_ρ, LinearMap.baseChange_tmul, equivFinsuppOfBasisLeft_apply_tmul_apply,
      equivFinsuppOfBasisLeft_apply_tmul_apply, map_smul]

include b in
private theorem lift_coeff (F : (A.baseChange L).Hom (B.baseChange L)) :
    ∃ y : ι →₀ (A.Hom B), ∀ i v, y i v = equivFinsuppOfBasisLeft b (F (1 ⊗ₜ v)) i := by
  let F' : L ⊗[k] A.V →ₗ[L] L ⊗[k] B.V := F.toLinearMap
  let u : A.V →ₗ[k] ι →₀ B.V :=
    (equivFinsuppOfBasisLeft b).toLinearMap ∘ₗ F'.restrictScalars k ∘ₗ
      TensorProduct.mk k L A.V 1
  let y (i : ι) : A.Hom B :=
    ⟨Finsupp.lapply i ∘ₗ u, fun g => LinearMap.ext fun v => by
      change equivFinsuppOfBasisLeft b (F (1 ⊗ₜ A.ρ g v)) i = _
      have : (1 : L) ⊗ₜ[k] A.ρ g v = (A.baseChange L).ρ g (1 ⊗ₜ v) := by
        rw [baseChange_ρ, LinearMap.baseChange_tmul]
      rw [this, F.isIntertwining, coeff_rho]
      rfl⟩
  refine ⟨Finsupp.ofSupportFinite y ?_, fun _ _ => rfl⟩
  let a := Module.finBasis k A.V
  refine Set.Finite.subset (Set.finite_iUnion (fun j => (u (a j)).support.finite_toSet)) ?_
  intro i hi
  by_contra h
  refine hi (IntertwiningMap.ext (a.ext fun j => ?_))
  exact Finsupp.notMem_support_iff.mp (fun h' => h (Set.mem_iUnion.mpr ⟨j,h'⟩))


theorem tensorHom_bijective : Function.Bijective (A.tensorHom B L) := by
  classical
  let b := Module.Free.chooseBasis k L
  constructor
  · intro x y h
    refine (equivFinsuppOfBasisLeft b).injective (Finsupp.ext fun i => DFunLike.ext _ _ fun v => ?_)
    rw [← tensorHom_coeff, ← tensorHom_coeff, h]
  intro F
  obtain ⟨y,hy⟩ := lift_coeff A B L b F
  obtain ⟨x,rfl⟩ := (equivFinsuppOfBasisLeft b).surjective y
  refine ⟨x, DFunLike.ext _ _ fun v => ?_⟩
  change L ⊗[k] A.V at v
  induction v with
  | add v w ih ih' => rw [map_add, map_add, ih, ih']
  | tmul c v =>
    rw [show c ⊗ₜ[k] v = c • ((1 : L) ⊗ₜ[k] v) by simp [smul_tmul'], map_smul, map_smul]
    congr 1
    refine (equivFinsuppOfBasisLeft b).injective (Finsupp.ext fun i => ?_)
    rw [tensorHom_coeff, hy]

end

/-- Equivariant Hom commutes with extension of scalars. -/
def baseChangeHomEquiv :
    L ⊗[k] (A.Hom B) ≃ₗ[L] (A.baseChange L).Hom (B.baseChange L) :=
  LinearEquiv.ofBijective _ (A.tensorHom_bijective B L)

@[simp] theorem pair_baseChange : (A.baseChange L).pair (B.baseChange L) = A.pair B :=
  (A.baseChangeHomEquiv B L).finrank_eq.symm.trans Module.finrank_baseChange

end Artin

end OAI.NumberTheory.Transcendence
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Arith.Artin.Scalars

/-!
# Artin representations and extension of scalars

Between algebraically closed characteristic-zero fields, bijection on
irreducibles. In fact we don't need algebraic closedness on the target.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

variable [IsTopologicalGroup G] (L : Type) [Field L] [Algebra k L]

@[simp] theorem character_baseChange_eq :
    (A.baseChange L).character = (B.baseChange L).character ↔
      A.character = B.character := by
  simp only [funext_iff, character_baseChange, (algebraMap k L).injective.eq_iff]

theorem character_perm_baseChange [CompactSpace G]
    {H : Subgroup G} (ho : IsOpen (H : Set G)) :
    ((perm k ho).baseChange L).character = (perm L ho).character := by
  ext
  rw [character_baseChange,character_perm,character_perm,map_natCast]

variable [CompactSpace G] [CharZero L]

@[simp] theorem invariants_baseChange :
    Module.finrank L (A.baseChange L).ρ.invariants = Module.finrank k A.ρ.invariants := by
  rw [← pair_triv, ← pair_triv, ← pair_baseChange _ A L]
  exact pair_congr_left _ (by ext; simp)


omit [CompactSpace G] [CharZero L] in
variable (k G) in
theorem isAdditive_baseChange :
    IsAdditive (fun A : Artin k G => (A.baseChange L).character) where
  base := by ext; simp
  congr e := (character_baseChange_eq ..).mpr e
  prod _ _ := by ext; simp

omit [CompactSpace G] [CharZero L] in
variable (k) {L} in
@[to_additive (dont_translate := k L G)]
theorem IsMultiplicative.compBaseChange {M : Type*} [CommMonoid M]
    {p : Artin L G → M} (h : IsMultiplicative p) :
    IsMultiplicative (fun A : Artin k G => p (A.baseChange L)) where
  base := by
    rw [← h.base]
    exact h.congr ((isAdditive_baseChange k G L).base.trans character_null.symm)
  congr e := h.congr ((character_baseChange_eq ..).mpr e)
  prod A B := by
    rw [← h.prod]
    apply h.congr
    rw [character_prod]
    exact (isAdditive_baseChange k G L).prod A B

variable [IsAlgClosed k]

variable {A} in
theorem Irred.baseChange (ha : A.Irred) : (A.baseChange L).Irred :=
  irred_of_pair_self _ ((pair_baseChange ..).trans ha.pair_self)

/-- Scalar extension on irreducibles. -/
def Irr.baseChange (i : Irr k G) : Irr L G :=
  .ofRep _ (i.irred.baseChange L)

@[simp] theorem mult_baseChange (i : Irr k G) :
    (A.baseChange L).mult (i.baseChange L) = A.mult i :=
  (mult_ofRep _ _ (i.irred.baseChange L)).trans (pair_baseChange ..)

variable [CharZero k]

/-- No new constituents in a scalar extension. -/
theorem constituents_baseChange [DecidableEq (Irr L G)] :
    (A.baseChange L).constituents = A.constituents.image (Irr.baseChange L) := by
  ext j
  rw [Finset.mem_image]
  constructor
  · intro h
    rw [mem_constituents] at h
    by_contra! hn
    have add := (isAdditive_mult j).compBaseChange k
    refine h.ne' ((add.decomp A A.constituents le_rfl).trans ?_)
    apply Finset.sum_eq_zero
    intro i hi
    have e : (i.rep.baseChange L).mult j = 0 := by
      refine Nat.eq_zero_of_not_pos fun hp => hn i hi ?_
      exact Irr.ext (((i.irred.baseChange L).mult_pos_iff j).mp hp).symm
    rw [e,smul_zero]
  · rintro ⟨i,hi,rfl⟩
    simpa using hi

/-- Surjectivity follows by considering permuted cosets of a kernel. -/
theorem Irr.baseChange_surjective :
    Function.Surjective (Irr.baseChange L : Irr k G → Irr L G) := by
  classical
  intro j
  have h := (mem_constituents_perm j.rep.isOpen_ker j).mpr le_rfl

  rw [← constituents_congr (character_perm_baseChange (k := k) L j.rep.isOpen_ker),
    constituents_baseChange, Finset.mem_image] at h
  exact ⟨_,h.choose_spec.2⟩

end Artin

end OAI.NumberTheory.Transcendence
end
end

end

/-!
# Gross ranks

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

section
variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

theorem rho_bijective (g : G) : Function.Bijective (A.ρ g) :=
  (Module.End.isUnit_iff _).mp ((Group.isUnit g).map A.ρ)

theorem map_invariants_conj (σ : G) {H J : Subgroup G}
    (h : ∀ g, g ∈ H ↔ MulAut.conj σ g ∈ J) :
    (A.invariants H).map (A.ρ σ) = A.invariants J := by
  have hb := A.rho_bijective σ
  ext y
  obtain ⟨x,rfl⟩ := hb.surjective y
  simp only [Submodule.mem_map, hb.injective.eq_iff, exists_eq_right, mem_invariants]
  symm
  rw [(MulAut.conj σ).surjective.forall]
  exact forall_congr' fun g => by
    rw [← h, ← rho_mul_apply, MulAut.conj_apply, inv_mul_cancel_right,
      rho_mul_apply, hb.injective.eq_iff]

def invariantsConj (σ : G) {H J : Subgroup G}
    (h : ∀ g, g ∈ H ↔ MulAut.conj σ g ∈ J) :
    A.invariants H ≃ₗ[k] A.invariants J :=
  (LinearEquiv.ofBijective _ (A.rho_bijective σ)).ofSubmodules _ _
    (A.map_invariants_conj σ h)

variable (H : Subgroup G)

theorem invariants_rank :
    Module.finrank k (A.invariants H) = (triv k H).pair (A.restrict H) :=
  (pair_triv (A.restrict H)).symm


theorem invariants_top_iff : A.invariants H = ⊤ ↔ H ≤ A.ρ.ker := by
  refine ⟨fun he g hg => LinearMap.ext fun x =>
    (A.mem_invariants _).mp (he.symm ▸ Submodule.mem_top) g hg,
    fun h => invariants_restrict_of_le_ker A h⟩

variable [IsTopologicalGroup G] [CompactSpace H] [CharZero k]

theorem isAdditive_invariants :
    IsAdditive (fun A : Artin k G => Module.finrank k (A.invariants H)) where
  base := by rw [invariants_rank]; exact pair_null_right _
  congr e := by
    rw [invariants_rank, invariants_rank]
    exact pair_congr_right _ (by ext; simp [e])
  prod A B := by
    rw [invariants_rank, invariants_rank, invariants_rank]
    exact pair_prod_right _ (A.restrict H) (B.restrict H)

theorem invariants_rank_baseChange (L : Type) [Field L] [Algebra k L] :
    Module.finrank L ((A.baseChange L).invariants H) = Module.finrank k (A.invariants H) :=
  letI : CharZero L := (RingHom.charZero_iff (algebraMap k L).injective).mp inferInstance
  invariants_baseChange (A.restrict H) L

end

open Arith Local

variable {k : Type} [Field k] {K : IntermediateField ℚ ℂ} [NumberField K]
  (A B : Artin k (GK K)) (v : FinPlace K) (p : ℕ)

theorem localRank_finPlace {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ) :
    A.localRank (finPlace K ι) = Module.finrank k (A.invariants (decompAt K ι)) :=
  let ⟨_,h⟩ := conjFrob_pointAt K ι
  (A.invariantsConj _ h.decomp).finrank_eq.symm

variable [CharZero k]

theorem isAdditive_localRank : IsAdditive (fun A : Artin k (GK K) => A.localRank v) :=
  isAdditive_invariants _

@[simp] theorem localRank_null : (null k (GK K)).localRank v = 0 :=
  (isAdditive_localRank v).base

@[simp] theorem localRank_prod :
    (A.prod B).localRank v = A.localRank v + B.localRank v := (isAdditive_localRank v).prod A B

variable {A B} in
theorem localRank_congr (h : A.character = B.character) :
    A.localRank v = B.localRank v := (isAdditive_localRank v).congr h

end Artin

end OAI.NumberTheory.Transcendence
