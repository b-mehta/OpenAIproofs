module

public import OAI.NumberTheory.Transcendence.Arith.Artin.Open
public import OAI.NumberTheory.Transcendence.Arith.Artin.HomBaseChange
public import OAI.NumberTheory.Transcendence.Arith.Artin.Decompose
import Mathlib.RingTheory.Flat.Basic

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
