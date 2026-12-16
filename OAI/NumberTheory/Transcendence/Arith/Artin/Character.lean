module

public import OAI.NumberTheory.Transcendence.Arith.Artin.Semisimple
public import OAI.NumberTheory.Transcendence.Arith.Artin.Pairing

/-!
# Characters classify Artin representations

Character equality iff isomorphism. Constituents and their
multiplicities. Linear independence. In `Irr` we retain
the character itself and arbitrarily choose its model `rep`.

For general characteristic-zero k, `mult` is an isotypic
multiplicity weighted by endomorphism-algebra dimension;
over algebraically closed k it is ordinary multiplicity.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)


variable [IsTopologicalGroup G] [CompactSpace G] [CharZero k]

@[simp] theorem mult_ofRep (h : A.Irred) :
    B.mult (Irr.ofRep A h) = A.pair B :=
  pair_congr_left _ (Irr.character_rep _)

theorem mult_eq_zero_iff : A.mult = 0 ↔ A.dim = 0 := by
  constructor
  · intro h
    by_contra! hp
    obtain ⟨B,hB,f,hf⟩ := A.exists_irred (Nat.pos_of_ne_zero hp)
    have hp := hB.pair_pos_iff.mpr ⟨f,hf⟩
    rw [← mult_ofRep _ _ hB,h] at hp
    exact (Nat.lt_irrefl 0) hp
  · exact fun h => funext fun _ => pair_of_dim_zero_right _ A h

/-- Embedding criterion. -/
theorem mult_le_iff : A.mult ≤ B.mult ↔ ∃ f : A.Hom B, Function.Injective f := by
  refine ⟨fun h => ?_, fun ⟨f,hf⟩ => mult_le_of_injective f hf⟩
  induction A using peel generalizing B with
  | zero A ha =>
    have := A.dim_eq_zero_iff.mp ha
    exact ⟨0,fun _ _ _ => Subsingleton.elim ..⟩
  | step A I C hi e ih =>
    rw [← mult_iso e] at h
    have hp : 0 < I.pair B := by
      rw [← mult_ofRep _ _ hi]
      apply lt_of_lt_of_le _ (h _)
      rw [mult_ofRep, pair_prod_right]
      exact Nat.add_pos_left (I.pair_self_pos hi.dim_pos) _
    obtain ⟨D,⟨p⟩⟩ := hi.split hp
    rw [← mult_iso p] at h
    obtain ⟨f,hf⟩ := ih D (fun i => by simpa only [mult_prod, add_le_add_iff_left] using h i)
    let g : (I.prod C).Hom (I.prod D) :=
      (I.fst C).prod (f.comp (I.snd C))
    have hg : Function.Injective g := fun _ _ d =>
      let a := congrArg Prod.fst d
      let b := congrArg Prod.snd d
      Prod.ext a (hf b)
    exact ⟨p.toIntertwiningMap.comp (g.comp e.symm.toIntertwiningMap),
      (EquivLike.injective p).comp (hg.comp (EquivLike.injective e.symm))⟩


theorem dim_le_of_mult_le (h : A.mult ≤ B.mult) : A.dim ≤ B.dim := by
  obtain ⟨f,hf⟩ := (A.mult_le_iff B).mp h
  exact dim_le_of_injective f hf

theorem iso_of_mult_le (h : A.mult ≤ B.mult) (hd : B.dim ≤ A.dim) : Nonempty (A.Iso B) := by
  obtain ⟨f,hf⟩ := (A.mult_le_iff B).mp h
  exact ⟨f.ofBijective ⟨hf,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap)
      (le_antisymm (dim_le_of_injective f hf) hd)).mp hf⟩⟩

theorem iso_iff_mult_eq : Nonempty (A.Iso B) ↔ A.mult = B.mult :=
  ⟨fun ⟨e⟩ => mult_iso e,
   fun h => iso_of_mult_le A B h.le (dim_le_of_mult_le B A h.ge)⟩

/-- Character criterion. -/
theorem iso_iff : Nonempty (A.Iso B) ↔ A.character = B.character :=
  ⟨fun ⟨e⟩ => e.character,
   fun h => (iso_iff_mult_eq A B).mpr (mult_congr h)⟩

theorem character_eq_iff : A.character = B.character ↔ ∀ i, A.mult i = B.mult i := by
  rw [← iso_iff, iso_iff_mult_eq, funext_iff]

variable {A B} in
def isoOfCharacter (h : A.character = B.character) : A.Iso B :=
  Classical.choice ((iso_iff ..).mpr h)


namespace Irr

variable (i j : Irr k G)

omit [IsTopologicalGroup G] [CompactSpace G] [CharZero k] in
@[simp] theorem character_inj : i.character = j.character ↔ i = j :=
  ⟨fun h => Irr.ext h, congrArg Irr.character⟩

@[simp] theorem iso_rep_iff : Nonempty (i.rep.Iso j.rep) ↔ i = j := by
  rw [iso_iff, character_rep, character_rep, character_inj]

theorem mult_rep_pos : 0 < i.rep.mult j ↔ j = i :=
  (j.irred.pair_pos_iff_iso i.irred).trans (iso_rep_iff ..)

theorem mult_rep_self_pos : 0 < i.rep.mult i :=
  (i.mult_rep_pos _).mpr rfl

@[simp] theorem pairing_character :
    A.pairing i.character = A.pair i.rep := by
  rw [← i.character_rep, Artin.pairing_character]

variable (k G) in
theorem linearIndependent :
    LinearIndependent k (Irr.character (k := k) (G := G)) := by
  rw [linearIndependent_iff']

  intro s f h i hi
  have e := congrArg i.rep.pairing h
  simp only [map_sum, map_smul, pairing_character, smul_eq_mul, map_zero] at e
  rw [Finset.sum_eq_single_of_mem i hi] at e
  · exact (mul_eq_zero.mp e).resolve_right (Nat.cast_ne_zero.mpr i.mult_rep_self_pos.ne')
  · intro j _ hn
    have d : i.rep.pair j.rep = 0 :=
      Nat.eq_zero_of_not_pos (mt (j.mult_rep_pos i).mp (Ne.symm hn))
    rw [d, Nat.cast_zero, mul_zero]

instance [Finite G] : Finite (Irr k G) :=
  (linearIndependent k G).finite

end Irr

variable {A B} in
theorem Irred.pair_pos_iff_character (ha : A.Irred) (hb : B.Irred) :
    0 < A.pair B ↔ A.character = B.character :=
  (ha.pair_pos_iff_iso hb).trans (iso_iff ..)

variable {A} in
theorem Irred.mult_pos_iff (ha : A.Irred) (i : Irr k G) :
    0 < A.mult i ↔ i.character = A.character := by
  rw [← i.character_rep]
  exact i.irred.pair_pos_iff_character ha


theorem finite_support_mult : (Function.support A.mult).Finite := by
  induction A using peel with
  | zero A ha => rw [A.mult_eq_zero_iff.mpr ha]; simp
  | step A B C h e ih =>
    rw [← mult_iso e]
    refine (ih.insert (Irr.ofRep B h)).subset ?_
    intro i hi
    by_cases hc : C.mult i = 0
    · have := Nat.pos_of_ne_zero hi
      rw [mult_prod, hc, add_zero] at this
      exact .inl (Irr.ext ((h.mult_pos_iff i).mp this))
    · exact .inr hc

/-- Irreducible constituents. -/
def constituents : Finset (Irr k G) :=
  A.finite_support_mult.toFinset

@[simp] theorem mem_constituents (i : Irr k G) :
    i ∈ A.constituents ↔ 0 < A.mult i := by
  simp [constituents, Nat.pos_iff_ne_zero]

variable {A B} in
theorem constituents_congr (h : A.character = B.character) :
    A.constituents = B.constituents := by
  ext; rw [mem_constituents, mem_constituents, mult_congr h]

variable [IsAlgClosed k]

open scoped Classical in
variable {A B} in
theorem Irred.pair_eq (ha : A.Irred) (hb : B.Irred) :
    A.pair B = if A.character = B.character then 1 else 0 := by
  split
  next h => rw [pair_congr_left _ h, hb.pair_self]
  next h => exact Nat.eq_zero_of_not_pos (mt (ha.pair_pos_iff_character hb).mp h)

theorem Irr.mult_rep [DecidableEq (Irr k G)] (i j : Irr k G) :
    i.rep.mult j = if j = i then 1 else 0 := by
  rw [mult, j.irred.pair_eq i.irred]
  simp


end Artin

end OAI.NumberTheory.Transcendence
