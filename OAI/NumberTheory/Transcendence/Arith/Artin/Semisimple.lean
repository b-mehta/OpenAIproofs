module

public import OAI.NumberTheory.Transcendence.Arith.Artin.Quotient
public import OAI.NumberTheory.Transcendence.Arith.Artin.Hom
public import OAI.NumberTheory.Transcendence.Arith.Artin.BaseChange
public import Mathlib.RepresentationTheory.Maschke

/-!
# Semisimplicity of Artin representations

Over compact groups in characteristic zero. We work with
subrepresentations, complements, and resulting splittings.
We also give some useful proof principles: finding a
constituent, peeling off a summand, and induction on
representations.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

variable [IsTopologicalGroup G]

section Subrep
variable (W : Subrepresentation A.ρ)

@[implicit_reducible]
def subrep : Artin k G :=
  A.onSubmodule W.toSubmodule (fun g _ h => W.apply_mem_toSubmodule g h)

def incl : (A.subrep W).Hom A :=
  ⟨W.toSubmodule.subtype, fun _ => rfl⟩

theorem incl_injective : Function.Injective (A.incl W) := Subtype.val_injective

end Subrep

/-- A nonzero representation has a simple subrepresentation. -/
theorem exists_irred (h : 0 < A.dim) :
    ∃ B : Artin k G, B.Irred ∧ ∃ f : B.Hom A, Function.Injective f := by
  induction A using (measure dim).wf.induction with
  | h A ih =>
    by_cases hi : A.Irred
    · exact ⟨A,hi,.id _,Function.injective_id⟩
    rw [A.irred_iff] at hi
    push Not at hi
    obtain ⟨W,hb,ht⟩ := hi h
    obtain ⟨B,hB,f,hf⟩ := ih (A.subrep W)
      (Submodule.finrank_lt ht) (Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hb))
    exact ⟨B,hB,(A.incl W).comp f,(A.incl_injective W).comp hf⟩

variable [CompactSpace G] [CharZero k]

/-- Semisimplicity via Maschke on a finite quotient. -/
theorem semisimple : IsSemisimpleRepresentation A.ρ := by
  let N := A.kernel.toSubgroup
  let B := A.quotient N le_rfl
  have hb : IsSemisimpleRepresentation B.ρ := inferInstance
  rw [← A.quotient_comp N le_rfl]
  exact (B.subrepComp (QuotientGroup.mk' N) QuotientGroup.continuous_mk
    (QuotientGroup.mk'_surjective N)).complementedLattice_iff.mp hb

theorem exists_complement (W : Subrepresentation A.ρ) :
    ∃ W' : Subrepresentation A.ρ, IsCompl W.toSubmodule W'.toSubmodule := by
  have := A.semisimple
  obtain ⟨W',h⟩ := exists_isCompl W
  exact ⟨W', disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule h.inf_eq_bot),
    codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule h.sup_eq_top)⟩


section
variable {A B}

theorem split_injection (f : A.Hom B) (hf : Function.Injective f) :
    ∃ (C : Artin k G) (e : (A.prod C).Iso B), ∀ x, e (x,0) = f x := by
  obtain ⟨W,h⟩ := B.exists_complement f.range
  have hd : Disjoint f.toLinearMap.range W.toSubmodule.subtype.range := by
    rw [Submodule.range_subtype]
    exact h.disjoint
  have hb : Function.Bijective (f.coprod (B.incl W)) := by
    change Function.Bijective (f.toLinearMap.coprod W.toSubmodule.subtype)
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_coprod_of_disjoint_range _ _ hd,
        Submodule.ker_subtype, LinearMap.ker_eq_bot.mpr (show Function.Injective f.toLinearMap from hf),
        Submodule.prod_bot]
    · rw [← LinearMap.range_eq_top, LinearMap.range_coprod, Submodule.range_subtype]
      exact h.sup_eq_top

  refine ⟨_, IntertwiningMap.ofBijective _ hb, fun x => ?_⟩
  change f x + B.incl W 0 = f x
  rw [map_zero, add_zero]

theorem Irred.split (h : A.Irred) (hp : 0 < A.pair B) :
    ∃ C, Nonempty ((A.prod C).Iso B) := by
  obtain ⟨f,hf⟩ := h.pair_pos_iff.mp hp
  obtain ⟨C,e,-⟩ := split_injection f hf
  exact ⟨C,⟨e⟩⟩

end

theorem split_irred (h : 0 < A.dim) :
    ∃ B C : Artin k G, B.Irred ∧ Nonempty ((B.prod C).Iso A) := by
  obtain ⟨B,hB,f,hf⟩ := A.exists_irred h
  obtain ⟨C,e,-⟩ := split_injection f hf
  exact ⟨B,C,hB,⟨e⟩⟩

/-- Peel off irreducible summands. -/
@[elab_as_elim] theorem peel {motive : Artin k G → Prop} (A : Artin k G)
    (zero : ∀ A : Artin k G, A.dim = 0 → motive A)
    (step : ∀ (A B C : Artin k G), B.Irred → (B.prod C).Iso A →
      motive C → motive A) :
    motive A := by
  induction A using (measure dim).wf.induction with
  | h A ih =>
    rcases Nat.eq_zero_or_pos A.dim with h | h
    · exact zero A h
    · obtain ⟨B,C,hB,⟨e⟩⟩ := A.split_irred h
      refine step A B C hB e (ih C ?_)
      change C.dim < A.dim
      rw [← dim_iso _ _ e, dim_prod]
      exact Nat.lt_add_of_pos_left hB.dim_pos


/-- A property stable under isomorphism and direct sum, true
for zero and for irreducibles, is true for all. -/
@[elab_as_elim] theorem induction_on {motive : Artin k G → Prop} (A : Artin k G)
    (zero : motive (null k G))
    (irred : ∀ A : Artin k G, A.Irred → motive A)
    (prod : ∀ A B, motive A → motive B → motive (A.prod B))
    (iso : ∀ (A B : Artin k G), A.Iso B → motive A → motive B) :
    motive A := by
  induction A using peel with
  | zero A h =>
    obtain ⟨e⟩ := iso_of_dim_zero _ A dim_null h
    exact iso _ _ e zero
  | step A B C hB e h =>
    exact iso _ _ e (prod _ _ (irred B hB) h)


/-- If there are only scalar endomorphisms the representation is irreducible. -/
theorem irred_of_pair_self (h : A.pair A = 1) : A.Irred := by
  have hd : 0 < A.dim := A.pair_self_pos_iff.mp (by omega)
  refine A.irred_iff.mpr ⟨hd, fun W => ?_⟩
  by_cases hb : W.toSubmodule = ⊥
  · exact .inl hb
  obtain ⟨C,e,-⟩ := split_injection _ (A.incl_injective W)
  rw [← pair_iso_left _ e, ← pair_iso_right _ e, pair_prod_left, pair_prod_right,
    pair_prod_right] at h
  have := (A.subrep W).pair_self_pos
    (Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hb))
  have hc : C.dim = 0 := by
    by_contra! hn
    have := C.pair_self_pos (Nat.pos_of_ne_zero hn)
    omega
  have hd' := dim_iso _ _ e
  rw [dim_prod,hc,add_zero] at hd'
  exact .inr (Submodule.eq_top_of_finrank_eq hd')

end Artin

end OAI.NumberTheory.Transcendence
