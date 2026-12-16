module

public import OAI.NumberTheory.Transcendence.Geo.Log.Assoc
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Basic.Finite.Sum

/-!
# Log infinitesimal coordinates

We use a concrete log smoothness criterion for crystalline cohomology.
A tuple consisting of elements and/or log elements forms coordinates if
any chosen lifts of them determine a unique lifting map. We test against
strict nil thickenings (kernel elementwise nilpotent;
note PD ideals in positive characteristic need not be nilpotent).

This file has basic compositional properties and sets up the log difference
operation: across such a thickening of integral log rings, two lifts of a
log element differ uniquely by multiplication by a unit reducing to 1.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace PLRing

universe w

/-- An element or a log element. -/
abbrev Term (P : PLRing) := P.A ⊕ P.M

namespace Hom

open Function
variable {P Q R T S : PLRing}

def term (f : P.Hom Q) : P.Term → Q.Term :=
  Sum.map f.ring f.map

@[simp] lemma term_inl (f : P.Hom Q) (x : P.A) : f.term (.inl x) = .inl (f.ring x) := rfl
@[simp] lemma term_inr (f : P.Hom Q) (m : P.M) : f.term (.inr m) = .inr (f.map m) := rfl

@[simp] lemma comp_term (g : Q.Hom R) (f : P.Hom Q) (z : P.Term) :
    (g.comp f).term z = g.term (f.term z) := by cases z <;> rfl

lemma ext_term {f g : P.Hom Q} (h : ∀ z, f.term z = g.term z) : f = g :=
  ext (RingHom.ext fun x => Sum.inl.inj (h (.inl x)))
    (MonoidHom.ext fun x => Sum.inr.inj (h (.inr x)))

lemma comp_eq {P' : PLRing} {f : P.Hom T} {g : T.Hom S}
    {f' : P.Hom P'} {g' : P'.Hom S}
    (h : g.comp f = g'.comp f') (z : P.Term) :
    g.term (f.term z) = g'.term (f'.term z) := by
  rw [← comp_term, h, comp_term]

/-- Strict infinitesimal thickening of integral log rings. -/
structure IsThick (i : T.Hom S) : Prop where
  tlog : T.log.IsLog
  slog : S.log.IsLog
  cancel : IsCancelMul T.M
  strict : i.log.IsStrict
  surj : Surjective i.ring
  nil (x : T.A) (hx : i.ring x = 0) : IsNilpotent x

variable {ι κ : Type*}

structure LiftsAgainst (f : P.Hom Q) (z : ι → Q.Term) (g : T.Hom S) : Prop where
  lift {a : P.Hom T} {b : Q.Hom S}
      (h : g.comp a = b.comp f)
      (t : ι → T.Term) (ht : ∀ i, g.term (t i) = b.term (z i)) :
      ∃ c : Q.Hom T, g.comp c = b ∧ c.comp f = a ∧ ∀ i, c.term (z i) = t i
  uniq {a b : Q.Hom T} (h : g.comp a = g.comp b)
      (k : a.comp f = b.comp f)
      (l : ∀ i, a.term (z i) = b.term (z i)) :
      a = b

/-- Log infinitesimal coordinates. -/
def IsCoord (f : P.Hom Q) (z : ι → Q.Term) : Prop :=
  ∀ ⦃T S : PLRing.{w, w}⦄ ⦃g : T.Hom S⦄, g.IsThick → f.LiftsAgainst z g

namespace IsThick

variable {i : T.Hom S}
variable (h : i.IsThick)
include h

lemma unit (a : T.A) (ha : IsUnit (i.ring a)) : IsUnit a := by
  obtain ⟨b, hb⟩ := h.surj ↑(ha.unit⁻¹)
  have hn := h.nil (a * b-1) (by rw [map_sub, map_mul, hb, map_one, ha.mul_val_inv, sub_self])
  have hu := hn.isUnit_add_one
  rw [sub_add_cancel] at hu
  exact isUnit_of_mul_isUnit_left hu

lemma unitOneAdd (δ : RingHom.ker i.ring) : IsUnit (1 + δ.1) :=
  (h.nil _ δ.2).isUnit_one_add

/-- Unit in the log structure reducing to 1. -/
def twist (δ : RingHom.ker i.ring) : T.M := h.tlog.unit (h.unitOneAdd δ).unit

@[simp]
lemma α_twist (δ : RingHom.ker i.ring) : T.α (h.twist δ) = 1 + δ.1 :=
  h.tlog.α_unit _

lemma twist_ext (δ : RingHom.ker i.ring) {m : T.M}
    (hm : T.α m = 1 + δ.1) : m = h.twist δ := h.tlog.eq_unit hm

@[simp] lemma twist_zero : h.twist 0 = 1 := (h.twist_ext _ (by simp)).symm

@[simp] lemma map_twist (δ : RingHom.ker i.ring) : i.map (h.twist δ) = 1 :=
  (h.slog.inj (x := 1) (by simp) (by
    change S.α 1 = S.α _
    rw [i.comm, h.α_twist, map_add, RingHom.mem_ker.mp δ.2]
    simp)).symm

lemma twist_injective : Injective h.twist := by
  intro x y e
  have a := congrArg T.α e
  rw [h.α_twist, h.α_twist] at a
  exact Subtype.ext (add_left_cancel a)

lemma exists_twist {m n : T.M} (he : i.map m = i.map n) :
    ∃ δ, m = n * h.twist δ := by
  obtain ⟨a, ha, hu⟩ := (h.strict.eq_local h.tlog h.slog h.unit m n 1 1).mp
    (congrArg (· * _) he)
  rw [one_mul] at hu
  have hδ : a.val - 1 ∈ RingHom.ker i.ring := RingHom.mem_ker.mpr (by
    rw [map_sub, map_one, sub_eq_zero]
    exact congrArg Units.val hu.symm)
  refine ⟨⟨_, hδ⟩, ha.trans (congrArg (n * ·) (h.twist_ext _ ?_))⟩
  simp [PLRing.α]

/-- Modify one lifted coordinate. -/
def shift (z : T.Term) (δ : RingHom.ker i.ring) : T.Term :=
  Sum.map (· + δ) (· * h.twist δ) z

@[simp]
lemma shift_inl (a : T.A) (δ : RingHom.ker i.ring) :
    h.shift (.inl a) δ = .inl (a + δ) := rfl

@[simp]
lemma shift_inr (m : T.M) (δ : RingHom.ker i.ring) :
    h.shift (.inr m) δ = .inr (m * h.twist δ) := rfl

@[simp] lemma shift_zero (z : T.Term) : h.shift z 0 = z := by cases z <;> simp

@[simp]
lemma term_shift (z : T.Term) (δ : RingHom.ker i.ring) :
    i.term (h.shift z δ) = i.term z := by
  cases z <;> simp [RingHom.mem_ker.mp δ.2]

lemma shift_injective (z : T.Term) : Injective (h.shift z) := by
  have := h.cancel
  intro x y e
  cases z with
  | inl a => exact Subtype.ext (add_left_cancel (Sum.inl.inj e))
  | inr m => exact h.twist_injective (mul_left_cancel (Sum.inr.inj e))

lemma exists_shift {x y : T.Term} (he : i.term x = i.term y) : ∃ δ, x = h.shift y δ := by
  cases x <;> cases y <;> simp at he
  · rename_i a b
    exact ⟨⟨a-b, RingHom.mem_ker.mpr (by rw [map_sub, he, sub_self])⟩, by simp⟩
  · obtain ⟨δ, hδ⟩ := h.exists_twist he
    exact ⟨δ, congrArg Sum.inr hδ⟩

end IsThick

end Hom
end PLRing
end OAI.NumberTheory.Transcendence
