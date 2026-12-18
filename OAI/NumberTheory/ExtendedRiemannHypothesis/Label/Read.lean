module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Finite.Prod
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Holds
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Cost

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Shares

/-!
# Labels for finite reads

A label comprises the original label `base` and shares summing to its
signal. `ι` should be finite and nonempty when specifying a read.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Label with shares of a signal. -/
@[ext]
structure Shares (ι : Type) {E G : Type} [AddCommGroup G] (x : E → G) where
  base : E
  part : ι → G
  sum_part : ∑ᶠ i, part i = x base

namespace Shares
variable {ι E G : Type} [AddCommGroup G] {x : E → G}

instance [Finite ι] [Finite E] [Finite G] : Finite (Shares ι x) :=
  Finite.of_injective (fun z => (z.base, z.part))
    fun _ _ h => Shares.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2

lemma base_surjective [Nonempty ι] : Function.Surjective (base : Shares ι x → E) := by
  classical
  intro e
  inhabit ι
  refine ⟨⟨e, fun i => if i = default then x e else 0, ?_⟩, rfl⟩
  rw [finsum_eq_single _ default (fun _ h => ite_eq_right h), ite_eq_left rfl]

instance [Nonempty ι] [Nonempty E] : Nonempty (Shares ι x) :=
  (base_surjective (Classical.ofNonempty : E)).nonempty

end Shares
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

end

/-!
# Finite additive reads

A read on a list of
polytopes replaces each label (indexing the summation giving the
tensor) with labels including shares of the signal; the share `i` is
copied to the `i`th polytope.

Here the finite nonempty list is indexed by an arbitrary finite
nonempty type and each polytope represented by a finite list of
sites (adjoin 0 and take convex hull). We also allow vector signals
via direct product groups.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

variable {ι E G K : Type}

namespace View

/-- Extended view including copies of the additive shares. The sites
used are the origin and those in the list. -/
def read [Finite ι] [AddCommGroup G] (V : View Plane E) (x : E → G)
    (s : ι → Finset Plane) : View Plane (Shares ι x) :=
  V.comap Shares.base ⊔
    (copy 0 Shares.part ⊔
      join fun i => copies (s i) fun z => z.part i)

/-- An already available decomposition on `V.center`. -/
def Shared [AddCommGroup G] (V : View Plane E) (x : E → G)
    (s : ι → Finset Plane) : Prop :=
  ∃ p : ι → E → G, (∀ e, ∑ᶠ i, p i e = x e) ∧
    ∀ i, V.center.HoldsOn (s i) (p i)

section
variable [Finite ι] [AddCommGroup G] (V : View Plane E) (x : E → G)
    (s : ι → Finset Plane)

@[simp]
lemma rel_read (t : Plane) (a b : Shares ι x) :
    (V.read x s).rel t a b ↔ V.rel t a.base b.base ∧
      (t = 0 → a.part = b.part) ∧ ∀ i, t ∈ s i → a.part i = b.part i :=
  Iff.rfl

lemma comap_le_read : V.comap Shares.base ≤ V.read x s :=
  le_sup_left

lemma has_read_part (i : ι) (t : Plane) (ht : t ∈ s i) :
    (V.read x s).Has t (fun z => z.part i) :=
  fun _ _ h => h.2.2 i ht

lemma shared_read :
    (V.read x s).Shared (fun z => x z.base) s :=
  ⟨fun i z => z.part i, Shares.sum_part, fun i t ht =>
    ((V.has_read_part x s i t ht).holds).mono le_sup_left⟩

/-- The origin label after reading is supplied by the old origin
label and the shares. -/
lemma center_read :
    (V.read x s).center = V.center.read x s := by
  ext t a b
  constructor
  · rintro ⟨⟨h, h'⟩, ht⟩
    exact ⟨⟨h, fun he => congrArg Shares.base (ht he)⟩, h'⟩
  · rintro ⟨⟨h, ht⟩, hp, h'⟩
    exact ⟨⟨h, hp, h'⟩, fun he => Shares.ext (ht he) (hp he)⟩

end

namespace Shared

variable [AddCommGroup G] {V : View Plane E} {x : E → G} {s : ι → Finset Plane}

lemma pull {F : Type} {f : F → E} {W : View Plane F}
    (hx : V.Shared x s) (h : V.comap f ≤ W.center) :
    W.Shared (fun e => x (f e)) s := by
  obtain ⟨u, hu, ht⟩ := hx
  exact ⟨fun i e => u i (f e), fun _ => hu _, fun i => (ht i).pull_center h⟩

lemma single (i : ι) (hx : V.center.HoldsOn (s i) x) : V.Shared x s := by
  classical
  refine ⟨fun j => if j = i then x else fun _ => 0, ?_, ?_⟩
  · intro e
    rw [finsum_eq_single _ i (by intro j hj; simp [hj])]
    simp
  · intro j
    dsimp only
    split
    · rename_i e
      exact e.symm ▸ hx
    · exact fun a _ => holds_const _ _ _

end Shared

end View

namespace Price
variable [Field K] {v : AbsoluteValue K ℝ}

/-- Baseline of a read. -/
def baseline [Finite ι] (p : PlanePrice v) (G : Type) [AddCommGroup G] [Finite G]
    (s : ι → Finset Plane) : ℝ :=
  p.center ((⊥ : View Plane Unit).read (fun _ => (0 : G)) s)

/-- Increment minus baseline for centered contexts. -/
def maskCost [Finite ι] [Finite E] [AddCommGroup G] [Finite G]
    (p : PlanePrice v) (V : View Plane E) (x : E → G) (s : ι → Finset Plane) : ℝ :=
  p.center (V.read x s) - p.center V - p.baseline G s

end Price
end OAI.NumberTheory.ExtendedRiemannHypothesis
