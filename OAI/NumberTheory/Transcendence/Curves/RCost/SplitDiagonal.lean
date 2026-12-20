module

public import OAI.NumberTheory.Transcendence.Curves.RCost.Split
public import OAI.NumberTheory.Transcendence.Curves.Cover.Splitting
public import OAI.NumberTheory.Transcendence.Curves.Cover.FrameDefs
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Split covers and sections on the diagonal

* `Cover.Splits.of_fiber`: testing splitting at one fiber.
* `Cover.Splits.casimir`: the family is orthogonal in trace coordinates.
* `RCost.Short.diag`: diagonal pullback on the tensor product of sections.
* The diagonal image contains all multiples of the puncture polynomial of
  a given growth (using bounds on the dual frame).

The exactness in term two of the resulting piece of Koszul complex
will instead follow from bounded division later.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
open Module Function
open scoped TensorProduct

variable {k : Type} [Field k] {L : Line k} {A T : Cover L}

namespace Cover

section Casimir
variable {J : Type} [Fintype J] (b : Basis J L.R A)

def casimir (g g' : A →ₐ[L.R] T) : T :=
  ∑ j, g (b j) * g' (A.traceDual b j)

theorem casimir_idempotent (g g' : A →ₐ[L.R] T) :
    IsIdempotentElem (casimir b g g') :=
  (A.dual b).idempotent (Sol.equivAlgHom.symm g) (Sol.equivAlgHom.symm g')

theorem point_casimir_zero_iff {K : Type} [CommRing K] [IsDomain K]
    {ι : k →+* K} {z : K} (p : T.Fiber ι z) (g g' : A →ₐ[L.R] T) :
    p.val (casimir b g g') = 0 ↔ pullFiber g p ≠ pullFiber g' p := by
  have hz : IsUnit (L.d.eval₂ ι z) := p.property ▸ T.eval_isUnit p.val
  let e := A.fiberEquiv z hz
  rw [← e.injective.ne_iff]
  simp only [casimir, map_sum, map_mul]
  change ∑ j, (e (pullFiber g p)) (b j) * (e (pullFiber g' p)) (A.traceDual b j)
    = 0 ↔ _
  constructor
  · intro h h'
    rw [h', (A.dual b).dot_self] at h
    exact one_ne_zero h
  · exact (A.dual b).dot_zero

end Casimir

variable {I : Type*} {f : I → A →ₐ[L.R] T}

variable [Fintype I]

theorem Splits.of_fiber_split {K : Type} [CommRing K] [IsDomain K]
    {ι : k →+* K} {z : K} {S : Type} {x : S → T.Fiber ι z}
    (hi : Fintype.card I = A.deg)
    (hx : T.IsSplitting x)
    (h : ∀ s, Injective fun i => pullFiber (f i) (x s)) :
    Splits f := by
  intro E _ _ ι' z' p
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  have hz : L.d.eval₂ ι' z' ≠ 0 := p.property ▸ (T.eval_isUnit p.val).ne_zero
  constructor
  · intro i i' he
    by_contra hn
    have ha : Cover.casimir A.basis (f i) (f i') = 0 :=
      hx.idempotent_zero (casimir_idempotent ..) fun s =>
        (point_casimir_zero_iff _ (x s) ..).mpr ((h s).ne hn)
    exact (point_casimir_zero_iff A.basis p (f i) (f i')).mp (by rw [ha, map_zero]) he
  · rw [A.card_fiber hz, hi]

theorem Splits.of_fiber {K : Type} [Field K] [IsAlgClosed K]
    {ι : k →+* K} {z : K}
    (hi : Fintype.card I = A.deg)
    (hz : L.d.eval₂ ι z ≠ 0)
    (h : ∀ p : T.Fiber ι z, Injective fun i => pullFiber (f i) p) :
    Splits f :=
  Splits.of_fiber_split hi (T.isSplitting hz) h

theorem SplitBy.of_fiber (f : I → A →ₐ[L.R] T)
    {K : Type} [Field K] [IsAlgClosed K] {ι : k →+* K} {z : K}
    (hi : Fintype.card I = A.deg)
    (hz : L.d.eval₂ ι z ≠ 0)
    (h : ∀ p : T.Fiber ι z, Injective fun i => pullFiber (f i) p) :
    A.SplitBy T :=
  Splits.splitBy (Splits.of_fiber hi hz h) (Fintype.equivFinOfCardEq hi)

end Cover

namespace RCost.Short
open Polynomial

/-!
## Twist conventions

D = total puncture degree counting multiplicity (+1 infinity).
B = 2D is stable even after subtracting that degree.
-/

abbrev D (L : Line k) : ℕ := L.d.natDegree + 1
abbrev TW (A T : Cover L) (b : ℕ) := A.W b ⊗[k] T.W b

section Mult
variable (A) {m n : ℕ}

abbrev punct : A := algebraMap k[X] A L.d

variable (T)

-- Synthesizing additive groups of linear maps of tensors of submodules
set_option maxSynthPendingDepth 4

end Mult

section Diagonal
variable {I : Type} (f : I → A →ₐ[L.R] T)

/-- The two local-algebra bounds on an adapted frame used in the height argument. -/
structure GoodFrame {S : Type} (F : A.Frame S) : Prop where
  weight (s) : F.wt s ≤ D L
  dual (s) : punct A * A.traceDual F.toBasis s ∈ A.W ((D L:ℤ) - F.wt s)

set_option maxSynthPendingDepth 6

end Diagonal

/-! ## Dimension bounds -/

/-- Prop wrapper used to get finite dimensionality automatically. -/
class Frameable (A : Cover L) : Prop where
  exists_good : ∃ F : A.Frame (Fin A.deg), GoodFrame F

variable (A) [Frameable A]

variable (T) [Frameable T]

variable {A T} {I : Type} (f : I → A →ₐ[L.R] T)

end RCost.Short
end OAI.NumberTheory.Transcendence.Curves
