module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.DirectSum

/-!
# Spectral points and the semiring
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor Schanuel TensorPrice

variable {K S I X : Type} [Field K]

/-- Expanding shared labels in coordinates. -/
lemma shared_expansion (I X : Type) [Finite I] [Nonempty I] [Fintype X] [DecidableEq (I → X)] :
    shared I X K = ∑ x, (fun y => if y = (fun _ => x) then 1 else 0) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite (I → X)
  funext y
  simpa using Layout.sum_shared_mul (fun z => if y = z then (1 : K) else 0)

namespace TensorClass

lemma pure_iff [Finite X] (L : Layout S X) (t : X → K) :
    L.Pure t ↔ tensorClass (Raw.of L t).obj ≤ 1 := by
  rw [← tensorClass_one, tensorClass_le,← Raw.one_obj]
  exact ⟨Obj.Res.pure (r := Raw.of L t) one_ne_zero, fun h =>
    Layout.Pure.res (Layout.pure_const _ _) (Obj.res_obj.mp h)⟩

lemma one_le {x : Obj K S} (h : x ≠ 0) : 1 ≤ tensorClass x :=
  tensorClass_le.mpr (.one h)

lemma pure_tensorClass [Finite X] (L : Layout S X) (t : X → K) (ht : L.Pure t) (hne : t ≠ 0) :
    tensorClass (Raw.of L t).obj = 1 :=
  le_antisymm ((pure_iff ..).mp ht) (one_le (Raw.obj_ne.mpr hne))

variable [Finite S] [Nonempty S]

/-- Shared on all sites = direct sum of units.
Compare Tensor/Flat/Profile's block price. -/
lemma diag (K S X : Type) [Field K] [Finite S] [Nonempty S] [Fintype X] :
    tensorClass (Raw.label K id X).obj = (Fintype.card X : TensorClass K S) := by
  classical
  let t (x : X) (y : S → X) : K := if y = fun _ => x then 1 else 0
  have hr (s : S) : Reads (cart _) t s := by
    intro i j x y hx hy e
    simp [t] at hx hy
    subst x; subst y
    exact e s rfl
  have ht (x) : tensorClass (Raw.of (cart _) (t x)).obj = (1 : TensorClass K S) := by
    apply pure_tensorClass
    · exact Layout.pure_eq (Layout.local_id _) (Layout.local_const _ _ _)
    · intro e
      simpa [t] using congrFun e (fun _ => x)
  change tensorClass (Raw.of (cart _) (shared S X K)).obj = _
  rw [show shared S X K = ∑ x, t x from shared_expansion ..,direct _ _ hr]
  simp [ht]

lemma diag_fin (n : ℕ) :
    tensorClass (Raw.label K id (Fin n)).obj = (n : TensorClass K S) := by
  rw [diag,Fintype.card_fin]

theorem ops : TensorClassOps K S where
  zero := tensorClass_zero
  one := tensorClass_one
  mul := tensorClass_mul
  direct := direct
  diag X _ := diag K S X
  copies x n := by rw [tensorClass_mul,diag_fin,nsmul_eq_mul]

end TensorClass

open scoped NNReal

theorem point_iff [Finite S] [Nonempty S] [CommSemiring (TensorClass K S)] (ops : TensorClassOps K S)
    (f : Obj K S → ℝ) :
    IsPoint f ↔ ∃ g : TensorClass K S →+* ℝ≥0,
      (∀ x, f x = g (tensorClass x)) ∧
      ∀ x y : Obj K S, x.Res y → g (tensorClass y) ≤ g (tensorClass x) := by
  constructor
  · intro hf
    let g0 : TensorClass K S → ℝ≥0 := Quotient.lift (fun x => ⟨f x, hf.nonneg x⟩)
      fun x y h => Subtype.ext ((hf.res h.2).antisymm (hf.res h.1))
    refine ⟨{ toFun := g0, map_one' := (ops.one ▸ Subtype.ext hf.one)
              map_zero' := (ops.zero ▸ Subtype.ext hf.zero)
              map_mul' a b := Quotient.inductionOn₂ a b fun x y =>
                (ops.mul x y ▸ Subtype.ext (hf.mul x y))
              map_add' a b := ?_ }, fun _ => rfl, fun _ _ e => hf.res e⟩
    obtain ⟨X, _, L, t, hr, ht⟩ := (readingRules K S).exists_rep (cond · a b)
    change g0 (cond true a b + cond false a b) = g0 (cond true a b) + g0 (cond false a b)
    rw [← ht, ← ht, ← (ops.direct L t hr).trans (Fintype.sum_bool _)]
    exact Subtype.ext ((hf.direct L t hr).trans (Fintype.sum_bool _))
  · rintro ⟨g, hg, hres⟩
    refine ⟨fun x => (hg x).symm ▸ (g _).2, by simp [hg, ops.zero], by simp [hg, ops.one],
      fun h => by simpa [hg] using hres _ _ h, fun x y => by simp [hg, ops.mul],
      fun L t h => by simp [hg, ops.direct L t h]⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
