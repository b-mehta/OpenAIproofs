module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Mass-bounded complex linear combinations

Used especially for path sums in continuation lemmas, where it is helpful
to retain control of coefficients while taking sums and products.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence
variable {E F G : Type*}

section
variable [AddCommGroup E] [Module ℂ E]

/-- A combination from `S` with sum of coefficient norms at most the given cost. -/
inductive InHull (S : Set E) : ℝ → E → Prop where
| zero : InHull S 0 0
| atom {x : E} (hx : x ∈ S) (a : ℂ) : InHull S ‖a‖ (a • x)
| add {x y : E} {s t : ℝ} :
    InHull S s x → InHull S t y → InHull S (s+t) (x+y)
| mono {x : E} {s t : ℝ} :
    InHull S s x → s ≤ t → InHull S t x

namespace InHull
variable {S S' : Set E} {s t : ℝ} {x : E}

theorem of_mem (hx : x ∈ S) : InHull S 1 x := by simpa using atom hx 1

theorem nonneg (h : InHull S s x) : 0 ≤ s := by
  induction h with
  | zero => exact le_rfl
  | atom => exact norm_nonneg _
  | add _ _ ih jh => exact add_nonneg ih jh
  | mono _ le ih => exact ih.trans le

theorem widen (h : InHull S s x) (hS : S ⊆ S') : InHull S' s x := by
  induction h with
  | zero => exact zero
  | atom hx a => exact atom (hS hx) a
  | add _ _ ih jh => exact ih.add jh
  | mono _ le ih => exact ih.mono le

theorem smul (h : InHull S s x) (a : ℂ) : InHull S (‖a‖ * s) (a • x) := by
  induction h with
  | zero => rw [mul_zero, smul_zero]; exact zero
  | atom hx b => rw [← norm_mul, smul_smul]; exact atom hx _
  | add _ _ ih jh => rw [mul_add, smul_add]; exact ih.add jh
  | mono _ le ih => exact ih.mono (mul_le_mul_of_nonneg_left le (norm_nonneg _))

theorem sum {ι : Type*} {w : Finset ι} {r : ι → ℝ} {f : ι → E}
    (h : ∀ i ∈ w, InHull S (r i) (f i)) :
    InHull S (∑ i ∈ w, r i) (∑ i ∈ w, f i) := by
  classical
  induction w using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero
  | insert i w hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem mem_span (h : InHull S s x) : x ∈ Submodule.span ℂ S := by
  induction h with
  | zero => exact Submodule.zero_mem _
  | atom hx a => exact Submodule.smul_mem _ _ (Submodule.subset_span hx)
  | add _ _ ih jh => exact Submodule.add_mem _ ih jh
  | mono _ _ ih => exact ih

variable [AddCommGroup F] [Module ℂ F] [AddCommGroup G] [Module ℂ G]
  {T : Set F} {U : Set G}

theorem map_mul (h : InHull S s x) (f : E →ₗ[ℂ] F) (ht : 0 ≤ t)
    (hf : ∀ z ∈ S, InHull T t (f z)) :
    InHull T (s * t) (f x) := by
  induction h with
  | zero => rw [zero_mul, map_zero]; exact zero
  | atom hx a => rw [map_smul]; exact (hf _ hx).smul _
  | add _ _ ih jh => rw [map_add, add_mul]; exact ih.add jh
  | mono _ le ih => exact ih.mono (mul_le_mul_of_nonneg_right le ht)

theorem map (h : InHull S s x) (f : E →ₗ[ℂ] F)
    (hf : ∀ z ∈ S, f z ∈ T) : InHull T s (f x) := by
  simpa only [mul_one] using h.map_mul f zero_le_one (fun z hz => of_mem (hf z hz))

theorem map₂ {y : F} (h : InHull S s x) (k : InHull T t y) (f : E →ₗ[ℂ] F →ₗ[ℂ] G)
    (hf : ∀ z ∈ S, ∀ w ∈ T, f z w ∈ U) : InHull U (s * t) (f x y) :=
  h.map_mul (f.flip y) k.nonneg (fun z hz => k.map (f z) (hf z hz))

end InHull
end

end OAI.NumberTheory.Transcendence
