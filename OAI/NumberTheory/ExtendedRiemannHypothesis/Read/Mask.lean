module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.Cvx
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Cell
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Defs

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Profile

/-!
# Finite-read profiles

A profile is a nonnegative homogeneous PL function on the plane of momenta;
it specifies the directional depth requested in a read.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

/-- Profile for a finite read: nonnegative, positively homogeneous, piecewise linear. -/
structure Profile extends PL where
  homog : toPL.Homog
  nonneg : 0 ≤ toPL

namespace Profile

lemma toPL_injective : Function.Injective toPL := by
  rintro ⟨⟩ ⟨⟩ rfl
  rfl

instance : FunLike Profile Plane ℝ where
  coe f := f.toPL
  coe_injective := DFunLike.coe_injective.comp toPL_injective

variable (f g : Profile) (p : Plane)

@[ext]
lemma ext {f g : Profile} (h : ∀ p, f p = g p) : f = g := DFunLike.ext _ _ h

lemma continuous : Continuous f := f.toPL.continuous

lemma apply_nonneg : 0 ≤ f p := f.nonneg p

lemma apply_smul {a : ℝ} (ha : 0 ≤ a) (p : Plane) :
    f (a • p) = a * f p := f.homog _ ha _

instance : Zero Profile where
  zero := ⟨0, PL.homog_zero, le_rfl⟩

@[simp] lemma zero_apply : (0 : Profile) p = 0 := rfl

instance : Max Profile where
  max f g := ⟨f.toPL ⊔ g.toPL, f.homog.sup g.homog, le_sup_of_le_left f.nonneg⟩

instance : Min Profile where
  min f g := ⟨f.toPL ⊓ g.toPL, f.homog.inf g.homog, le_inf f.nonneg g.nonneg⟩

instance : LE Profile := ⟨fun f g => ∀ p, f p ≤ g p⟩
instance : LT Profile := ⟨fun f g => f.toPL < g.toPL⟩

instance : DistribLattice Profile :=
  Function.Injective.distribLattice toPL toPL_injective
    Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

lemma zero_le : 0 ≤ f := f.nonneg

@[simp] lemma sup_apply : (f ⊔ g) p = max (f p) (g p) := rfl

@[simp]
lemma finset_inf'_apply {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (F : ι → Profile) (p : Plane) :
    (s.inf' hs F) p = s.inf' hs (fun i => F i p) :=
  map_finset_inf' (⟨fun f => f p, fun _ _ => rfl⟩ : InfHom Profile ℝ) hs F

instance : Add Profile where
  add f g := ⟨f.toPL + g.toPL, f.homog.add g.homog, fun p =>
    add_nonneg (f.apply_nonneg p) (g.apply_nonneg p)⟩

@[simp] lemma add_apply : (f + g) p = f p + g p := rfl

/-- Scale a profile; negative scales are treated as zero. -/
def scale (a : ℝ) (f : Profile) : Profile :=
  ⟨max a 0 • f.toPL, f.homog.smul _, fun p =>
    mul_nonneg (le_max_right a 0) (f.apply_nonneg p)⟩

lemma toPL_scale (a : ℝ) : (f.scale a).toPL = max a 0 • f.toPL := rfl

lemma scale_apply {a : ℝ} (ha : 0 ≤ a) (p : Plane) :
    f.scale a p = a * f p := by
  change max a 0 * f p = _
  rw [max_eq_left ha]

@[simp] lemma scale_one : f.scale 1 = f := by
  ext; rw [scale_apply _ zero_le_one, one_mul]

@[simp] lemma scale_zero : f.scale 0 = 0 := by
  ext; rw [scale_apply _ le_rfl, zero_mul, zero_apply]

end Profile

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

end

/-!
# The profile of a mask

A finite family of cells represents the minimum of their supports. A family
of finite site sets can also be used: each gives a cell by taking convex hull
with the origin.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace Cell

/-- Profile of copies held on a cell. -/
def profile (K : Cell) : Profile :=
  ⟨K.support, K.homog_support, K.support_nonneg⟩

variable (K L : Cell)

lemma profile_apply (p : Plane) : K.profile p = K.support p := rfl

@[simp] lemma profile_le_profile : K.profile ≤ L.profile ↔ K ≤ L := K.support_le_support L

@[simp] lemma profile_zero : profile 0 = 0 :=
  Profile.toPL_injective support_zero

@[simp] lemma profile_sup : (K ⊔ L).profile = K.profile ⊔ L.profile :=
  Profile.toPL_injective (support_sup ..)

@[simp] lemma profile_add : (K + L).profile = K.profile + L.profile :=
  Profile.toPL_injective (support_add ..)

lemma profile_smul {a : ℝ} (ha : 0 ≤ a) : (a • K).profile = K.profile.scale a := by
  apply Profile.toPL_injective
  rw [Profile.toPL_scale, max_eq_left ha]
  exact K.support_smul ha

end Cell

namespace Profile

/-- Integrated depth of a profile (with respect to half arc length). -/
def mass (f : Profile) : ℝ := ∫ p, f p ∂angular

@[simp] theorem mass_zero : mass 0 = 0 := by simp [mass]

/-- Profile of a value held at a finite set of sites, and also at zero. -/
def span (s : Finset Plane) : Profile := (Cell.hull s).profile

@[simp] theorem span_empty : span ∅ = 0 := by simp [span]

@[simp] theorem span_vertices (K : Cell) : span K.vertices = K.profile := by simp [span]

theorem span_le_span {s t : Finset Plane} :
    span s ≤ span t ↔ Cell.hull s ≤ Cell.hull t := Cell.profile_le_profile ..

theorem span_mono : Monotone span :=
  fun _ _ h => span_le_span.mpr <| Cell.hull_le.mpr fun _ hx => Cell.mem_hull (h hx)

variable {ι : Type} [Finite ι] [Nonempty ι] (s : ι → Finset Plane)

/-- Profile of the mask `s`. -/
def mask : Profile :=
  letI := Fintype.ofFinite ι
  Finset.univ.inf' Finset.univ_nonempty (fun i => span (s i))

theorem le_mask {g : Profile} : g ≤ mask s ↔ ∀ i, g ≤ span (s i) := by
  let := Fintype.ofFinite ι
  simp [mask, Finset.le_inf'_iff]

theorem mask_le (i : ι) : mask s ≤ span (s i) := (le_mask s).mp le_rfl i

theorem le_mask_apply {p : Plane} {a : ℝ} :
    a ≤ mask s p ↔ ∀ i, a ≤ span (s i) p := by
  let := Fintype.ofFinite ι
  simp [mask, Finset.le_inf'_iff]

theorem exists_mask_eq (p : Plane) : ∃ i, mask s p = span (s i) p := by
  obtain ⟨i, hi⟩ := Finite.exists_min (fun i => span (s i) p)
  exact ⟨i, le_antisymm (mask_le s i p) ((le_mask_apply s).mpr hi)⟩

@[simp]
theorem mask_const (s : Finset Plane) : mask (fun _ : ι => s) = span s :=
  le_antisymm (mask_le _ (Classical.arbitrary _)) ((le_mask _).mpr (fun _ => le_rfl))

end Profile

end OAI.NumberTheory.ExtendedRiemannHypothesis
