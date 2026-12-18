module

public import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme
public import OAI.NumberTheory.Vojta.Geometry.Scheme.FunctionField
public import OAI.NumberTheory.Vojta.Geometry.LineBundle.Positivity

section
-- merged from OAI.NumberTheory.Vojta.Geometry.LineBundle.RationalSections

/-!
# Rational sections of line bundles

On an integral scheme `X`, with a line `L` in Transcendence's model (stalkwise
framing), rational sections are simply elements of `X.Fn` (taken in the
given framing at the generic point).

`L.coeff x` computes change of frame from the generic point to x.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{0}) [IsIntegral X]

def fnLocal (x : X) : Subring X.Fn :=
  (X.toFn x).range

end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {X : Scheme.{0}} [IsIntegral X] (L : X.Line)

/-- Change-of-frame coefficient from the generic point to x. A rational section f
represented in the generic framing is represented in the framing of the stalk at x
by `L.coeff x * f`. -/
def coeff (x : X) : X.Fn :=
  let u := (L.exists_frame' x).choose.val
  X.toFn x (u x) / X.atGen u

/-- Rational section regular at x. -/
def Regular (x : X) (f : X.Fn) : Prop :=
  L.coeff x * f ∈ X.fnLocal x

end OAI.NumberTheory.Transcendence.LineBundle
end
end

end

/-!
# Rational sections API

Key identities:
* `RegAt.toFn`: the stalk value of a section equals the generic value times `coeff`.
* `regular_iff`: a rational section is regular iff represented on a neighborhood.
* `regular_everywhere_iff`: rational sections regular everywhere are sections.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter Topology

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]

namespace AlgebraicGeometry.Scheme

lemma atGen_unit_ne_zero (X : Scheme.{0}) [IsIntegral X] (u : X.Rawˣ) :
    X.atGen u.val ≠ 0 :=
  (u.isUnit.map _).ne_zero

lemma toFn_inv_mem (X : Scheme.{0}) [IsIntegral X] {x : X} {a : X.Os x} (ha : IsUnit a) :
    (X.toFn x a)⁻¹ ∈ X.fnLocal x := by
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  exact ⟨b, (inv_eq_of_mul_eq_one_right <| by rw [← map_mul, hb, map_one]).symm⟩

end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {L M : X.Line} {x : X} {s t : X.Raw} {f g : X.Fn}

lemma RegAt.toFn (hs : L.RegAt x s) :
    X.toFn x (s x) = L.coeff x * X.atGen s := by
  let u := (L.exists_frame' x).choose
  have hu : L.RegAt x u.val := (L.exists_frame' x).choose_spec
  let t : X.Raw := ↑(u⁻¹) * s
  have ht : X.RegAt x t := hu.frame_iff'.mp hs
  rw [← (show u.val * t = s from u.mul_inv_cancel_left s)]
  rw [Pi.mul_apply, map_mul, map_mul, ht.toFn, ← mul_assoc]
  exact congrArg (· * X.atGen t) (div_mul_cancel₀ _ (X.atGen_unit_ne_zero u)).symm

lemma RegAt.coeff_eq {u : X.Rawˣ} (hu : L.RegAt x u.val) :
    L.coeff x = X.toFn x (u.val x) / X.atGen u :=
  (eq_div_iff (X.atGen_unit_ne_zero u)).mpr hu.toFn.symm

lemma coeff_one (x : X) : (1 : X.Line).coeff x = 1 := by
  have h : (1 : X.Line).RegAt x (1 : X.Rawˣ).val := regAt_one ..
  rw [h.coeff_eq, Units.val_one, Pi.one_apply, map_one, map_one, div_one]

lemma coeff_mul (L M : X.Line) (x : X) :
    (L * M).coeff x = L.coeff x * M.coeff x := by
  obtain ⟨u, hu⟩ := L.exists_frame' x
  obtain ⟨v, hv⟩ := M.exists_frame' x
  have h : (L * M).RegAt x (u * v).val := hu.mul hv
  rw [h.coeff_eq, hu.coeff_eq, hv.coeff_eq, Units.val_mul, Pi.mul_apply, map_mul, map_mul,
      mul_div_mul_comm]

@[expose] def coeffHom (x : X) : X.Line →* X.Fn :=
  ⟨⟨fun L => L.coeff x, coeff_one x⟩, fun L M => coeff_mul L M x⟩

lemma coeff_inv (L : X.Line) (x : X) :
    L⁻¹.coeff x = (L.coeff x)⁻¹ := map_inv (coeffHom x) L

lemma regular_one : (1 : X.Line).Regular x f ↔ f ∈ X.fnLocal x := by
  rw [Regular, coeff_one, one_mul]

lemma Regular.mul (hf : L.Regular x f) (hg : M.Regular x g) :
    (L * M).Regular x (f * g) := by
  rw [Regular, coeff_mul, mul_mul_mul_comm]
  exact mul_mem hf hg

lemma RegAt.regular (hs : L.RegAt x s) : L.Regular x (X.atGen s) :=
  ⟨s x, hs.toFn⟩

lemma RegAt.regular_inv (hs : L.RegAt x s) (hu : IsUnit (s x)) :
    L⁻¹.Regular x (X.atGen s)⁻¹ := by
  rw [Regular, coeff_inv, ← mul_inv, ← hs.toFn]
  exact X.toFn_inv_mem hu

lemma RegAt.eq_apply (hs : L.RegAt x s) (ht : L.RegAt x t)
    (h : X.atGen s = X.atGen t) : s x = t x := by
  apply X.toFn_injective x
  rw [hs.toFn, ht.toFn, h]

lemma Reg.eq_of_atGen_eq (hs : L.Reg s) (ht : L.Reg t) (h : X.atGen s = X.atGen t) :
    s = t :=
  funext fun x => (hs x).eq_apply (ht x) h

end OAI.NumberTheory.Transcendence.LineBundle
