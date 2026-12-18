module

public import OAI.NumberTheory.EffectiveVojta.Transfer.LoebIntegral
public import OAI.NumberTheory.Vojta.Geometry.Slope.AdelicMetric
public import OAI.NumberTheory.EffectiveVojta.Transfer.ArithmeticLimitData
public import Lean.Elab.App
public import Lean.Elab.Tactic.ElabTerm
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.Translation
public import Mathlib.Algebra.Group.MinimalAxioms
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.GaloisUltraproduct
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberField
public import OAI.NumberTheory.EffectiveVojta.Transfer.RationalJacobian
import OAI.NumberTheory.EffectiveVojta.Transfer.GainBound
import OAI.NumberTheory.EffectiveVojta.Transfer.JacobianDescent
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.HeightSubfields
import Mathlib.FieldTheory.Fixed
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldHomomorphism
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.MarkedPrimes
public import OAI.NumberTheory.EffectiveVojta.Transfer.NumberFieldJacobian
import OAI.NumberTheory.EffectiveVojta.Transfer.TensorValuation
public import OAI.NumberTheory.EffectiveVojta.Transfer.RationalJacobianBound
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTransfer

section
-- merged from OAI.NumberTheory.EffectiveVojta.Transfer.LimitingGloballyValuedField

/-!
# Constructing a limiting globally valued field

Variant of `OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Construction` using the `Costs`
and Loeb-measure construction. From a suitable cost-valued log on
a countable field we get a density and globally valued field on its spots. All
elements with infinitesimal L¹ log norm are trivial everywhere.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Loeb

open MeasureTheory

variable {E : Type} [Field E]

private lemma make_abs (f : E → ℝ) (h0 : f 0 = 0)
    (hm : ∀ {x y}, x ≠ 0 → y ≠ 0 → f (x * y) = f x + f y)
    (ha : ∀ {x y}, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → f (x + y) ≤ f x ⊔ f y) :
    ∃ a : AbsoluteValue E ℝ, IsNonarchimedean a ∧ ∀ x, Real.log (a x) = f x := by
  classical
  let g (x : E) := if x = 0 then 0 else Real.exp (f x)
  have g0 : g 0 = 0 := ite_eq_left rfl
  have mul (x y : E) : g (x * y) = g x * g y := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp [g0]
    rcases eq_or_ne y 0 with rfl | hy
    · simp [g0]
    simp [g, hx, hy, hm hx hy, Real.exp_add]
  have hn (x : E) : 0 ≤ g x := by unfold g; split <;> positivity
  have na : IsNonarchimedean g := by
    intro x y
    rcases eq_or_ne x 0 with rfl | hx
    · rw [zero_add]; exact le_sup_right
    rcases eq_or_ne y 0 with rfl | hy
    · rw [add_zero]; exact le_sup_left
    rcases eq_or_ne (x + y) 0 with h | h
    · rw [h, g0]; exact (hn x).trans le_sup_left
    simpa [g, hx, hy, h, Real.exp_monotone.map_sup] using Real.exp_monotone (ha hx hy h)
  let a : AbsoluteValue E ℝ :=
    ⟨⟨g, mul⟩, hn, fun x => by simp [g], fun _ _ => na.add_le hn⟩
  refine ⟨a, na, fun x => ?_⟩
  change Real.log (g x) = _
  by_cases hx : x = 0 <;> simp [g, hx, h0]

variable {R A : Type*} {P : Type}
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A] [Module R A]

theorem Costs.exists_globallyValuedField (L : Costs R A P) [Countable E]
    {δ : R} (hδ : 0 < δ) (ht : Tiny δ)
    (c : E → A) (h0 : c 0 = 0)
    (hm : ∀ {x y}, x ≠ 0 → y ≠ 0 → c (x * y) = c x + c y)
    (ha : ∀ {x y}, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → ∀ p, L.eval p (c (x + y)) ≤
      (L.eval p (c x) ⊔ L.eval p (c y)) + (L.eval p (c 2) ⊔ 0))
    (prod : ∀ x, L.mean (c x) = 0)
    (bound : ∀ x, Limited (L.mean |c x|))
    (two : Tiny (L.mean |c 2|)) :
    ∃ (D : Density L) (G : OAI.NumberTheory.Vojta.Geometry.GloballyValuedField E D.Spot), G.μ = D.μ ∧
      (∀ x, Controlled D.d (c x)) ∧
      (∀ v x, Real.log (G.abs v x) = D.read (c x) v) ∧
      (∀ x, Tiny (L.mean |c x|) → ∀ v, G.abs v x ≤ 1) := by
  obtain ⟨D, hD⟩ := L.exists_density c bound hδ ht
  have small (x : E) (hx : Tiny (L.mean |c x|)) (v : D.Spot) : D.read (c x) v = 0 :=
    ((hD x).2 hx v.place v.pos).st_eq_zero
  have local_abs (v : D.Spot) :
      ∃ a : AbsoluteValue E ℝ, IsNonarchimedean a ∧ ∀ x, Real.log (a x) = D.read (c x) v := by
    let l x := D.ratio (c x) v
    have hl (x) : Limited (l x) := D.limited_ratio (hD x).1 v
    have l0 : l 0 = 0 := by simp [l, Density.ratio, h0]
    have l2 : st (l 2) = 0 := small 2 two v
    refine make_abs (fun x => st (l x)) (by simp [l0]) ?_ ?_
    · intro x y hx hy
      rw [← (hl x).st_add (hl y)]
      simp [l, Density.ratio, hm hx hy, add_div]
    · intro x y hx hy h
      have hle : l (x + y) ≤ (l x ⊔ l y) + (l 2 ⊔ l 0) := by
        dsimp only [l, Density.ratio]
        rw [max_div_div_right v.pos.le, max_div_div_right v.pos.le, ← add_div, h0, map_zero]
        exact div_le_div_of_nonneg_right (ha hx hy h v.place) v.pos.le
      have hb := (hl x).max (hl y)
      have hc := (hl 2).max (hl 0)
      have hh := (hl _).st_le (hb.add hc) hle
      rwa [hb.st_add hc, (hl x).st_max (hl y), (hl 2).st_max (hl 0),
        l0, st_zero, l2, sup_idem, add_zero] at hh
  choose a hna he using local_abs
  let G : OAI.NumberTheory.Vojta.Geometry.GloballyValuedField E D.Spot :=
    { μ := D.μ
      abs := a
      nonarch := hna
      integrable x := by simp_rw [he]; exact D.integrable (hD x).1
      prod_eq x := by simp_rw [he]; rw [D.integral (hD x).1, prod x, st_zero]
      small := .inl inferInstance }
  refine ⟨D, G, rfl, fun x => (hD x).1, he, fun x hx v => le_of_not_gt fun h => ?_⟩
  exact (Real.log_pos h).ne' ((he v x).trans (small x hx v))

end OAI.NumberTheory.EffectiveVojta.Transfer.Loeb
end
end

end

section
-- merged from OAI.NumberTheory.EffectiveVojta.Transfer.ArithmeticLimit

/-!
# Constructing an arithmetic limit

Instantiate `Loeb.Costs` with the normalized mean on an internal number field,
and apply `exists_globallyValuedField`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer

open ManySortedModel

namespace Build

variable {C : Type*} (M : ManySortedModel C)
variable (N : Fam C) [∀ c, Field (N c)] [∀ c, NumberField (N c)]

-- A few additional first-order properties needed for the construction
def Extra : Prop :=
  (∀ (H : M.R) (c : M.Cost N) (r : M.R),
    M.Internal fun d => c ≤ d ∧ M.mean d / H ≤ r) ∧
  (∃ f : M.ty (N.place ⟶ₛ .real), ∀ v : M.Place N, f v = v.logP)

def extra : Event fun M : ManySortedModel C => Extra M N := by
  transfer
  intro c
  constructor
  · exact fun _ _ _ => ⟨_, fun _ => Iff.rfl⟩
  · exact ⟨_, fun _ => rfl⟩

variable {M N} [M.Basic] [M.NumberFieldTheory N] [M.Saturated]

omit [M.Basic] in
lemma sat {A : Fam C} (p : ℕ → M.ty A → Prop) (hp : ∀ i, M.Internal (p i))
    (h : ∀ n : ℕ, ∃ x, ∀ i < n, p i x) : ∃ x, ∀ i, p i x :=
  M.saturate p hp fun s => (h (s.sup id + 1)).imp fun _ hx i hi =>
    hx i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))

variable {H : M.R}

def costs (X : Extra M N) (h : Unlimited H) : Loeb.Costs M.R (M.Cost N) (M.Place N) where
  mean := {
    toFun c := M.mean c / H
    map_add' := by simp [add_div]
    map_smul' := by simp [mul_div_assoc] }
  mean_mono := fun _ _ h' => div_le_div_of_nonneg_right (M.mean_mono h') h.nonneg
  eval v := {
    toFun c := c v
    map_add' := fun _ _ => Cost.add_apply ..
    map_smul' := fun _ _ => Cost.smul_apply .. }
  le := Cost.le_iff
  clip := M.exists_mask
  satCost a r := sat _ (fun _ => X.1 ..)
  satPlace b := sat (fun i v => 0 < b i v) fun i => by
    simpa only [Cost.zero_apply] using M.internal_cost_lt 0 (b i)

lemma exists_limit (X : Extra M N) {E : Type} [Field E] [Countable E]
    (φ : E →+* M.ty N) (h : Unlimited H)
    (hb : ∀ x, Modest H (M.height (φ x))) : Nonempty (Limit H φ) := by
  let L := costs X h
  let c := fun x => M.logAbs (φ x)
  have hm {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) : c (x * y) = c x + c y := by
    simpa only [c, map_mul] using M.logAbs_mul ((map_ne_zero φ).mpr hx) ((map_ne_zero φ).mpr hy)
  have ha {x y : E} (hxy : x + y ≠ 0) (v) :
      c (x + y) v ≤ (c x v ⊔ c y v) + (c 2 v ⊔ 0) := by
    have h' : φ x + φ y ≠ 0 := by rw [← map_add]; exact (map_ne_zero φ).mpr hxy
    rw [sup_comm _ 0]
    simpa only [c, map_add, map_ofNat, Cost.add_apply, Cost.sup_apply, Cost.zero_apply] using
      Cost.le_iff.mp (M.logAbs_add_le h') v
  have prod (x : E) : L.mean (c x) = 0 := by
    change M.mean (M.logAbs (φ x)) / H = 0
    rw [mean_logAbs, zero_div]
  have norm (x : E) : L.mean |c x| = 2 * M.height (φ x) / H :=
    congrArg (· / H) (M.mean_abs_logAbs _)
  have bound (x : E) : Limited (L.mean |c x|) := by
    rw [norm]
    exact ((Limited.ofNat 2).mul_modest (hb x)).limited_div
  have tiny (x : E) (hx : Little H (M.height (φ x))) : Tiny (L.mean |c x|) := by
    rw [norm]
    exact ((Limited.ofNat 2).mul_little hx).tiny_div
  have two : Tiny (L.mean |c 2|) := by
    apply tiny
    rw [map_ofNat]
    exact (M.limited_height_natCast N 2).little h
  obtain ⟨D, G, hμ, ctrl, read, trivial⟩ := L.exists_globallyValuedField (inv_pos.mpr h.pos) h.tiny_inv
    c (by simp [c]) hm (fun _ _ => ha) prod bound two
  -- The log-prime cost, localized to the support
  obtain ⟨f, hf⟩ := X.2
  refine ⟨{
    unlimited := h
    V := D.Spot
    G := G
    spot := fun v => v.place
    scl := D.d
    scl_nonneg := D.nonneg
    scl_pos := fun v => v.pos
    τ := D.read (M.onSupport D.d f)
    τ_meas := D.measurable _
    τ_eq := ?_
    val := fun v x => ⟨v.pos, (ctrl x).modest _ (L.eval_mono _), (read v x).symm⟩
    trivial := fun x hx => trivial x (tiny x hx)
    ctrl := ctrl
    integral := ?_ }⟩
  · intro v
    have he : M.onSupport D.d f v.place = v.place.logP := by
      rw [onSupport_apply, ite_eq_right (show D.d v.place ≠ 0 from v.pos.ne'), hf]
    rw [← he]
    rfl
  · intro x g hx hg
    have he : D.read x = g := funext fun v => (hg v).eq
    rw [← he, hμ]
    exact ⟨D.integrable hx, h.pos, (modest_iff_limited_div h.pos).mpr (D.limited hx),
      (D.integral hx).symm⟩

end Build

end OAI.NumberTheory.EffectiveVojta.Transfer
end
end

end

section
-- merged from OAI.NumberTheory.EffectiveVojta.Transfer.GaloisAction

/-!
# Finite Galois action

See also `OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.GaloisUltraproduct`. For a family of Galois
extensions N of ℚ, the internal Galois group acts on `M.ty N`
with invariants the internal rationals; also a relative
fixed-point property holds for intermediate fields. In case
of bounded degree, the group is externally finite.

`Symmetry` packages this abstractly, with conjugates of an
embedding of a given subfield F. `symmetry` gives it as a
model event.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer
open ManySortedModel

universe u
variable {C : Type u}
variable (F : Fam C) [∀ c, Field (F c)] [∀ c, NumberField (F c)]
variable (N : Fam C) [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N]

structure Symmetry (M : ManySortedModel C) [M.Basic] [M.NumberFieldTheory N] where
  G : Type
  [group : Group G]
  [finite : Finite G]
  [act : MulSemiringAction G (M.ty N)]
  e : G → M.Hom F N
  smul_e (g h x) : g • e h x = e (g * h) x
  e_rat (g q) : e g (M.ratHom F q) = M.ratHom N q
  height_smul (g : G) (x : M.ty N) : M.height (g • x) = M.height x
  fixed (x : M.ty N) : (∀ g : G, g • x = x) ↔ x ∈ Set.range (M.ratHom N)
  lift (g : G) (x : M.ty N) (h : ∀ j : G, (∀ a, j • e g a = e g a) → j • x = x) :
    x ∈ Set.range (e g)

attribute [instance] Symmetry.group Symmetry.finite Symmetry.act

namespace Galois

abbrev gal : Fam C where
  tag := .join (tag% "T.gal") N.tag
  ty c := N c ≃ₐ[ℚ] N c
  nonempty _ := ⟨1⟩

variable {N} {M : ManySortedModel C}

local instance : SMul (M.ty (gal N)) (M.ty N) where
  smul g x :=
    M.fn (gal N ⟶ₛ N ⟶ₛ N) (tag% "T.smul") (fun c (g : N c ≃ₐ[ℚ] N c) x => g x) g x

variable (N)

lemma finite_of_internal_injection [M.Basic] {α : Type} (i : α → M.N) (n : ℕ)
    (hi : Function.Injective i) (h : ∀ x, i x < n) : Finite α := by
  choose j hj using fun x => M.exists_natCast_of_le (h x).le
  have hj' (x) : j x < n := by
    simpa only [hj, Nat.cast_lt] using h x
  exact Finite.of_injective (fun x => (⟨j x, hj' x⟩ : Fin n)) fun _ _ e =>
    hi (by rw [hj, hj]; exact congrArg Nat.cast (congrArg Fin.val e))

def finite [∀ c, IsGalois ℚ (N c)] :
    Event fun M : ManySortedModel C => ∀ [M.Basic] (n : ℕ), M.degree N ≤ n → Finite (M.ty (gal N)) := by
  at_generic M =>
  intro _ n hn
  have h : ∃ i : M.ty (gal N ⟶ₛ .nat),
      (∀ g h, i g = i h → g = h) ∧ ∀ g, i g < M.degree N := by
    transfer
    intro c
    let j := Finite.equivFinOfCardEq (IsGalois.card_aut_eq_finrank ℚ (N c))
    exact ⟨fun g => j g, fun _ _ e => j.injective (Fin.ext e), fun g => (j g).isLt⟩
  obtain ⟨i, hi, hi'⟩ := h
  exact finite_of_internal_injection i n (fun _ _ => hi _ _) (fun g => (hi' g).trans_le hn)

def symmetry [∀ c, IsGalois ℚ (N c)] :
    Event fun M : ManySortedModel C => ∀ [M.Basic] [M.NumberFieldTheory N],
      (∃ n : ℕ, M.degree N ≤ n) → Nonempty (Symmetry F N M) := by
  at_generic M =>
  rintro _ _ ⟨n, hn⟩
  have := here% (finite N) n hn
  have laws :
      (∀ g h i : M.ty (gal N), g * h * i = g * (h * i)) ∧
      (∀ g : M.ty (gal N), 1 * g = g) ∧
      (∀ g : M.ty (gal N), g⁻¹ * g = 1) ∧
      (∀ (g h : M.ty (gal N)) (x : M.ty N), (g * h) • x = g • h • x) ∧
      (∀ x : M.ty N, (1 : M.ty (gal N)) • x = x) ∧
      (∀ g : M.ty (gal N), g • (0 : M.ty N) = 0) ∧
      (∀ (g : M.ty (gal N)) (x y : M.ty N), g • (x + y) = g • x + g • y) ∧
      (∀ g : M.ty (gal N), g • (1 : M.ty N) = 1) ∧
      (∀ (g : M.ty (gal N)) (x y : M.ty N), g • (x * y) = g • x * g • y) := by
    transfer
    exact fun _ => ⟨mul_assoc, one_mul, inv_mul_cancel,
      fun _ _ _ => rfl, fun _ => rfl, map_zero, map_add, map_one, map_mul⟩
  have he :
      ∃ e : M.ty (gal N ⟶ₛ (F.hom N)),
      (∀ g h x, g • (e h) x = (e (g * h)) x) ∧
      (∀ g q, (e g) (M.ratHom F q) = M.ratHom N q) ∧
      ∀ g z, (∀ j : M.ty (gal N), (∀ x, j • (e g) x = (e g) x) → j • z = z) →
        ∃ y, (e g) y = z := by
    transfer
    intro c
    obtain ⟨i⟩ := Embeds.nonempty (K := F) (L := N) c
    refine ⟨fun g => g.toAlgHom.toRingHom.comp i, fun _ _ _ => rfl, fun _ _ => map_ratCast .., ?_⟩
    intro g z h
    let L := (g.toAlgHom.toRingHom.comp i).toRatAlgHom.fieldRange
    change z ∈ L
    rw [← IsGalois.fixedField_fixingSubgroup L]
    intro j
    exact h j (fun x => (L.mem_fixingSubgroup_iff _).mp j.property _ ⟨x, rfl⟩)
  have ht : ∀ (g : M.ty (gal N)) (x : M.ty N), M.height (g • x) = M.height x := by
    transfer
    intro c g x
    exact OAI.NumberTheory.Transcendence.Arith.height_map g x
  have fix : ∀ x, (∀ g : M.ty (gal N), g • x = x) ↔ ∃ q, M.ratHom N q = x := by
    transfer
    exact fun _ x => (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) x).symm

  obtain ⟨assoc, om, im, ms, os, sz, sa, so, sm⟩ := laws
  -- Package as an abstract group. The auxiliary instance here uses only
  -- one, mul, inv; division/power from it needn't be defeq the ManySortedModel ones.
  let := Group.ofLeftAxioms assoc om im
  let : MulSemiringAction (M.ty (gal N)) (M.ty N) := {
    mul_smul := ms
    one_smul := os
    smul_zero := sz
    smul_add := sa
    smul_one := so
    smul_mul := sm
  }
  obtain ⟨e, h₁, h₂, h₃⟩ := he
  exact ⟨⟨_, e, h₁, h₂, ht, fix, h₃⟩⟩

end Galois

/-- A family of Galois extensions to which we'll apply the transfer. -/
structure Extension where
  N : Fam C
  [field : ∀ c, Field (N c)]
  [nf : ∀ c, NumberField (N c)]
  [galois : ∀ c, IsGalois ℚ (N c)]
  [embeds : Embeds F N]
  bound (c) : Module.finrank ℚ (N c) ≤ Module.finrank ℚ (F c) ^ Module.finrank ℚ (F c)

namespace Extension
attribute [instance] field nf galois embeds

/-- Choose an extension via `OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.exists_closure`. -/
def chosen : Extension F :=
  let L (c : C) := Classical.choice (OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.exists_closure (F c))
  { N :=
      { tag := .join (tag% "T.extension") F.tag
        ty c := (L c).N
        nonempty c := ⟨(0 : (L c).N)⟩ }
    field c := (L c).field
    nf c := (L c).nf
    galois c := (L c).galois
    embeds := ⟨fun c => ⟨(L c).emb⟩⟩
    bound c := (L c).bound }

variable {F}

def bounded (X : Extension F) : Event fun M : ManySortedModel C => ∀ [M.Basic],
    (∃ n : ℕ, M.degree F ≤ n) → ∃ n : ℕ, M.degree X.N ≤ n := by
  at_generic M =>
  rintro _ ⟨n, hn⟩
  have h : M.degree X.N ≤ M.pow (M.degree F) (M.degree F) := by
    transfer
    exact X.bound
  obtain ⟨k, hk⟩ := M.exists_natCast_of_le hn
  exact ⟨k^k, by rw [Nat.cast_pow]; rw [hk] at h; exact h⟩

end Extension
end OAI.NumberTheory.EffectiveVojta.Transfer
end
end

end

section
-- merged from OAI.NumberTheory.EffectiveVojta.Transfer.JacobianLimit

/-!
# The Jacobian bound in the limit

Compare `OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Jacobian`. Read rational penalties exactly at spots,
to deduce the globally valued field Jacobian bound over a suitable small field from
`RationalLogJacobianBound`. Then apply descent to get the bound over ℚ.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer

open ManySortedModel MeasureTheory
open OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit (restrict)

variable {C : Type*}
variable (N : Fam C) [∀ c, Field (N c)] [∀ c, NumberField (N c)]

namespace Limit

variable {N} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory N] [M.NumberFieldTheory .rat] [M.NFHom .rat N]
variable {E : Type} [Field E] {H : M.R} {φ : E →+* M.ty N} (ℓ : Limit H φ)

abbrev under (v : ℓ.V) := (M.ratHom N).comap (ℓ.spot v)

variable {L : Type} [Field L]
variable (σ : L →+* E) (ev : L →+* M.Q)
variable (h : ∀ x, φ (σ x) = M.ratHom N (ev x))

include h

lemma val_under (v : ℓ.V) (x : L) :
    ReadAt (ℓ.scale v) (M.logAbs (ev x) (ℓ.under v)) (Real.log (ℓ.G.abs v (σ x))) := by
  rw [under, Hom.logAbs_comap, ← h]
  exact ℓ.val v (σ x)

lemma gap (v : ℓ.V) (x : L) (hne : M.logAbs (ev x) (ℓ.under v) ≠ 0) :
    ReadAt (ℓ.scale v) (ℓ.under v).step (ℓ.τ v) ∧
    ℓ.τ v ≤ |Real.log (ℓ.G.abs v (σ x))| := by
  have le := (ℓ.under v).step_le_abs_logAbs _ hne
  have rh := (ℓ.val_under σ ev h v x).abs
  have rs : ReadAt (ℓ.scale v) (ℓ.under v).step (ℓ.τ v) := by
    refine ⟨rh.scale_pos, rh.modest.of_le (ℓ.under v).step_nonneg le, ?_⟩
    rw [Place.step_rat, under, Hom.logP_comap]
    exact ℓ.τ_eq v
  exact ⟨rs, rs.mono rh le⟩

lemma steps : (restrict ℓ.G σ).Steps ℓ.τ := by
  refine ⟨ℓ.τ_meas.aemeasurable, .of_forall ℓ.τ_nonneg, .of_forall fun v x => ?_⟩
  rcases le_or_gt (Real.log (ℓ.G.abs v (σ x))) 0 with hn | hp
  · exact .inl hn
  · right
    change ℓ.τ v ≤ Real.log (ℓ.G.abs v (σ x))
    rw [← abs_of_pos hp]
    refine (ℓ.gap σ ev h v x ?_).2
    exact ((ReadAt.zero (ℓ.scl_pos v)).lt (ℓ.val_under σ ev h v x) hp).ne'

variable {I A : Type} [Fintype I] [Fintype A] [Nonempty A]

lemma penalty_read (v : ℓ.V) (y : I → L) (hy : ∀ i, y i ≠ 0) :
    ReadAt (ℓ.scale v) (penalty (fun i => ev (y i)) (ℓ.under v))
      (if ∀ i, ℓ.G.abs v (σ (y i)) = 1 then 0 else ℓ.τ v) := by
  rw [penalty_apply]
  split
  next hz =>
    have hunit (i) : ℓ.G.abs v (σ (y i)) = 1 := by
      have hp := (ℓ.G.abs v).pos ((map_ne_zero σ).mpr (hy i))
      rw [← Real.exp_log hp, ← (ℓ.val_under σ ev h v (y i)).eq, hz, zero_div,
        st_zero, Real.exp_zero]
    rw [ite_eq_left hunit]
    exact .zero (ℓ.scl_pos v)
  next hn =>
    obtain ⟨i, hi⟩ := not_forall.mp hn
    obtain ⟨rs, le⟩ := ℓ.gap σ ev h v (y i) hi
    split
    next hu =>
      rw [hu i, Real.log_one, abs_zero] at le
      rw [← le.antisymm (ℓ.τ_nonneg v)]
      exact rs
    next => exact rs

lemma gain_transfer (J : A → L) (y : A → I → L) (hy : ∀ a i, y a i ≠ 0)
    (hJ : Minor H (M.mean (gain (ev ∘ J) (fun a i => ev (y a i))))) :
    ∫ v, ⨆ a, (Real.log (ℓ.G.abs v (σ (J a))) -
      if ∀ i, ℓ.G.abs v (σ (y a i)) = 1 then 0 else ℓ.τ v) ∂ℓ.G.μ ≤ 0 := by
  let c := (M.ratHom N).pull (gain (ev ∘ J) (fun a i => ev (y a i)))
  have ctrl : Controlled ℓ.scl c :=
    ℓ.ctrl_pull_gain (M.ratHom N) (fun a => ⟨_, h (J a)⟩) (fun a i => ⟨_, h (y a i)⟩)
  let g v := ⨆ a, (Real.log (ℓ.G.abs v (σ (J a))) -
    if ∀ i, ℓ.G.abs v (σ (y a i)) = 1 then 0 else ℓ.τ v)
  have read := (ℓ.integral (g := g) ctrl (fun v => by
    unfold c g
    rw [Hom.pull_apply, gain_apply, ← Finset.sup'_univ_eq_ciSup]
    exact .sup' _ fun a _ =>
      (ℓ.val_under σ ev h v (J a)).sub (ℓ.penalty_read σ ev h v (y a) (hy a)))).2
  change ∫ v, g v ∂ℓ.G.μ ≤ 0
  rw [← read.eq, read.modest.st_div_nonpos_iff ℓ.unlimited.pos]
  simpa only [c, Hom.mean_pull] using hJ

omit h

public lemma jac [Countable E] (r : RationalLogJacobianBound M)
    (bd : ∀ x, Modest H (M.height (φ x))) : ℓ.Jac := by
  intro L _ _ σ ev h k _ _ _ hk hai
  have : Countable L := σ.injective.countable
  have stp := ℓ.steps σ ev h
  refine ⟨stp, logJac_rat (k := k) _ _ ?_ stp ?_⟩
  · refine .of_forall fun v x => ℓ.trivial (σ (algebraMap k L x)) ?_ v
    rw [h, Hom.height_map]
    exact hk x
  intro F I _ _ x hx hx' b A _ _ y hy hj
  let u := F.val.toRingHom
  let J a := b.det (fun i => OAI.NumberTheory.Vojta.Geometry.dlog k (y a i))
  refine ℓ.gain_transfer (σ.comp u) (ev.comp u) (fun z => h (u z)) J y hy
    (r H ℓ.unlimited _ ?_ ?_ x hx ?_ hx' b y J (fun _ => rfl) hj)
  · intro z
    change ev (F.val (algebraMap k F z)) ∈ _
    rw [F.val.commutes]
    exact hk z
  · intro z
    have hm := bd (σ (u z))
    rw [h, Hom.height_map] at hm
    exact hm
  · exact hai (F.val ∘ x) (hx.map' F.val.injective)

end Limit

/-- Rational log-Jacobian bound implies existence of arithmetic limits
with Jacobian control; uses a finite transferred theory and saturation. -/
@[expose] public def hasLimits : Event fun M : ManySortedModel C =>
    ∀ [M.Basic] [M.NumberFieldTheory N] [M.NumberFieldTheory .rat] [M.NFHom .rat N], RationalLogJacobianBound M → HasLimits M N :=
  ((saturated C).and (Build.extra N)).mono <| by
    rintro M ⟨_, X⟩ _ _ _ _ r E _ _ H φ h bd
    obtain ⟨ℓ⟩ := Build.exists_limit X φ h bd
    exact ⟨ℓ, ℓ.jac r bd⟩

end OAI.NumberTheory.EffectiveVojta.Transfer
end

end

section
-- merged from OAI.NumberTheory.EffectiveVojta.Transfer.Northcott

/-!
# Bounded heights

If N is Galois of bounded degree (with a `Symmetry`), the subfield of
bounded height elements in `M.ty N` has G-invariants of bounded height
in the internal rationals, hence genuinely rational by an explicit bound.
So all bounded height elements are algebraic.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer
open ManySortedModel

universe u
variable {C : Type u}

namespace Northcott

def Rational (M : ManySortedModel C) [M.Basic] : Prop :=
  ∀ q : M.Q, Limited (M.height q) → ∃ r : ℚ, q = r

def rational (C : Type u) : Event fun M : ManySortedModel C => ∀ [M.Basic], Rational M := by
  at_generic M =>
  intro _ q hq
  have h : ∃ a b : M.N,
      M.ofNat a ≤ M.exp (M.height q) ∧ M.ofNat b ≤ M.exp (M.height q) ∧
      |q| = M.ofNat a / M.ofNat b := by
    transfer
    intro c q
    rw [OAI.NumberTheory.Transcendence.Arith.height_eq, Module.finrank_self, Nat.cast_one, div_one,
      Rat.logHeight₁_eq_log_max, Real.exp_log]
    · refine ⟨q.num.natAbs, q.den, Nat.cast_le.mpr (le_max_left _ _),
        Nat.cast_le.mpr (le_max_right _ _), ?_⟩
      change |q| = _
      rw [Rat.abs_def, Rat.divInt_eq_div]
      simp
    · exact Nat.cast_pos.mpr (q.den_pos.trans_le (le_max_right _ _))
  obtain ⟨a, b, ha, hb, he⟩ := h
  obtain ⟨a, rfl⟩ := M.exists_natCast_of_limited (hq.exp.of_le (M.ofNat_nonneg _) ha)
  obtain ⟨b, rfl⟩ := M.exists_natCast_of_limited (hq.exp.of_le (M.ofNat_nonneg _) hb)
  simp only [ofNat_natCast] at he
  let r : ℚ := a / b
  have hr : |q| = r := by simp only [r, Rat.cast_div, Rat.cast_natCast, he]
  rcases abs_choice q with h | h
  · exact ⟨r, h.symm.trans hr⟩
  · exact ⟨-r, by rw [Rat.cast_neg, ← hr, h, neg_neg]⟩

variable (F : Fam C) [∀ c, Field (F c)] [∀ c, NumberField (F c)]
variable (N : Fam C) [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N]
variable {F N} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory F] [M.NumberFieldTheory N] [M.NumberFieldTheory .rat]
variable [M.NFHom F N] [M.NFHom .rat N]

lemma algebraic (h : Rational M) (S : Symmetry F N M)
    (x : M.ty F) (hx : Limited (M.height x)) : IsAlgebraic ℚ x := by
  let B := M.limitedField N
  have : IsInvariantSubfield S.G B := by
    constructor
    intro g y hy
    change Limited (M.height _)
    rw [S.height_smul]
    exact hy
  let L := FixedPoints.subfield S.G B
  have : Module.Finite ℚ L := by
    refine Module.Finite.of_surjective (Algebra.linearMap ℚ L) ?_
    intro y
    obtain ⟨q, eq⟩ := (S.fixed y.val.val).mp (fun g => congrArg Subtype.val (y.property g))
    obtain ⟨r, rfl⟩ := h q (by rw [← (M.ratHom N).height_map, eq]; exact y.val.property)
    refine ⟨r, (B.subtype.comp L.subtype).injective ?_⟩
    change (B.subtype.comp L.subtype) (r : L) = y.val.val
    change (M.ratHom N).map r = _ at eq
    rw [← eq, map_ratCast, map_ratCast]
  have : Module.Finite ℚ B := Module.Finite.trans L _

  have y : S.e 1 x ∈ B := by
    change Limited (M.height _)
    rwa [(S.e 1).height_map]
  refine (isAlgebraic_algHom_iff (S.e 1).map.toRatAlgHom (S.e 1).injective).mp ?_
  exact (isAlgebraic_algHom_iff B.subtype.toRatAlgHom B.subtype.injective).mpr
    (Algebra.IsAlgebraic.isAlgebraic (⟨_, y⟩ : B))

end Northcott
end OAI.NumberTheory.EffectiveVojta.Transfer
end
end

end

section
-- merged from OAI.NumberTheory.EffectiveVojta.Transfer.PrimeMarkers

/-!
# Marking primes

As in `OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.MarkedPrimes`, use a single auxiliary rational to mark
finite places where any of a finite number of tests fails. Here the
number of tests is external. Transfer a step adding one more test.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer
open ManySortedModel

universe u
variable {C : Type u}

variable (N : Fam C) [∀ c, Field (N c)] [∀ c, NumberField (N c)]

/-- Existence of a rational marker for any finite family of tests,
of modest height provided all tests are of modest height. -/
def Markers (M : ManySortedModel C) [M.Basic] : Prop :=
  ∀ (H : M.R) {I : Type} [Finite I] (x : I → M.ty N), (∀ i, Modest H (M.height (x i))) →
  ∃ r : M.Q, Modest H (M.height (M.ratHom N r)) ∧
    ∀ (v : M.Place N), 0 < v.logP → ∀ i, M.logAbs (x i) v ≠ 0 →
      M.logAbs (M.ratHom N r) v = -v.logP

namespace Markers

def step : Event fun M : ManySortedModel C =>
    ∀ a b : M.ty N, ∃ r : M.Q,
      M.height (M.ratHom N r) ≤ M.ofNat (M.degree N) * (2 * (M.height a + M.height b)) ∧
      ∀ (v : M.Place N), 0 < v.logP →
        (M.logAbs a v ≠ 0 ∨ M.logAbs b v ≠ 0) →
        M.logAbs (M.ratHom N r) v = -v.logP := by
  transfer
  intro c a b
  obtain ⟨r, -, hr, hh⟩ := OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.exists_marker ![a, b]
  refine ⟨r, ?_⟩
  rw [map_natCast]
  refine ⟨by simpa [Fin.sum_univ_two] using hh, ?_⟩
  rintro (_ | v) hP h
  · change 0 < Real.log ((0 : ℕ) : ℝ) at hP
    simp at hP
  change Real.log (v.abv r) = -Real.log (v.resPrime.val : ℝ)
  rcases hr v with ⟨_, hunit⟩ | hm
  · have he (i) : Real.log (v.abv (![a, b] i)) = 0 := by
      by_cases hn : ![a, b] i = 0
      · rw [hn, map_zero, Real.log_zero]
      · rw [hunit i hn, Real.log_one]
    exact (h.elim (· (he 0)) (· (he 1))).elim
  · rw [hm, Real.log_inv]

end Markers

def markers : Event fun M : ManySortedModel C => ∀ [M.Basic] [M.NumberFieldTheory N],
    (∃ n : ℕ, M.degree N ≤ n) → Markers N M := by
  event_upwards [Markers.step N] with M hstep
  rintro _ _ ⟨n, hn⟩ H I _ x hx
  have hd : Limited (M.ofNat (M.degree N) : M.R) := by
    obtain ⟨k, hk⟩ := M.exists_natCast_of_le hn
    rw [hk, M.ofNat_natCast]
    exact Limited.natCast k

  suffices h : ∀ s : Finset I, ∃ r : M.Q, Modest H (M.height (M.ratHom N r)) ∧
      ∀ (v : M.Place N), 0 < v.logP → ∀ i ∈ s, M.logAbs (x i) v ≠ 0 →
        M.logAbs (M.ratHom N r) v = -v.logP by
    let := Fintype.ofFinite I
    simpa only [Finset.mem_univ, forall_true_left] using h Finset.univ
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, fun _ _ _ hi => (Finset.notMem_empty _ hi).elim⟩
    rw [M.ratHom_apply, M.ofRat_zero, M.height_zero]
    exact .zero
  | @insert i s _ ih =>
    obtain ⟨r, hr, hm⟩ := ih
    obtain ⟨r', hr', hm'⟩ := hstep (x i) (M.ratHom N r)
    refine ⟨r', (hd.mul_modest ((Limited.ofNat 2).mul_modest
      ((hx i).add hr))).of_le (M.height_nonneg _) hr', ?_⟩
    intro v hv j hj hj'
    apply hm' v hv
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Or.inl hj'
    · right
      rw [hm v hv j hj hj']
      exact neg_ne_zero.mpr hv.ne'

end OAI.NumberTheory.EffectiveVojta.Transfer
end
end

end

section
-- merged from OAI.NumberTheory.EffectiveVojta.Transfer.NumberFieldJacobianBound

/-!
# From globally valued fields to the number-field Jacobian inequality

The local valuation estimate on conjugate fields and the arithmetic
limit bound the mean gain by the root discriminant term.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Transfer
open ManySortedModel

universe u
variable {C : Type u}
open OAI.NumberTheory.Vojta.Geometry MeasureTheory
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian (tests)

variable (F : Fam C) [∀ c, Field (F c)] [∀ c, NumberField (F c)]
variable (N : Fam C) [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N]

variable {F N} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory F] [M.NumberFieldTheory N]
variable (S : Symmetry F N M)

section
variable {K I A : Type} [Field K] {H : M.R} (ev : K →+* M.ty F)
variable (W : Packet S.G K) (φ : W.E →+* M.ty N)
variable (hact : ∀ (g : S.G) x, φ (g • x) = g • φ x)
variable (heval : ∀ g x, φ (W.θ g x) = S.e g (ev x))

include hact heval in
/-- If z in E is fixed by the pointwise stabilizer of one of the copies
of K, then its image lands in the corresponding copy of `*F`. -/
private lemma lift (g : S.G) (z : W.E)
    (h : ∀ j : S.G, (∀ x, j • W.θ g x = W.θ g x) → j • z = z) :
    ∃ b, φ z = S.e g b := by
  refine (S.lift g (φ z) ?_).imp (fun _ => Eq.symm)
  intro j hj
  rw [← hact, h j]
  intro x
  apply φ.injective
  rw [hact, heval, hj]

variable (ℓ : Limit H φ)

include heval in
/-- In a valuation where some test has nonzero log in the limit,
some test also has nonzero log in N. -/
private lemma dirty (f : I → K) (v : ℓ.V)
    (h : ¬ ∀ a, Real.log (ℓ.G.abs v (tests (fun g i => W.θ g (f i)) a)) = 0) :
    ∃ a, M.logAbs (tests (fun g i => S.e g (ev (f i))) a) (ℓ.spot v) ≠ 0 := by
  obtain ⟨a, ha⟩ := not_forall.mp h
  have e : φ (tests (fun g i => W.θ g (f i)) a) =
      tests (fun g i => S.e g (ev (f i))) a := by
    rcases a with ⟨g, i⟩ | ⟨g, j, i⟩ <;> simp only [tests, map_sub, heval]
  exact ⟨a, fun hz => ha (by rw [← (ℓ.val v _).eq, e, hz, zero_div, st_zero])⟩

variable (F) in
/-- Clip ramification, to ensure density control, without clipping at marked places. -/
private def clipped (r : M.Q) : M.Cost F :=
  M.ram F ⊓ |M.logAbs (M.ratHom F r)|

private lemma clipped_nonneg (r : M.Q) : 0 ≤ clipped F r :=
  le_inf M.ram_nonneg (abs_nonneg _)

variable [M.NFHom F N] (r : M.Q) (t : W.L)
variable (ht : φ (algebraMap W.L W.E t) = M.ratHom N r)
variable [Fintype I]

include hact heval ht in
private lemma covers (g : S.G) (v : ℓ.V) (f : I → K) {p : ℝ}
    (marks : ∀ (w : M.Place N), 0 < w.logP →
      ∀ a, M.logAbs (tests (fun j i => S.e j (ev (f i))) a) w ≠ 0 →
        M.logAbs (M.ratHom N r) w = -w.logP)
    (price : ReadAt (ℓ.scale v)
      ((clipped F r) ((S.e g).comap (ℓ.spot v)) +
        penalty (ev ∘ f) ((S.e g).comap (ℓ.spot v))) p) :
    W.Covers (ℓ.G.abs v) (ℓ.τ v) g f p := by
  let w := ℓ.spot v
  let u := (S.e g).comap w
  have hzero := ReadAt.zero price.scale_pos
  refine ⟨hzero.mono price (add_nonneg (Cost.nonneg_iff.mp (clipped_nonneg r) u)
    (Cost.nonneg_iff.mp (penalty_nonneg (ev ∘ f)) u)), fun pos dirtyChart => ?_⟩
  obtain ⟨a, ha⟩ := dirty S ev W φ heval ℓ f v dirtyChart
  have step : ReadAt _ w.logP _ := ℓ.step v pos
  have marked := marks w (hzero.lt step pos) a ha
  -- No clipping.
  have P : u.logP = w.logP := (S.e g).logP_comap w
  have clip : clipped F r u = M.ram F u := by
    rw [clipped, Cost.inf_apply, Cost.abs_apply, (S.e g).logAbs_comap w, S.e_rat, marked,
      abs_neg, ← P, abs_of_nonneg u.logP_nonneg, inf_eq_left, ← M.ram_add_step]
    exact le_add_of_nonneg_right u.step_nonneg
  rw [clip] at price
  refine ⟨⟨t, ?_⟩, fun i hi => step.mono price ?_, fun z hz hlt => ?_⟩
  · -- Marker gives a uniformizer.
    rw [← (ℓ.val v _).eq, ht, marked, ← step.neg.eq]
  · -- Nonunit coordinate: total payment is a full logP.
    rw [penalty_apply, ite_eq_right fun hu => hi (by rw [← (ℓ.val v _).eq, heval,
      ← (S.e g).logAbs_comap w, ← Function.comp_apply (f := ev), hu i, zero_div, st_zero]),
      M.ram_add_step, P]
  · -- Round in F's value group.
    obtain ⟨b, hb⟩ := lift S ev W φ hact heval g z hz
    have read := ℓ.val v z
    rw [hb, ← (S.e g).logAbs_comap w] at read
    exact read.mono price ((u.logAbs_lt_round b ((read.lt step hlt).trans_eq P.symm)).trans
      (le_add_of_nonneg_right (Cost.nonneg_iff.mp (penalty_nonneg (ev ∘ f)) u)))

variable [CharZero K] [DecidableEq I] [Fintype A] [Nonempty A]

include hact heval ht in
private lemma bound
    (hs : (ArithmeticLimit.restrict ℓ.G (algebraMap W.L W.E)).Steps ℓ.τ)
    (hj : (ArithmeticLimit.restrict ℓ.G (algebraMap W.L W.E)).LogJac ℚ ℓ.τ)
    (b : Module.Basis I K Ω[K⁄ℚ]) (f : A → I → K) (J : A → K)
    (hf : ∀ a i, f a i ≠ 0)
    (hJ : ∀ a, J a = b.det (fun i => dlog ℚ (f a i)))
    (hn : ∀ a, J a ≠ 0)
    (hm : ∀ a (w : M.Place N), 0 < w.logP →
      ∀ k, M.logAbs (tests (fun j i => S.e j (ev (f a i))) k) w ≠ 0 →
        M.logAbs (M.ratHom N r) w = -w.logP) :
    Minor H (M.mean (gain (ev ∘ J) (fun a => ev ∘ f a)) - M.disc F) := by
  -- Cost on F, pulled over to N in one copy for each group element.
  have ctrl g : Controlled ℓ.scl
      ((S.e g).pull (clipped F r - gain (ev ∘ J) (fun a => ev ∘ f a))) := by
    rw [Hom.pull_sub]
    refine ((Hom.pull_abs (S.e g) _).symm ▸ (ℓ.ctrl_pull_logAbs (S.e g) ⟨_, ht.trans
      (S.e_rat g r).symm⟩).abs).of_le ?_ ((S.e g).pull_mono inf_le_right) |>.sub
      (ℓ.ctrl_pull_gain _ (fun a => ⟨_, heval g _⟩) (fun a i => ⟨_, heval g _⟩))
    exact (S.e g).pull_zero ▸ (S.e g).pull_mono (clipped_nonneg r)
  choose d hd using fun g => ℓ.exists_read (ctrl g)
  -- These costs suffice: choose a maximizing chart in each copy.
  have cover g v : ∃ a, W.Covers (ℓ.G.abs v) (ℓ.τ v) g (f a)
      (d g v + Real.log (ℓ.G.abs v (W.θ g (J a)))) := by
    obtain ⟨a, ha⟩ := exists_chart (ev ∘ J) (fun a => ev ∘ f a) ((S.e g).comap (ℓ.spot v))
    refine ⟨a, covers S ev W φ hact heval ℓ r t ht g v _ (hm a) ?_⟩
    have hp := (hd g v).add (ℓ.val v (W.θ g (J a)))
    rwa [heval, ← Hom.logAbs_comap, Hom.pull_apply, Cost.sub_apply, ha,
      Function.comp_apply, sub_sub_eq_add_sub, sub_add_cancel] at hp
  obtain ⟨g, hg⟩ := W.pay ℓ.G ℓ.τ ℓ.trivial_rat hs hj b f J hf hJ hn d
    (fun g => (ℓ.integral (ctrl g) (hd g)).1) cover
  -- Nonnegative integral hence nonnegative mean up to little-o.
  have hm := Hom.mean_pull (S.e g) _ ▸ (ℓ.integral (ctrl g) (hd g)).2.neg
  refine ((hm.modest.st_div_nonpos_iff ℓ.unlimited.pos).mp
    (hm.eq.trans_le (neg_nonpos.mpr hg))).of_le ?_
  simpa [mean_sub] using sub_le_sub_left ((M.mean_mono inf_le_left).trans M.mean_ram_le) _

end

variable [M.NumberFieldTheory .rat] [M.NFHom F N] [M.NFHom .rat N]

/-- Jacobian inequality assuming Symmetry, Markers and Limits.
The first two need only be supplied in case of bounded degree. -/
public theorem numberFieldJacobianBound_of_limits
    (h : (∃ n : ℕ, M.degree F ≤ n) → Nonempty (Symmetry F N M) ∧ Markers N M)
    (hl : HasLimits M N) : NumberFieldJacobianBound M F := by
  intro hdeg H hH K _ _ _ ev hht I _ _ b A _ _ f hf J hJ hn
  obtain ⟨⟨S⟩, marks⟩ := h hdeg
  let B := M.modestField N hH
  let θ (g) := (S.e g).map.comp ev
  have hb g x : θ g x ∈ B := show Modest H (M.height (S.e g (ev x))) from
    Hom.height_map (S.e g) (ev x) ▸ hht x
  have hk q (hq : q ∈ M.smallField .rat hH) : M.ratHom N q ∈ B := show Modest H (M.height _) from
    Hom.height_map (M.ratHom N) q ▸ Little.modest hq

  -- Mark places where any chart test fails.
  let y := fun z : A × _ => tests (fun g i => θ g (f z.1 i)) z.2
  have hy : ∀ z, y z ∈ B := by
    rintro ⟨a, ⟨g, i⟩ | ⟨g, j, i⟩⟩
    exacts [hb g _, B.sub_mem (hb g _) (hb j _)]
  obtain ⟨r, hr, marked⟩ := marks H y hy

  -- Take limit on a finitely generated, G-stable field containing
  -- marker and conjugates, with good algebraic independence.
  obtain ⟨W, φ, ψ, hφ, hact, heval, hψ, ⟨t, ht⟩, hai⟩ :=
    exists_packet (M.ratHom N).map S.fixed θ (fun g j x => S.smul_e g j (ev x)) B hb _ hk r hr
  obtain ⟨ℓ, jac⟩ := hl H φ hH hφ
  obtain ⟨hs, hj⟩ := jac (algebraMap W.L W.E) ψ (fun x => (hψ x).symm) (fun x => x.property) hai

  exact bound S ev W φ hact heval ℓ r t (ht ▸ (hψ t).symm) hs hj b f J hf hJ hn
    (fun a w hw z => marked w hw (a, z))

end OAI.NumberTheory.EffectiveVojta.Transfer
end

end

/-!
# Transferring the Jacobian and bounded height estimates

Starting with the integer Jacobian bound, form the rational estimate and
its limit in a Galois extension. Descent gives the Jacobian estimate
over the internal number field. Galois invariance also reduces the
bounded height assertion to the rational case.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer

open ManySortedModel

/-- From the integer Jacobian estimate to transfer. -/
def transfer_of_integerJacobianBound (h : Jacobian.IntegerJacobianBound) : ArithmeticEvent := by
  intro C F _ _
  let X := Extension.chosen F
  event_upwards [X.bounded, nf .rat, nf X.N, nfHom F X.N, nfHom .rat X.N,
    Galois.symmetry F X.N, markers X.N, Northcott.rational C,
    rationalLogJacobianBound h, hasLimits X.N]
    with M hb _ _ _ _ sym marker rat jac limits
  intro _ _
  have symm (hd : ∃ n : ℕ, M.degree F ≤ n) := sym (hb hd)
  constructor
  · exact numberFieldJacobianBound_of_limits (fun hd => ⟨symm hd, marker (hb hd)⟩) (limits jac)
  · intro hd
    obtain ⟨S⟩ := symm hd
    exact Northcott.algebraic rat S

end OAI.NumberTheory.EffectiveVojta.Transfer
