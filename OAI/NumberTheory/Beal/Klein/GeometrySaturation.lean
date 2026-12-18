module

public import OAI.NumberTheory.Beal.Klein.GeometryChart
public import OAI.NumberTheory.Beal.Klein.Linear
import Mathlib.Tactic.LinearCombination
public import OAI.NumberTheory.Beal.Klein.Definitions
public import OAI.NumberTheory.Beal.Klein.Theory
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import OAI.NumberTheory.Beal.Klein.Lattice
import Mathlib.Tactic.NormNum.Prime
public import OAI.NumberTheory.Beal.Klein.Params

section
-- merged from OAI.NumberTheory.Beal.Klein.GeometryFibre

/-!
## Reduction identities

Part of the finite exclusion of (3,4,7).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Geo
set_option autoImplicit false
open scoped Classical

open Phys Vec Mat

/-- Physical invariants as a polynomial map. -/
@[expose] def data {R : Type} [CommRing R] (v : Vec R) : Vec R := ⟨K v, h v, T v⟩

section
variable {R R' : Type} [CommRing R] [CommRing R']

lemma K_scale (s : R) (v : Vec R) : K (v.scale s) = s^4 * K v := by
  simp [K]
  ring

lemma h_scale (s : R) (v : Vec R) : h (v.scale s) = s^6 * h v := by
  simp [h]
  ring

lemma T_scale (s : R) (v : Vec R) : T (v.scale s) = s^14 * T v := by
  have hC : C (v.scale s) = (C v).scale (s^2) := by
    ext <;> simp [C, ofSymm] <;> ring
  have hG : G (v.scale s) = (G v).scale (s^5) := by
    ext <;> simp [G] <;> ring
  simp only [T, hC, hG, adj_scale, scale_mulVec, mulVec_scale, scale_dot, dot_scale]
  ring

attribute [local simp] map_ofNat

lemma map_data (f : R →+* R') (v : Vec R) : (data v).map f = data (v.map f) := by
  simp [data, K, h, T, G, C, adj, transpose, ofSymm, Vec.dot, mulVec, cross, Vec.map]

lemma map_det (f : R →+* R') (A : Mat R) : f A.det = (A.map f).det := by
  simp [det, Vec.dot, cross]

lemma map_Hbar (f : R →+* R') (P r E : R) :
    f (Hbar P r E) = Hbar (f P) (f r) (f E) := by
  simp [Hbar, cubic]

lemma map_Sbar (f : R →+* R') (P r E : R) :
    f (Sbar P r E) = Sbar (f P) (f r) (f E) := by
  simp [Sbar]

end

/-- Vanishing at a point with a zero coordinate forces the zero vector. -/
lemma nonzero_coords {R : Type} [Field R] {v : Vec R} (hv : data v = 0) (hne : v ≠ 0) :
    v.x ≠ 0 ∧ v.y ≠ 0 ∧ v.z ≠ 0 := by
  have hK : K v = 0 := congrArg Vec.x hv
  have hT : T v = 0 := congrArg Vec.z hv
  rcases v with ⟨x,y,z⟩
  clear hv
  change x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0
  by_contra hc
  have h : (y=0 ∧ z=0) ∨ (x=0 ∧ z=0) ∨ (x=0 ∧ y=0) := by
    simp only [K] at hK
    by_cases hx : x=0 <;> by_cases hy : y=0 <;>
      simp_all
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [T, G, C, ofSymm, adj, transpose, mulVec, Vec.dot, cross] at hT <;>
    apply hne <;> ext <;> simp_all

/-- In characteristic 7 any common zero has z = 4x. -/
lemma line {R : Type} [Field R] (hc : (7:R) = 0) {v : Vec R}
    (hv : data v = 0) : v.z = 4 * v.x := by
  by_cases hne : v = 0
  · simp [hne]
  have ⟨hx,_,hz⟩ := nonzero_coords hv hne
  let z := v.x⁻¹ * v.z
  let b := (v.x⁻¹ * v.y)/z^3
  have hz0 : z ≠ 0 := mul_ne_zero (inv_ne_zero hx) hz
  have hv' : v.scale v.x⁻¹ = ⟨1,b*z^3,z⟩ := by
    ext <;> simp [b, hx, hz0]
    rfl
  have hk : K v = 0 := congrArg Vec.x hv
  have hh : h v = 0 := congrArg Vec.y hv
  have hs := K_scale v.x⁻¹ v
  rw [hk, mul_zero, hv', K_chart] at hs
  have he := (mul_eq_zero.mp hs).resolve_left (pow_ne_zero 3 hz0)
  have hc' := h_chart b z
  rw [he, ← hv', h_scale, hh, mul_zero, mul_zero] at hc'
  have hH := (mul_eq_zero.mp hc'.symm).resolve_left (neg_ne_zero.mpr hz0)
  have hb : b = 2 := by
    have : (b-2)^3 = 0 := by
      unfold H at hH
      linear_combination hH - (2*b^2-b+1)*hc
    exact sub_eq_zero.mp (by simpa using this)
  have hz4 : z = 4 := by
    rw [hb] at he
    have : (z-4)^7 = 0 := by
      clear * - hc he
      grind only
    exact sub_eq_zero.mp (by simpa using this)
  rwa [show z = v.z / v.x by simp [z, div_eq_mul_inv, mul_comm], div_eq_iff hx] at hz4

end OAI.NumberTheory.Beal.Klein.Geo
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Klein.GeometryVal

/-!
## Reduction at a valuation

Part of the finite exclusion of (3,4,7).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Geo
set_option autoImplicit false
open scoped Classical

open IsLocalRing

variable (V : ValuationSubring ℝ)
local notation "ν" => V.valuation

@[expose] def size (x : Vec ℝ) := max (ν x.x) (max (ν x.y) (ν x.z))

lemma valCast (n : ℤ) : ν (n:ℝ) ≤ 1 :=
  (V.valuation_le_one_iff _).mpr (intCast_mem V n)

lemma size_le {x : Vec ℝ} {s : V.ValueGroup} :
    size V x ≤ s ↔ ν x.x ≤ s ∧ ν x.y ≤ s ∧ ν x.z ≤ s := by
  simp [size]

lemma size_lt {x : Vec ℝ} {s : V.ValueGroup} :
    size V x < s ↔ ν x.x < s ∧ ν x.y < s ∧ ν x.z < s := by
  simp [size]

lemma size_scale (s : ℝ) (x : Vec ℝ) : size V (x.scale s) = ν s * size V x := by
  simp [size, mul_max]

lemma size_data_scale {s : ℝ} (hs : ν s ≤ 1) (x : Vec ℝ) :
    size V (data (x.scale s)) ≤ ν s * size V (data x) := by
  simp only [size, data, K_scale, h_scale, T_scale, map_mul, map_pow, mul_max]
  refine max_le_max ?_ (max_le_max ?_ ?_)
  all_goals
    exact mul_le_mul_of_nonneg_right (pow_le_of_le_one zero_le hs (by decide)) zero_le

lemma size_add {x y : Vec ℝ} (hx : size V x ≤ 1) (hy : size V y ≤ 1) :
    size V (x+y) ≤ 1 := by
  rw [size_le] at *
  exact ⟨(V.valuation.map_add ..).trans (max_le hx.1 hy.1),
    (V.valuation.map_add ..).trans (max_le hx.2.1 hy.2.1),
    (V.valuation.map_add ..).trans (max_le hx.2.2 hy.2.2)⟩

lemma res_zero (a : V) :
    IsLocalRing.residue V a = 0 ↔ ν (V.subtype a) < 1 :=
  (residue_eq_zero_iff a).trans (V.valuation_lt_one_iff a)

lemma size_in {x : Vec ℝ} :
    size V x ≤ 1 ↔ ∃ x' : Vec V, x'.map V.subtype = x := by
  rw [size_le]
  constructor
  · rintro ⟨hx,hy,hz⟩
    exact ⟨⟨⟨_, (V.valuation_le_one_iff _).mp hx⟩,
      ⟨_, (V.valuation_le_one_iff _).mp hy⟩,
      ⟨_, (V.valuation_le_one_iff _).mp hz⟩⟩, rfl⟩
  · rintro ⟨x',rfl⟩
    exact ⟨V.valuation_le_one x'.x, V.valuation_le_one x'.y, V.valuation_le_one x'.z⟩

lemma size_res (x : Vec V) :
    x.map (IsLocalRing.residue V) = 0 ↔ size V (x.map V.subtype) < 1 := by
  simp only [Vec.ext_iff, Vec.map_x, Vec.map_y, Vec.map_z, Vec.zero_x, Vec.zero_y, Vec.zero_z,
    size_lt, res_zero]

lemma size_data {x : Vec ℝ} (hx : size V x ≤ 1) : size V (data x) ≤ 1 := by
  obtain ⟨x',rfl⟩ := (size_in V).mp hx
  rw [← map_data]
  exact (size_in V).mpr ⟨data x', rfl⟩

lemma res_data (x : Vec V) :
    data (x.map (IsLocalRing.residue V)) = 0 ↔ size V (data (x.map V.subtype)) < 1 := by
  rw [← map_data, size_res, map_data]

lemma unit_coords {x : Vec ℝ} (hx : size V x = 1) (hd : size V (data x) < 1) :
    ν x.x = 1 ∧ ν x.y = 1 ∧ ν x.z = 1 := by
  obtain ⟨x',rfl⟩ := (size_in V).mp hx.le
  have hn := nonzero_coords ((res_data V x').mpr hd)
    (mt (size_res V x').mp (not_lt.mpr hx.ge))
  have eq (a : V) (ha : IsLocalRing.residue V a ≠ 0) : ν (V.subtype a) = 1 :=
    le_antisymm (V.valuation_le_one a) (le_of_not_gt (mt (res_zero V a).mpr ha))
  exact ⟨eq _ hn.1, eq _ hn.2.1, eq _ hn.2.2⟩

lemma val_cubic {a b c r : ℝ} (ha : ν a ≤ 1) (hb : ν b ≤ 1) (hc : ν c ≤ 1)
    (h : ν (cubic a b c r) ≤ 1) : ν r ≤ 1 := by
  by_contra! hn
  have h3 : 1 < ν r ^ 3 := one_lt_pow₀ hn (by decide)
  have h1 : ν (a*r^2) < ν r ^ 3 := by
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' ha).trans_lt (pow_lt_pow_right₀ hn (by decide))
  have h2 : ν (b*r) < ν r ^ 3 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left' hb).trans_lt
      (by simpa only [pow_one] using pow_lt_pow_right₀ hn (by decide : 1 < 3))
  rw [cubic, add_assoc, add_assoc, V.valuation.map_add_eq_of_lt_left, map_pow] at h
  · exact h3.not_ge h
  · rw [map_pow]
    exact (V.valuation.map_add ..).trans_lt (max_lt h1
      ((V.valuation.map_add ..).trans_lt (max_lt h2 (hc.trans_lt h3))))

lemma val_P {P : ℝ} (hP : P^3 = 7) : ν P ≤ 1 := by
  by_contra! hn
  have h := one_lt_pow₀ hn (by decide : 3 ≠ 0)
  rw [← map_pow, hP] at h
  exact h.not_ge (by simp)

lemma res_bezout {P E r : ℝ} (hP : P^3 = 7) (hE : ν E < 1)
    (hH : ν (Hbar P r E) < 1) (hS : ν (Sbar P r E) < 1) : False := by
  have hp := val_P V hP
  have hp' : P ∈ V := (V.valuation_le_one_iff _).mp hp
  have he' : E ∈ V := (V.valuation_le_one_iff _).mp hE.le
  have hr : ν r ≤ 1 := by
    unfold Hbar at hH
    refine val_cubic V ?_ ?_ ?_ hH.le
    all_goals
      rw [V.valuation_le_one_iff]
      repeat' first
        | assumption
        | apply sub_mem
        | apply add_mem
        | apply mul_mem
        | apply pow_mem
        | exact one_mem _
        | exact ofNat_mem _ _
  let p : V := ⟨P, hp'⟩
  let e : V := ⟨E, he'⟩
  let r' : V := ⟨r, (V.valuation_le_one_iff _).mp hr⟩
  let f := IsLocalRing.residue V
  have hp3 : p^3 = 7 := V.subtype_injective (by rwa [map_pow, map_ofNat])
  have he : f e = 0 := (res_zero V _).mpr hE
  obtain ⟨a, b, hab⟩ := bezout (f p) (f r') (by rw [← map_pow, hp3, map_ofNat])
  have hh : f (Hbar p r' e) = 0 :=
    (res_zero V _).mpr (by rw [map_Hbar]; exact hH)
  have hs : f (Sbar p r' e) = 0 :=
    (res_zero V _).mpr (by rw [map_Sbar]; exact hS)
  rw [map_Hbar, he] at hh
  rw [map_Sbar, he] at hs
  simp [hh, hs] at hab

end OAI.NumberTheory.Beal.Klein.Geo
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Klein.GeometryValInteger

/-!
## Integrality tests

Part of the finite exclusion of (3,4,7).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Geo
set_option autoImplicit false
open scoped Classical

lemma exists_val {p : ℕ} (hp : p.Prime) :
    ∃ V : ValuationSubring ℝ, V.valuation (p:ℝ) < 1 := by
  let R := (⊥ : Subring ℝ)
  have hI : Ideal.span {(p:R)} ≠ ⊤ := by
    intro he
    obtain ⟨a, ha⟩ := isUnit_iff_exists_inv.mp (Ideal.span_singleton_eq_top.mp he)
    obtain ⟨n, hn⟩ := Subring.mem_bot.mp a.2
    have hs : (p:ℝ)*(n:ℝ) = 1 := by
      rw [hn]
      have h := congrArg R.subtype ha
      rw [map_mul, map_natCast, map_one] at h
      exact h
    exact (Nat.prime_iff_prime_int.mp hp).not_isUnit
      (isUnit_iff_exists_inv.mpr ⟨n, by exact_mod_cast hs⟩)
  obtain ⟨V, _, h⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  exact ⟨V, V.mem_nonunits_iff.mp (h ⟨(p:R), Ideal.subset_span rfl, map_natCast ..⟩)⟩

variable (V : ValuationSubring ℝ)
local notation "ν" => V.valuation

lemma unit_of_coprime {p n : ℤ} (hv : ν (p:ℝ) < 1) (hc : IsCoprime p n) : ν (n:ℝ) = 1 := by
  obtain ⟨a,b,hab⟩ := hc
  refine le_antisymm (valCast V n) ?_
  by_contra! hn
  have ha : ν ((a:ℝ)*(p:ℝ)) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left' (valCast V a)).trans_lt hv
  have hb : ν ((b:ℝ)*(n:ℝ)) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left' (valCast V b)).trans_lt hn
  have h := (V.valuation.map_add ..).trans_lt (max_lt ha hb)
  rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_add, hab, Int.cast_one, map_one] at h
  exact lt_irrefl _ h

lemma dvd_of_small {p : ℕ} (hp : p.Prime) (hv : ν (p:ℝ) < 1)
    {n : ℤ} (hn : ν (n:ℝ) < 1) : (p:ℤ) ∣ n := by
  by_contra h
  exact hn.ne (unit_of_coprime V (by simpa using hv)
    ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr h))

lemma val_prime {p q : ℕ} (hp : p.Prime) (hv : ν (p:ℝ) < 1)
    (hq : q.Prime) (hne : p ≠ q) : ν (q:ℝ) = 1 := by
  by_contra h
  have hn : ν (q:ℝ) < 1 :=
    lt_of_le_of_ne (by simp) h
  have hd := dvd_of_small V hp hv (n := (q:ℤ)) (by simpa using hn)
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (by exact_mod_cast hd))

lemma denom_step {p : ℕ} (hp : p.Prime) {d : ℤ} (h : (p:ℤ)*d ≠ 0) :
    d.natAbs < ((p:ℤ)*d).natAbs := by
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt
    (Int.natAbs_pos.mpr (right_ne_zero_of_mul h))

/-- Rational x is integral if p*x reduces to zero at valuations above p, for every p. -/
lemma isZ {x : ℝ}
    (hq : ∃ d : ℤ, d ≠ 0 ∧ IsZ ((d:ℝ) * x))
    (hv : ∀ p : ℕ, p.Prime → ∀ W : ValuationSubring ℝ, W.valuation (p:ℝ) < 1 →
      W.valuation ((p:ℝ) * x) < 1) : IsZ x := by
  obtain ⟨d, ⟨hd, n, hn⟩, hmin⟩ :=
    (measure Int.natAbs).wf.has_min {d | d ≠ 0 ∧ IsZ ((d:ℝ) * x)} hq
  by_cases h1 : d.natAbs = 1
  · rcases Int.natAbs_eq_iff.mp h1 with rfl | rfl
    · exact ⟨n, by simpa using hn⟩
    · exact ⟨-n, by simpa using congrArg Neg.neg hn⟩
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
  obtain ⟨e,rfl⟩ := Int.natCast_dvd.mpr hpd
  obtain ⟨W,hW⟩ := exists_val hp
  obtain ⟨m,rfl⟩ : (p:ℤ) ∣ n := dvd_of_small W hp hW (by
    rw [← hn, Int.cast_mul, Int.cast_natCast, mul_comm (p:ℝ), mul_assoc, map_mul]
    exact (mul_le_of_le_one_left' (valCast W e)).trans_lt (hv p hp W hW))
  rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, mul_assoc] at hn
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  exact False.elim (hmin e ⟨right_ne_zero_of_mul hd, m, mul_left_cancel₀ hp0 hn⟩
    (denom_step hp hd))

lemma val_le_of_z {x : ℝ} (hx : IsZ x) : ν x ≤ 1 := by
  obtain ⟨n,rfl⟩ := hx
  exact valCast V n

end OAI.NumberTheory.Beal.Klein.Geo
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Klein.GeometryCanonical

section
-- merged from OAI.NumberTheory.Beal.Klein.GeometryLocalBound

/-!
## Local bound for physical coordinates

Part of the finite exclusion of (3,4,7).

Let P³ = 7. Integral data (K,h,T) implies integrality of P
times the coordinates. Indeed otherwise taking a rescaled vector
we can assume coordinates integral and primitive, with data
after scaling the vector by 1/P reducing to zero. Thus data
itself reduces to zero, forcing unit coordinates. Normalize the
first to one and use the chart. Then E and both Hbar and Sbar
have to be small; impossible by Bézout.

This works at all valuations: P is a unit or small.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Geo
set_option autoImplicit false
open scoped Classical

open Phys Vec Mat

private def root : ℝ := (7:ℝ) ^ ((↑(3:ℕ):ℝ))⁻¹

private lemma root_cube : root ^ 3 = 7 :=
  Real.rpow_inv_natCast_pow (by norm_num) (by decide)

private lemma root_ne : root ≠ 0 := by unfold root; positivity

variable (V : ValuationSubring ℝ)
local notation "ν" => V.valuation

private lemma chart_impossible (b z : ℝ) (hb : ν b = 1) (hz : ν z = 1)
    (hd : size V (data ((⟨1,b*z^3,z⟩ : Vec ℝ).scale root⁻¹)) < 1) : False := by
  obtain ⟨hk,hh,ht⟩ := (size_lt V).mp hd
  dsimp only [data] at hk hh ht
  obtain ⟨E, hE⟩ : ∃ E, 1+b+b^3*z^7 = root^4*E :=
    ⟨_, (mul_div_cancel₀ _ (pow_ne_zero _ root_ne)).symm⟩
  obtain ⟨r, hr⟩ : ∃ r, b = 2+root^2*r := by
    refine ⟨(b-2)/root^2, ?_⟩
    rw [mul_div_cancel₀ _ (pow_ne_zero _ root_ne)]
    ring
  apply res_bezout V (E := E) (r := r) root_cube
  · rw [K_scale, K_chart, hE, mul_left_comm, inv_pow,
      inv_mul_cancel_left₀ (pow_ne_zero _ root_ne), map_mul, map_pow, hz, one_pow, one_mul] at hk
    exact hk
  · have hu : ∀ x : ℝ, ν (b^2*x) = ν x := by intro x; rw [map_mul, map_pow, hb, one_pow, one_mul]
    rw [h_scale, ← hu, mul_left_comm, h_chart, hE, hr, H_rescale _ _ _ root_cube,
      mul_left_comm, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ root_ne), map_mul,
      Valuation.map_neg, hz, one_mul] at hh
    exact hh
  · have hu : ∀ x : ℝ, ν (b^6*x) = ν x := by intro x; rw [map_mul, map_pow, hb, one_pow, one_mul]
    rw [T_scale, ← hu, mul_left_comm, T_chart, hE, hr, S_rescale _ _ _ root_cube,
      inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ root_ne)] at ht
    exact ht

private lemma stays_small {s : ℝ} (hs : ν s ≤ 1)
    {x : Vec ℝ} (hx : size V (data x) < 1) : size V (data (x.scale s)) < 1 :=
  (size_data_scale V hs x).trans_lt ((mul_le_of_le_one_left' hs).trans_lt hx)

private lemma normalized {v : Vec ℝ} (hv : size V v = 1)
    (hd : size V (data (v.scale root⁻¹)) < 1) : False := by
  have hd' := stays_small V (val_P V root_cube) hd
  rw [Vec.scale_scale, mul_inv_cancel₀ root_ne, Vec.one_scale] at hd'
  obtain ⟨hx,hy,hz⟩ := unit_coords V hv hd'
  have hx0 : v.x ≠ 0 := (map_ne_zero ν).mp (by rw [hx]; exact one_ne_zero)
  let z := v.x⁻¹ * v.z
  let b := (v.x⁻¹ * v.y) / z^3
  have hi : ν (v.x⁻¹) = 1 := by rw [map_inv₀, hx, inv_one]
  have hz' : ν z = 1 := by unfold z; rw [map_mul, hi, hz, one_mul]
  have hz0 : z ≠ 0 := (map_ne_zero ν).mp (by rw [hz']; exact one_ne_zero)
  have hb : ν b = 1 := by
    unfold b
    rw [map_div₀, map_pow, map_mul, hi, hy, hz', one_mul, one_pow, div_one]
  have hv' : v.scale v.x⁻¹ = ⟨1,b*z^3,z⟩ := by
    ext <;> simp [b, hx0, hz0]
    rfl
  apply chart_impossible V b z hb hz'
  rw [← hv', Vec.scale_scale, mul_comm, ← Vec.scale_scale]
  exact stays_small V hi.le hd

private lemma control {v : Vec ℝ} (hv : 1 ≤ size V (v.scale root)) :
    size V (v.scale root) ≤ size V (data v) := by
  by_contra! h
  obtain ⟨s, hs⟩ := V.valuation_surjective (size V (v.scale root))⁻¹
  apply normalized V (v := (v.scale root).scale s)
  · rw [size_scale, hs, inv_mul_cancel₀ (zero_lt_one.trans_le hv).ne']
  rw [Vec.scale_scale (r := root⁻¹), Vec.scale_scale, mul_comm root⁻¹, mul_assoc,
    inv_mul_cancel₀ root_ne, mul_one]
  apply (size_data_scale V (hs.le.trans (inv_le_one_of_one_le₀ hv)) _).trans_lt
  rw [hs]
  exact (inv_mul_lt_one₀ (zero_lt_one.trans_le hv)).mpr h

private lemma unit_size (h7 : ν 7 = 1) (x : Vec ℝ) :
    size V (x.scale root) = size V x := by
  have h : ν root = 1 := by
    apply le_antisymm (val_P V root_cube)
    by_contra! hn
    have h := pow_lt_one₀ zero_le hn (by decide : 3 ≠ 0)
    rw [← map_pow, root_cube, h7] at h
    exact lt_irrefl _ h
  rw [size_scale, h, one_mul]

lemma physical_int (h7 : ν 7 = 1) {x : Vec ℝ}
    (hx : size V (data x) ≤ 1) : size V x ≤ 1 := by
  rw [← unit_size V h7]
  by_contra! hn
  exact hn.not_ge ((control V hn.le).trans hx)

lemma physical_small (h7 : ν 7 = 1) {x : Vec ℝ}
    (hx : size V (data x) < 1) : size V x < 1 := by
  rw [← unit_size V h7]
  by_contra! hn
  exact hx.not_ge (hn.trans (control V hn))

lemma det_int {a b c : Vec ℝ}
    (ha : size V a ≤ 1) (hb : size V b ≤ 1) (hc : size V c ≤ 1) :
    ν (det ⟨a,b,c⟩) ≤ 1 := by
  obtain ⟨a',rfl⟩ := (size_in V).mp ha
  obtain ⟨b',rfl⟩ := (size_in V).mp hb
  obtain ⟨c',rfl⟩ := (size_in V).mp hc
  change ν (((⟨a',b',c'⟩ : Mat V).map V.subtype).det) ≤ 1
  rw [← map_det]
  exact V.valuation_le_one _

private lemma det_small_of_residue (A : Mat V)
    (h : (A.map (IsLocalRing.residue V)).det = 0) : ν (A.map V.subtype).det < 1 := by
  rwa [← map_det, ← res_zero, map_det]

lemma det_small {a b c : Vec ℝ}
    (ha : size V a < 1) (hb : size V b ≤ 1) (hc : size V c ≤ 1) :
    ν (det ⟨a,b,c⟩) < 1 := by
  obtain ⟨a',rfl⟩ := (size_in V).mp ha.le
  obtain ⟨b',rfl⟩ := (size_in V).mp hb
  obtain ⟨c',rfl⟩ := (size_in V).mp hc
  apply det_small_of_residue V ⟨a',b',c'⟩
  rw [det, map_a]
  dsimp only
  rw [(size_res V _).mpr ha, zero_dot]

/-- At 7, integral data implies the vector scaled by the cube root
of 7 is integral and has residue annihilated by all three polynomials. -/
private lemma at_bad (h7 : ν 7 < 1) {x : Vec ℝ} (hx : size V (data x) ≤ 1) :
    ∃ a : Vec V, a.map V.subtype = x.scale root ∧
      data (a.map (IsLocalRing.residue V)) = 0 := by
  have hp : ν root < 1 := by
    refine lt_of_le_of_ne (val_P V root_cube) (fun h => ?_)
    rw [← root_cube, map_pow, h, one_pow] at h7
    exact lt_irrefl _ h7
  have hs : size V (x.scale root) ≤ 1 := by
    by_contra! hn
    exact hn.not_ge ((control V hn.le).trans hx)
  obtain ⟨a, ha⟩ := (size_in V).mp hs
  refine ⟨a, ha, (res_data V a).mpr ?_⟩
  rw [ha]
  exact (size_data_scale V hp.le _).trans_lt ((mul_le_of_le_one_right zero_le hx).trans_lt hp)

private lemma det_zero {R : Type} [Field R] (h7 : (7:R) = 0) {a b c : Vec R}
    (ha : data a = 0) (hb : data b = 0) (hc : data c = 0) :
    det ⟨a,b,c⟩ = 0 := by
  simp only [det, Vec.dot, cross, line h7 ha, line h7 hb, line h7 hc]
  ring

lemma det_bad (h7 : ν 7 < 1) {a b c : Vec ℝ}
    (ha : size V (data a) ≤ 1) (hb : size V (data b) ≤ 1) (hc : size V (data c) ≤ 1) :
    ν (7 * det ⟨a,b,c⟩) < 1 := by
  obtain ⟨a',ea,ha'⟩ := at_bad V h7 ha
  obtain ⟨b',eb,hb'⟩ := at_bad V h7 hb
  obtain ⟨c',ec,hc'⟩ := at_bad V h7 hc
  rw [← root_cube, ← det_scale]
  change ν (det ⟨a.scale root, b.scale root, c.scale root⟩) < 1
  rw [← ea, ← eb, ← ec]
  apply det_small_of_residue V ⟨a',b',c'⟩
  refine det_zero ?_ ha' hb' hc'
  have h := (res_zero V 7).mpr (by rwa [map_ofNat])
  rwa [map_ofNat] at h

end OAI.NumberTheory.Beal.Klein.Geo
end
end

end

/-!
## Canonical lattice lemma

Part of the finite exclusion of (3,4,7).

If `L` is a matrix of volume 1 passing `Test` on its lattice, then

* `Gamma L` contains the lattice;
* volumes in `Gamma L` have denominator dividing 108;
* `Gamma L` is additive;
* the good-prime test holds.

The proof uses valuations of ℝ. Integrality at 7 for additivity
comes by multiplying by 108 to return to the lattice.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Geo
set_option autoImplicit false
open scoped Classical

open Phys Vec Mat

private lemma z_mul {x y : ℝ} (hx : IsZ x) (hy : IsZ y) : IsZ (x*y) := by
  obtain ⟨n,rfl⟩ := hx
  obtain ⟨m,rfl⟩ := hy
  exact ⟨n*m, (Int.cast_mul ..).symm⟩

private lemma test_val {x : Vec ℝ} (hx : Test x) (V : ValuationSubring ℝ) :
    size V (data x) ≤ 1 :=
  (size_le V).mpr ⟨val_le_of_z V hx.1, val_le_of_z V hx.2.1, val_le_of_z V hx.2.2⟩

private lemma val_delta (V : ValuationSubring ℝ) : V.valuation delta ≤ 1 := by
  by_contra! h
  have h' := one_lt_pow₀ h (by decide : 2 ≠ 0)
  rw [← map_pow, delta_sq] at h'
  exact h'.not_ge (by simp)

private lemma vol108 (A : Mat ℝ) : 108 * A.vol = delta * A.det := by
  rw [← A.vol_mul_delta, ← delta_sq]
  ring

variable {L : Mat ℝ} {x y : Vec ℝ}

lemma gamma_lattice (hL : Ready L) (hx : InL L x) : Gamma L x :=
  ⟨hx.inQ, hL.test _ hx⟩

lemma gamma_cols (hL : Ready L) : L.Cols (Gamma L) :=
  ⟨gamma_lattice hL (InL.a _), gamma_lattice hL (InL.b _), gamma_lattice hL (InL.c _)⟩

/-- Volumes in Gamma have denominator dividing 108. -/
lemma gamma_vol (hL : Ready L) {A : Mat ℝ} (h : A.Cols (Gamma L)) :
    IsZ (108 * A.vol) := by
  apply isZ
  · obtain ⟨n,d,hd,e⟩ := InQ.vol (X := A) ⟨h.1.1, h.2.1.1, h.2.2.1⟩ hL.vol
    refine ⟨d, hd, 108*n, ?_⟩
    push_cast
    rw [← e]
    ring
  intro p hp V hV
  rw [vol108, mul_left_comm, map_mul]
  apply (mul_le_of_le_one_left' (val_delta V)).trans_lt
  have ha := test_val h.1.2 V
  have hb := test_val h.2.1.2 V
  have hc := test_val h.2.2.2 V
  by_cases he : p = 7
  · subst p
    norm_num only [Nat.cast_ofNat] at *
    exact det_bad V hV ha hb hc
  · have hv : V.valuation 7 = 1 := by
      simpa only [Nat.cast_ofNat] using val_prime V hp hV (by norm_num) he
    rw [map_mul]
    refine (mul_le_of_le_one_right zero_le ?_).trans_lt hV
    exact
      (det_int V (physical_int V hv ha) (physical_int V hv hb) (physical_int V hv hc))

/-- Cramer's rule with cyclic volumes as coordinates. -/
lemma cramer {A : Mat ℝ} {v : Vec ℝ} {s : ℝ}
    (ha : IsZ (s * vol ⟨v,A.b,A.c⟩))
    (hb : IsZ (s * vol ⟨v,A.c,A.a⟩))
    (hc : IsZ (s * vol ⟨v,A.a,A.b⟩)) :
    InL A (v.scale (s*A.vol)) := by
  obtain ⟨a, ea⟩ := ha
  obtain ⟨b, eb⟩ := hb
  obtain ⟨c, ec⟩ := hc
  refine ⟨⟨a,b,c⟩, ?_⟩
  have he : (⟨a,b,c⟩ : Vec ℤ).cast = (A.adj.mulVec v).scale (s/delta) := by
    simp only [Mat.vol, det] at ea eb ec
    rw [adj, transpose_mulVec]
    ext <;> simp [← ea, ← eb, ← ec, Vec.dot_comm v] <;> ring
  rw [he, mulVec_scale, mulVec_mulVec, mul_adj_self, scale_mulVec, one_mulVec, Vec.scale_scale]
  rw [Mat.vol]
  congr 1
  ring

lemma gamma_coord (hL : Ready L) {A : Mat ℝ} (h : A.Cols (Gamma L)) (hx : Gamma L x) :
    InL A (x.scale (108 * A.vol)) :=
  cramer (gamma_vol hL ⟨hx,h.2.1,h.2.2⟩) (gamma_vol hL ⟨hx,h.2.2,h.1⟩)
    (gamma_vol hL ⟨hx,h.1,h.2.1⟩)

/-- Characterization: to be in Gamma is to be in the 1/108-scaled
lattice with additional local integrality in *physical coordinates*
at 2 and 3. -/
lemma gamma_iff (hL : Ready L) :
    Gamma L x ↔ InL L (x.scale (108:ℝ)) ∧
      ∀ p : ℕ, p.Prime → p ≤ 3 → ∀ V : ValuationSubring ℝ,
        V.valuation (p:ℝ) < 1 → size V x ≤ 1 := by
  constructor
  · intro hx
    constructor
    · simpa only [hL.vol, mul_one] using gamma_coord hL (gamma_cols hL) hx
    intro p hp hs V hv
    exact physical_int V (by
      simpa only [Nat.cast_ofNat] using
        val_prime V hp hv (q := 7) (by norm_num) (by omega)) (test_val hx.2 V)
  rintro ⟨hl, hs⟩
  refine ⟨⟨108, by decide, by simpa only [Int.cast_ofNat] using hl⟩, ?_⟩
  obtain ⟨hk,hh,ht⟩ := hL.test _ hl
  rw [K_scale] at hk
  rw [h_scale] at hh
  rw [T_scale] at ht
  have aux {a : ℝ} {n : ℕ} (ha : IsZ (108^n * a))
      (hval : ∀ V : ValuationSubring ℝ, size V (data x) ≤ 1 → V.valuation a ≤ 1) :
      IsZ a := by
    apply isZ ⟨108^n, pow_ne_zero _ (by decide), by simpa only [Int.cast_pow, Int.cast_ofNat]⟩
    intro p hp V hv
    rw [map_mul]
    refine (mul_le_of_le_one_right zero_le ?_).trans_lt hv
    by_cases hb : p ≤ 3
    · exact hval V (size_data V (hs p hp hb V hv))
    have hv2 := val_prime V hp hv (q := 2) (by norm_num) (by omega)
    have hv3 := val_prime V hp hv (q := 3) (by norm_num) (by omega)
    simp only [Nat.cast_ofNat] at hv2 hv3
    have h108 : V.valuation 108 = 1 := by
      rw [show (108:ℝ)=2^2*3^3 by norm_num, map_mul, map_pow, map_pow, hv2, hv3,
        one_pow, one_pow, one_mul]
    have hv' := val_le_of_z V ha
    rwa [map_mul, map_pow, h108, one_pow, one_mul] at hv'
  exact ⟨aux hk (fun V h => ((size_le V).mp h).1),
    aux hh (fun V h => ((size_le V).mp h).2.1),
    aux ht (fun V h => ((size_le V).mp h).2.2)⟩

lemma gamma_add (hL : Ready L) (hx : Gamma L x) (hy : Gamma L y) : Gamma L (x+y) := by
  obtain ⟨lx,mx⟩ := (gamma_iff hL).mp hx
  obtain ⟨ly,my⟩ := (gamma_iff hL).mp hy
  apply (gamma_iff hL).mpr
  rw [Vec.scale_add]
  exact ⟨lx.add ly, fun p hp hb V hv => size_add V (mx p hp hb V hv) (my p hp hb V hv)⟩

lemma gamma_scale (hL : Ready L) (hx : Gamma L x) (n : ℤ) : Gamma L (x.scale (n:ℝ)) := by
  obtain ⟨lx,mx⟩ := (gamma_iff hL).mp hx
  apply (gamma_iff hL).mpr
  constructor
  · rw [Vec.scale_scale, mul_comm, ← Vec.scale_scale]
    exact lx.scale n
  intro p hp hb V hv
  rw [size_scale]
  exact (mul_le_of_le_one_left zero_le (valCast V n)).trans (mx p hp hb V hv)

lemma gamma_comb (hL : Ready L) {A : Mat ℝ} (h : A.Cols (Gamma L)) (v : Vec ℤ) :
    Gamma L (A.mulVec v.cast) :=
  gamma_add hL
    (gamma_add hL (gamma_scale hL h.1 v.x) (gamma_scale hL h.2.1 v.y))
    (gamma_scale hL h.2.2 v.z)

/-- Good prime test: for p≥5 other than 7, if the data are integers
divisible by p, scaling the vector by 1/p preserves data integrality. -/
lemma good {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp7 : p ≠ 7)
    (hL : Ready L) (hq : InQ L x)
    (ht : IsZ (K x / p) ∧ IsZ (h x / p) ∧ IsZ (T x / p)) :
    Test (x.scale (p:ℝ)⁻¹) := by
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hx : Gamma L x := by
    have aux {a : ℝ} (ha : IsZ (a/p)) : IsZ a := by
      rw [← div_mul_cancel₀ a hp0]
      exact z_mul ha ⟨(p:ℤ), by simp⟩
    exact ⟨hq, aux ht.1, aux ht.2.1, aux ht.2.2⟩
  suffices Gamma L (x.scale (p:ℝ)⁻¹) from this.2
  apply (gamma_iff hL).mpr
  constructor
  swap
  · intro q hq' hb V hv
    rw [size_scale, map_inv₀, val_prime V hq' hv hp (by omega), inv_one, one_mul]
    exact ((gamma_iff hL).mp hx).2 q hq' hb V hv
  obtain ⟨V, hv⟩ := exists_val hp
  have hv7 : V.valuation 7 = 1 := by
    simpa only [Nat.cast_ofNat] using val_prime V hp hv (by norm_num) hp7
  have hxs : size V x < 1 := by
    apply physical_small V hv7
    have aux {a : ℝ} (ha : IsZ (a/p)) : V.valuation a < 1 := by
      rw [← div_mul_cancel₀ a hp0, map_mul]
      exact (mul_le_of_le_one_left' (val_le_of_z V ha)).trans_lt hv
    exact (size_lt V).mpr ⟨aux ht.1, aux ht.2.1, aux ht.2.2⟩
  -- Mixed volumes with first column x have an extra p.
  have vz {b c} (hb : Gamma L b) (hc : Gamma L c) :
      IsZ ((108 * (p:ℝ)⁻¹) * vol ⟨x,b,c⟩) := by
    obtain ⟨n,hn⟩ := gamma_vol hL (A := ⟨x,b,c⟩) ⟨hx,hb,hc⟩
    obtain ⟨m,rfl⟩ := dvd_of_small V hp hv (n := n) (by
      rw [← hn, vol108, map_mul]
      exact (mul_le_of_le_one_left' (val_delta V)).trans_lt (det_small V hxs
        (physical_int V hv7 (test_val hb.2 V)) (physical_int V hv7 (test_val hc.2 V))))
    refine ⟨m, ?_⟩
    rw [mul_comm 108, mul_assoc, hn, Int.cast_mul, Int.cast_natCast, inv_mul_cancel_left₀ hp0]
  obtain ⟨ha,hb,hc⟩ := gamma_cols hL
  have h := cramer (A := L) (vz hb hc) (vz hc ha) (vz ha hb)
  rw [hL.vol, mul_one] at h
  rwa [Vec.scale_scale]

end OAI.NumberTheory.Beal.Klein.Geo
end
end

end

/-!
## The mod-p saturation test

Part of the finite exclusion of (3,4,7).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Geo
set_option autoImplicit false
open scoped Classical

open Vec Mat
variable {L X : Mat ℝ} {p : ℕ}

private lemma residue_decomp (hp : 0 < p) (v : ℤ) :
    ∃ (r : ℕ) (q : ℤ), r < p ∧ (v:ℝ) = r + (p:ℝ) * q := by
  let r := (v % (p:ℤ)).toNat
  have hp' : 0 < (p:ℤ) := by exact_mod_cast hp
  have hr : (r:ℤ) = v % (p:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hp'.ne')
  refine ⟨r, v / (p:ℤ), ?_, ?_⟩
  · have h : (r:ℤ) < p := by rw [hr]; exact Int.emod_lt_of_pos _ hp'
    exact_mod_cast h
  · have h : v = r + (p:ℤ) * (v / (p:ℤ)) := by rw [hr, Int.emod_add_mul_ediv]
    exact_mod_cast h

private lemma gamma_neg (hL : Ready L) {x} (hx : Gamma L x) : Gamma L (-x) := by
  simpa only [Int.cast_neg, Int.cast_one, neg_scale, Vec.one_scale] using gamma_scale hL hx (-1)

/-- If X is blocked and a vector of Gamma is in the lattice after
multiplying by p, it was already in the lattice (of X). -/
lemma saturate (hL : Ready L) (hX : X.Cols (Gamma L)) (hp : 0 < p)
    (hb : Blocked X p) {x} (hx : Gamma L x)
    (h : InL X (x.scale (p:ℝ))) : InL X x := by
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  obtain ⟨v, hv⟩ := h
  obtain ⟨a,f,ha,ea⟩ := residue_decomp hp v.x
  obtain ⟨b,g,hhb,eb⟩ := residue_decomp hp v.y
  obtain ⟨c,k,hc,ec⟩ := residue_decomp hp v.z
  let w : Vec ℤ := ⟨f,g,k⟩
  have e : v.cast = (⟨a,b,c⟩ : Vec ℝ) + w.cast.scale (p:ℝ) := Vec.ext ea eb ec
  rw [e, mulVec_add, mulVec_scale] at hv
  have eq : (X.mulVec ⟨a,b,c⟩).scale (p:ℝ)⁻¹ + X.mulVec w.cast = x := by
    have h' := congrArg (Vec.scale (p:ℝ)⁻¹) hv
    simpa only [Vec.scale_add, Vec.scale_scale, inv_mul_cancel₀ hp', Vec.one_scale] using h'
  obtain ⟨rfl,rfl,rfl⟩ := hb a b c ha hhb hc (by
    rw [eq_sub_iff_add_eq.mpr eq, sub_eq_add_neg]
    exact (gamma_add hL hx (gamma_neg hL (gamma_comb hL hX w))).2)
  simp only [Nat.cast_zero] at eq
  change (X.mulVec 0).scale _ + _ = x at eq
  exact ⟨w, by simpa using eq⟩

/-- The X-lattice contains m times Gamma. -/
private def Covers (L X : Mat ℝ) (m : ℤ) : Prop :=
  ∀ x, Gamma L x → InL X (x.scale (m:ℝ))

private lemma covers_basic (hL : Ready L) (hX : X.Cols (Gamma L)) {d n : ℤ}
    (h : X.vol * d = n) : Covers L X (108*n) := by
  intro x hx
  have hx' := gamma_coord hL hX (gamma_scale hL hx d)
  rwa [Int.cast_mul, Int.cast_ofNat, ← h, ← mul_assoc, ← Vec.scale_scale]

private lemma peel (hL : Ready L) (hX : X.Cols (Gamma L)) (hp : 0 < p)
    (hb : Blocked X p) {m : ℤ}
    (h : Covers L X ((p:ℤ)*m)) : Covers L X m := by
  intro x hx
  apply saturate hL hX hp hb (gamma_scale hL hx m)
  rw [Vec.scale_scale, ← Int.cast_natCast (R := ℝ) p, ← Int.cast_mul]
  exact h x hx

private lemma basis (hL : Ready L) {m d n : ℤ} (h : Covers L X m)
    (hv : X.vol * d = n) :
    ∃ U : Mat ℤ, X * U.cast = L.scale (m:ℝ) ∧ n * U.det = m^3 * d := by
  obtain ⟨ga,gb,gc⟩ := gamma_cols hL
  obtain ⟨a,ea⟩ := h _ ga
  obtain ⟨b,eb⟩ := h _ gb
  obtain ⟨c,ec⟩ := h _ gc
  let U : Mat ℤ := ⟨a,b,c⟩
  have e : X * U.cast = L.scale (m:ℝ) := Mat.ext ea eb ec
  refine ⟨U,e,?_⟩
  have e' : (n:ℝ) * U.det = (m:ℝ)^3 * d := by
    rw [← hv, mul_right_comm, ← vol_mul_int, e, vol_scale, hL.vol, mul_one]
  exact_mod_cast e'

/-- If X is blocked at p, its volume cannot have positive p-order. -/
lemma obstruction {n d : ℤ}
    (hL : Ready L) (hX : X.Cols (Gamma L))
    (hp : p.Prime) (hb : Blocked X p)
    (hv : X.vol * d = n) (hn : n ≠ 0) (hpn : (p:ℤ) ∣ n) (hpd : ¬(p:ℤ) ∣ d) :
    False := by
  obtain ⟨m, ⟨hm,hc⟩, hmin⟩ :=
    (measure Int.natAbs).wf.has_min {m | m ≠ 0 ∧ Covers L X m}
      ⟨_, mul_ne_zero (by decide) hn, covers_basic hL hX hv⟩
  obtain ⟨U, _, hdet⟩ := basis hL hc hv
  have hdvd : (p:ℤ) ∣ m^3 * d := by rw [← hdet]; exact dvd_mul_of_dvd_left hpn _
  have hp' := Nat.prime_iff_prime_int.mp hp
  obtain ⟨k,rfl⟩ := hp'.dvd_of_dvd_pow ((hp'.dvd_or_dvd hdvd).resolve_right hpd)
  exact hmin k ⟨right_ne_zero_of_mul hm, peel hL hX hp.pos hb hc⟩ (denom_step hp hm)

private lemma content_dvd_det (U : Mat ℤ) : (U.a.content : ℤ) ∣ U.det := by
  have h : (U.a.content : ℤ) ∣ U.a.x.gcd U.a.y := by
    exact_mod_cast (Nat.gcd_dvd_left (U.a.x.gcd U.a.y) U.a.z.natAbs)
  have hz : (U.a.content : ℤ) ∣ U.a.z :=
    Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  exact dvd_add (dvd_add
    (dvd_mul_of_dvd_left (h.trans (Int.gcd_dvd_left ..)) _)
    (dvd_mul_of_dvd_left (h.trans (Int.gcd_dvd_right ..)) _))
    (dvd_mul_of_dvd_left hz _)

/-- If X is blocked at 2 and 3 with volume 1/d, its lattice contains Gamma.
In particular this gives coordinates of L's first basis vector. -/
lemma coords {d : ℤ}
    (hL : Ready L) (hX : X.Cols (Gamma L))
    (hv : X.vol * d = 1) (b2 : Blocked X 2) (b3 : Blocked X 3) :
    ∃ u : Vec ℤ, X.mulVec u.cast = L.a ∧ (u.content : ℤ) ∣ d := by
  have hv' : X.vol * d = ((1:ℤ):ℝ) := by simpa using hv
  have hc : Covers L X 1 := by
    iterate 2 apply peel hL hX (by decide) b2
    iterate 3 apply peel hL hX (by decide) b3
    exact covers_basic hL hX hv'
  obtain ⟨U, e, ed⟩ := basis hL hc hv'
  simp only [Int.cast_one, Mat.one_scale] at e
  rw [one_mul, one_pow, one_mul] at ed
  exact ⟨U.a, congrArg Mat.a e, ed ▸ content_dvd_det U⟩

end OAI.NumberTheory.Beal.Klein.Geo
