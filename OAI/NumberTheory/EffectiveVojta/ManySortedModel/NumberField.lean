module

public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldOperations
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.Arithmetic

section
-- merged from OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldLaws

/-!
# Number field laws

The laws are expressed in terms of the primitive operations. The
proofs of transfer are in `NumberFieldTransfer`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (M : ManySortedModel C)
variable (K : Fam C) [∀ c, Field (K c)] [∀ c, NumberField (K c)]

class CostLaws : Prop where
  ext {a b : M.Cost K} : (∀ v, a v = b v) → a = b
  zero_apply (v : M.Place K) : (0 : M.Cost K) v = 0
  add_apply (a b : M.Cost K) (v) : (a + b) v = a v + b v
  neg_apply (a : M.Cost K) (v) : (-a) v = -a v
  sub_apply (a b : M.Cost K) (v) : (a - b) v = a v - b v
  smul_apply (r : M.R) (a : M.Cost K) (v) : (r • a) v = r * a v
  le_iff {a b : M.Cost K} : a ≤ b ↔ ∀ v, a v ≤ b v
  lt_iff {a b : M.Cost K} : a < b ↔ a ≤ b ∧ ¬ b ≤ a
  sup_apply (a b : M.Cost K) (v) : (a ⊔ b) v = a v ⊔ b v
  inf_apply (a b : M.Cost K) (v) : (a ⊓ b) v = a v ⊓ b v

namespace Cost
export CostLaws (ext zero_apply add_apply neg_apply sub_apply smul_apply sup_apply inf_apply
  le_iff lt_iff)
attribute [simp] zero_apply add_apply neg_apply sub_apply smul_apply sup_apply inf_apply
attribute [ext] Cost.ext
end Cost

class MeanLaws : Prop where
  mean_add (a b : M.Cost K) : M.mean (a + b) = M.mean a + M.mean b
  mean_smul (r : M.R) (a : M.Cost K) : M.mean (r • a) = r * M.mean a
  mean_mono {a b : M.Cost K} : a ≤ b → M.mean a ≤ M.mean b
  mean_logAbs (x : M.ty K) : M.mean (M.logAbs x) = 0
  mean_arch (r : M.R) : M.mean (M.arch K r) = r
  arch_spec (r : M.R) (v : M.Place K) :
    (v.IsInf → M.arch K r v = r) ∧ (¬ v.IsInf → M.arch K r v = 0)
  mask_spec (p : M.ty (K.place ⟶ₛ .prop))
      (a : M.Cost K) (v : M.Place K) :
    (p v → M.mask p a v = a v) ∧ (¬ p v → M.mask p a v = 0)
  onSupport_spec (a : M.Cost K) (f) (v) :
    (a v = 0 → M.onSupport a f v = 0) ∧ (a v ≠ 0 → M.onSupport a f v = f v)
  internal_cost_lt (a b : M.Cost K) : M.Internal fun v => a v < b v

export MeanLaws (mean_add mean_smul mean_mono mean_logAbs mean_arch internal_cost_lt)
attribute [simp] mean_add mean_smul mean_logAbs mean_arch

class ValueLaws : Prop where
  value_nonneg (v : M.Place K) (x) : 0 ≤ v.value x
  value_eq_zero (v : M.Place K) (x) : v.value x = 0 ↔ x = 0
  value_mul (v : M.Place K) (x y) : v.value (x * y) = v.value x * v.value y
  value_add (v : M.Place K) (x y) : v.value (x + y) ≤ v.value x + v.value y
  value_add_max (v : M.Place K) : ¬ v.IsInf → ∀ x y, v.value (x + y) ≤ max (v.value x) (v.value y)
  logAbs_apply' (x : M.ty K) (v : M.Place K) : M.logAbs x v = M.log (v.value x)

class PrimeLaws : Prop where
  prime_eq_zero_iff (v : M.Place K) : v.prime = 0 ↔ v.IsInf
  two_le_prime (v : M.Place K) : ¬ v.IsInf → 2 ≤ v.prime
  logAbs_prime (v : M.Place K) : M.logAbs (M.ofNat v.prime) v = -v.logP
  value_ofNat (v : M.Place K) : v.IsInf → ∀ n, v.value (M.ofNat n) = M.ofNat n
  logAbs_ofNat_zero (v : M.Place K) (n) : n < v.prime → M.logAbs (M.ofNat n) v = 0
  logAbs_ofNat_le (v : M.Place K) (n) :
    max (M.logAbs (M.ofNat n) v) (-M.logAbs (M.ofNat n) v) ≤ M.height (M.ofNat n : M.ty K)

namespace Place
export PrimeLaws (prime_eq_zero_iff two_le_prime logAbs_prime logAbs_ofNat_zero)
end Place

class ChargeLaws : Prop where
  ram_nonneg : 0 ≤ M.ram K
  mean_ram_le : M.mean (M.ram K) ≤ M.disc K
  ram_add_step (v : M.Place K) : M.ram K v + v.step = v.logP
  step_nonneg (v : M.Place K) : 0 ≤ v.step
  logP_le (v : M.Place K) : v.logP ≤ M.ofNat (M.degree K) * v.step
  step_le (v : M.Place K) (x) :
    M.logAbs x v ≠ 0 → v.step ≤ max (M.logAbs x v) (-M.logAbs x v)
  hit_spec (x : M.ty K) (v : M.Place K) :
    (M.logAbs x v = 0 → M.hit x v = 0) ∧ (M.logAbs x v ≠ 0 → M.hit x v = v.step)

export ChargeLaws (ram_nonneg mean_ram_le ram_add_step)
namespace Place
export ChargeLaws (step_nonneg logP_le)
end Place

class HeightLaws : Prop where
  degree_rat' : M.degree .rat = 1
  abs_logAbs_le' (v : M.Place K) (x) :
    max (M.logAbs x v) (-M.logAbs x v) ≤ M.ofNat (M.degree K) * M.height x
  degree_pos : 0 < M.degree K
  ratHom_apply (q : M.Q) : M.ratHom K q = M.ofRat q
  mean_abs_logAbs' (x : M.ty K) :
    M.mean (M.logAbs x ⊔ -M.logAbs x) = 2 * M.height x
  height_nonneg (x : M.ty K) : 0 ≤ M.height x
  height_zero : M.height (0 : M.ty K) = 0
  height_one : M.height (1 : M.ty K) = 0
  height_neg (x : M.ty K) : M.height (-x) = M.height x
  height_inv (x : M.ty K) : M.height x⁻¹ = M.height x
  height_mul_le (x y : M.ty K) : M.height (x * y) ≤ M.height x + M.height y
  height_add_le (x y : M.ty K) : M.height (x + y) ≤ M.log 2 + (M.height x + M.height y)

export HeightLaws (degree_pos ratHom_apply height_nonneg height_zero height_one height_neg
  height_inv height_mul_le height_add_le)
attribute [simp] height_zero height_one height_neg height_inv

variable (L : Fam C) [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L]

/-- Laws for change of field. To use along with `NumberFieldTheory K`, `NumberFieldTheory L`. -/
class NFHom : Prop where
  map_zero (f : M.Hom K L) : f 0 = 0
  map_one (f : M.Hom K L) : f 1 = 1
  map_add (f : M.Hom K L) (x y) : f (x + y) = f x + f y
  map_mul (f : M.Hom K L) (x y) : f (x * y) = f x * f y
  value_comap (f : M.Hom K L) (v : M.Place L) (x) : (f.comap v).value x = v.value (f x)
  prime_comap (f : M.Hom K L) (v : M.Place L) : (f.comap v).prime = v.prime
  pull_apply (f : M.Hom K L) (d) (v) : f.pull d v = d (f.comap v)
  mean_pull (f : M.Hom K L) (d) : M.mean (f.pull d) = M.mean d
  height_map (f : M.Hom K L) (x) : M.height (f x) = M.height x

namespace Hom
export NFHom (map_zero map_one map_add map_mul prime_comap pull_apply mean_pull height_map)
attribute [simp] prime_comap pull_apply mean_pull height_map
end Hom

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end

end

/-!
# Number field arithmetic in a many-sorted model

The number field laws give a step size at each finite place, a
lattice of finitely supported functions with a monotone linear
functional, the product formula and a ramification estimate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (M : ManySortedModel C)
variable (K : Fam C) [∀ c, Field (K c)] [∀ c, NumberField (K c)]

/-- The basic number field theory. Used as `[M.Basic] [M.NumberFieldTheory K]`. -/
class NumberFieldTheory : Prop extends M.FieldLaws K, M.CostLaws K, M.MeanLaws K, M.ValueLaws K,
  M.PrimeLaws K, M.ChargeLaws K, M.HeightLaws K

variable [M.Basic] [M.NumberFieldTheory K]

/-! ## The vector lattice of costs -/

namespace Cost
variable {M K}

/-- `n • f` uses scalar multiplication by `n` cast into `M.R`. -/
instance : AddCommGroup (M.Cost K) :=
  letI : SMul ℕ (M.Cost K) := ⟨fun n f => (n : M.R) • f⟩
  letI : SMul ℤ (M.Cost K) := ⟨fun n f => (n : M.R) • f⟩
  Function.Injective.addCommGroup eval (fun _ _ h => ext (congrFun h))
    (funext zero_apply) (fun a b => funext (add_apply a b)) (fun a => funext (neg_apply a))
    (fun a b => funext (sub_apply a b))
    (fun a n => funext fun v => (smul_apply (n : M.R) a v).trans (nsmul_eq_mul ..).symm)
    (fun a n => funext fun v => (smul_apply (n : M.R) a v).trans (zsmul_eq_mul ..).symm)

instance : Module M.R (M.Cost K) :=
  let f : M.Cost K →+ (M.Place K → M.R) :=
    { toFun := eval, map_zero' := funext zero_apply
      map_add' := fun a b => funext (add_apply a b) }
  Function.Injective.module _ f (fun _ _ h => ext (congrFun h))
    (fun x a => funext (smul_apply x a))

instance : Lattice (M.Cost K) :=
  have h {a b : M.Cost K} : eval a ≤ eval b ↔ a ≤ b := le_iff.symm
  Function.Injective.lattice eval (fun _ _ h => ext (congrFun h)) h
    (by intro a b; rw [lt_iff_le_not_ge, h, h, lt_iff])
    (fun a b => funext (sup_apply a b)) (fun a b => funext (inf_apply a b))

instance : IsOrderedAddMonoid (M.Cost K) :=
  Function.Injective.isOrderedAddMonoid eval (fun a b => funext (add_apply a b)) le_iff.symm

omit [M.Basic] in
lemma nonneg_iff {a : M.Cost K} : 0 ≤ a ↔ ∀ v, 0 ≤ a v := by
  simp only [le_iff, zero_apply]

variable {ι : Type*}

@[simp] lemma nsmul_apply (n : ℕ) (a : M.Cost K) (v : M.Place K) :
    (n • a) v = n * a v := smul_apply _ _ _

@[simp] lemma abs_apply (a : M.Cost K) (v : M.Place K) : |a| v = |a v| := by
  rw [abs, sup_apply, neg_apply]
  rfl

@[simp] lemma sum_apply (s : Finset ι) (f : ι → M.Cost K) (v : M.Place K) :
    (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v :=
  let g : M.Cost K →+ M.R :=
    { toFun := fun a => a v
      map_zero' := zero_apply v
      map_add' := fun a b => add_apply a b v }
  map_sum g f s

@[simp] lemma fold_sup_apply (s : Finset ι) (a : M.Cost K) (f : ι → M.Cost K) (v : M.Place K) :
    (s.fold max a f) v = s.fold max (a v) (fun i => f i v) :=
  (Finset.fold_hom (m := fun b : M.Cost K => b v) (fun b c => sup_apply b c v)).symm

@[simp] lemma sup'_apply {s : Finset ι} (hs : s.Nonempty) (f : ι → M.Cost K) (v : M.Place K) :
    (s.sup' hs f) v = s.sup' hs (fun i => f i v) :=
  let g : SupHom (M.Cost K) M.R := ⟨fun a => a v, fun a b => sup_apply a b v⟩
  map_finset_sup' g hs f

end Cost

/-! ## The mean -/

/-- Weighted sum, bundled as linear map. -/
def meanLinear : M.Cost K →ₗ[M.R] M.R where
  toFun := M.mean
  map_add' := mean_add
  map_smul' := mean_smul

variable {M K}

@[simp] lemma mean_zero : M.mean (0 : M.Cost K) = 0 := map_zero (M.meanLinear K)

@[simp] lemma mean_sub (a b : M.Cost K) : M.mean (a - b) = M.mean a - M.mean b :=
  map_sub (M.meanLinear K) a b

@[simp] lemma mean_nsmul (n : ℕ) (a : M.Cost K) : M.mean (n • a) = n * M.mean a :=
  M.mean_smul (n : M.R) a

@[simp] lemma mean_sum {ι : Type*} (s : Finset ι) (f : ι → M.Cost K) :
    M.mean (∑ i ∈ s, f i) = ∑ i ∈ s, M.mean (f i) :=
  map_sum (M.meanLinear K) f s

lemma mean_nonneg {a : M.Cost K} (h : 0 ≤ a) : 0 ≤ M.mean a := by
  simpa only [mean_zero] using M.mean_mono h

open scoped Classical in
omit [M.Basic] in
lemma arch_apply (r : M.R) (v : M.Place K) :
    M.arch K r v = if v.IsInf then r else 0 :=
  (MeanLaws.arch_spec r v).elim iteInduction

open scoped Classical in
omit [M.Basic] in
lemma mask_apply (p : M.ty (K.place ⟶ₛ .prop))
    (a : M.Cost K) (v : M.Place K) :
    M.mask p a v = if p v then a v else 0 :=
  (MeanLaws.mask_spec p a v).elim iteInduction

lemma onSupport_apply (a : M.Cost K) (f) (v) :
    M.onSupport a f v = if a v = 0 then 0 else f v :=
  (MeanLaws.onSupport_spec a f v).elim iteInduction

lemma exists_mask (a b : M.Cost K) :
    ∃ d : M.Cost K, ∀ v, d v = if 0 < b v then a v else 0 := by
  obtain ⟨p, hp⟩ := M.internal_cost_lt 0 b
  exact ⟨M.mask p a, fun v => by simp only [mask_apply, hp, Cost.zero_apply]⟩

/-! ## Logarithms -/

namespace Place

variable (v : M.Place K)

/-- The absolute value, bundled. -/
def abv : AbsoluteValue (M.ty K) M.R where
  toFun := v.value
  nonneg' := ValueLaws.value_nonneg v
  eq_zero' := ValueLaws.value_eq_zero v
  map_mul' := ValueLaws.value_mul v
  add_le' := ValueLaws.value_add v

lemma isNonarchimedean (h : ¬ v.IsInf) : IsNonarchimedean v.abv :=
  ValueLaws.value_add_max v h

lemma abv_ofNat (h : v.IsInf) (n) : v.abv (M.ofNat n) = M.ofNat n :=
  PrimeLaws.value_ofNat v h n

end Place

lemma logAbs_apply (x : M.ty K) (v : M.Place K) : M.logAbs x v = M.log (v.abv x) :=
  ValueLaws.logAbs_apply' x v

@[simp] lemma logAbs_zero : M.logAbs (0 : M.ty K) = 0 := by
  ext; simp [logAbs_apply]

@[simp] lemma logAbs_one : M.logAbs (1 : M.ty K) = 0 := by
  ext; simp [logAbs_apply]

@[simp] lemma logAbs_neg (x : M.ty K) : M.logAbs (-x) = M.logAbs x := by
  ext; simp [logAbs_apply]

@[simp] lemma logAbs_inv (x : M.ty K) : M.logAbs x⁻¹ = -M.logAbs x := by
  ext; simp [logAbs_apply, M.log_inv]

lemma logAbs_mul {x y : M.ty K} (hx : x ≠ 0) (hy : y ≠ 0) :
    M.logAbs (x * y) = M.logAbs x + M.logAbs y := by
  ext v
  rw [logAbs_apply, map_mul, M.log_mul (v.abv.pos hx).ne' (v.abv.pos hy).ne',
    Cost.add_apply, logAbs_apply, logAbs_apply]

lemma logAbs_add_le {x y : M.ty K} (h : x + y ≠ 0) :
    M.logAbs (x + y) ≤ (M.logAbs x ⊔ M.logAbs y) + (0 ⊔ M.logAbs (2 : M.ty K)) := by
  refine Cost.le_iff.mpr fun v => ?_
  rw [Cost.add_apply, Cost.sup_apply, Cost.sup_apply, Cost.zero_apply]
  simp only [logAbs_apply]
  have hm : M.log (max (v.abv x) (v.abv y)) ≤ max (M.log (v.abv x)) (M.log (v.abv y)) :=
    max_rec' (fun t => M.log t ≤ _) le_sup_left le_sup_right
  have hpos := v.abv.pos h
  by_cases hv : v.IsInf
  · have hxy : v.abv (x + y) ≤ max (v.abv x) (v.abv y) * 2 :=
      (v.abv.add_le _ _).trans (by rw [mul_two]; exact add_le_add le_sup_left le_sup_right)
    have hmax := pos_of_mul_pos_left (hpos.trans_le hxy) zero_le_two
    have htwo : v.abv 2 = 2 := by simpa using v.abv_ofNat hv 2
    rw [htwo]
    refine (M.log_le_log hpos hxy).trans ?_
    rw [M.log_mul hmax.ne' two_ne_zero]
    exact add_le_add hm le_sup_right
  exact le_add_of_le_of_nonneg
    ((M.log_le_log hpos (v.isNonarchimedean hv _ _)).trans hm) le_sup_left

lemma mean_abs_logAbs (x : M.ty K) : M.mean |M.logAbs x| = 2 * M.height x :=
  HeightLaws.mean_abs_logAbs' x

lemma height_eq_mean (x : M.ty K) : M.height x = M.mean (M.logAbs x ⊔ 0) := by
  apply mul_left_cancel₀ (two_ne_zero' M.R)
  rw [← M.mean_abs_logAbs]
  simpa using congrArg M.mean (two_nsmul_sup_eq_add_add_abs_sub (M.logAbs x) 0).symm

/-! ## Charges -/

lemma hit_apply (x : M.ty K) (v : M.Place K) :
    M.hit x v = if M.logAbs x v = 0 then 0 else v.step :=
  (ChargeLaws.hit_spec x v).elim iteInduction

lemma hit_nonneg (x : M.ty K) : 0 ≤ M.hit x :=
  Cost.nonneg_iff.mpr fun v => by rw [hit_apply]; exact ite_nonneg le_rfl v.step_nonneg

namespace Place

variable (v : M.Place K)

lemma hit_le_step (x : M.ty K) : M.hit x v ≤ v.step := by
  rw [hit_apply]
  split
  · exact v.step_nonneg
  · exact le_rfl

lemma step_le_abs_logAbs (x : M.ty K) : M.logAbs x v ≠ 0 → v.step ≤ |M.logAbs x v| :=
  ChargeLaws.step_le v x

lemma step_le_logP : v.step ≤ v.logP := by
  rw [← M.ram_add_step v]
  exact le_add_of_nonneg_left (Cost.nonneg_iff.mp M.ram_nonneg v)

lemma logP_nonneg : 0 ≤ v.logP := v.step_nonneg.trans v.step_le_logP

/-- Strictly less than one log-prime's worth? Then the tame ramification
charge suffices (all steps except the last). -/
lemma logAbs_lt_round (x : M.ty K) (h : M.logAbs x v < v.logP) :
    M.logAbs x v ≤ M.ram K v := by
  rcases le_or_gt (M.logAbs x v) 0 with h' | h'
  · exact h'.trans (Cost.nonneg_iff.mp M.ram_nonneg v)
  have hx : x ≠ 0 := by rintro rfl; simp at h'
  let p : M.ty K := M.ofNat v.prime
  have hp : p ≠ 0 := by
    intro hz
    apply (h'.trans h).ne'
    simpa [show M.ofNat v.prime = (0 : M.ty K) from hz] using v.logAbs_prime
  have hh := v.step_le_abs_logAbs (x * p)
  rw [M.logAbs_mul hx hp, Cost.add_apply, v.logAbs_prime, ← sub_eq_add_neg,
    abs_of_neg (sub_neg.mpr h)] at hh
  have hh := hh (sub_neg.mpr h).ne
  linarith only [hh, M.ram_add_step v]

end Place

lemma hit_le_abs_logAbs (x : M.ty K) : M.hit x ≤ |M.logAbs x| :=
  Cost.le_iff.mpr fun v => by
    rw [hit_apply, Cost.abs_apply]
    split
    · exact abs_nonneg _
    · exact v.step_le_abs_logAbs _ ‹_›

/-! ## Degree and the internal rationals -/

lemma Place.abs_logAbs_le (v : M.Place K) (x) :
    |M.logAbs x v| ≤ M.ofNat (M.degree K) * M.height x :=
  HeightLaws.abs_logAbs_le' v x

variable [M.NumberFieldTheory .rat] (v : M.Place .rat)

omit [M.Basic] in
lemma degree_rat : M.degree .rat = 1 := HeightLaws.degree_rat' (K := .rat)

lemma Place.abs_logAbs_rat_le (x) : |M.logAbs x v| ≤ M.height x := by
  simpa [M.degree_rat] using v.abs_logAbs_le x

lemma Place.step_rat : v.step = v.logP :=
  v.step_le_logP.antisymm (by simpa [M.degree_rat] using v.logP_le)

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
