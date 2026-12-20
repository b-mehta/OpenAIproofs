module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.WittVector.Complete
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Transcendence.Shared.Grid.Mv

attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittPacking

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittPacking

variable {q e : ℕ} [Fact q.Prime]
local notation "W" => TruncatedWittVector q e

section Naturality

variable {R S : Type} [CommRing R] [CommRing S]
open WittVector (truncate truncate_surjective)

private def via (g : WittVector q R →+* S) (f : W R → S)
    (h : ∀ x, f (truncate e x) = g x) : W R →+* S where
  toFun := f
  map_zero' := by rw [← map_zero (truncate e (R := R)), h, map_zero]
  map_one' := by rw [← map_one (truncate e (R := R)), h, map_one]
  map_add' x y := by
    obtain ⟨x, rfl⟩ := truncate_surjective q e R x
    obtain ⟨y, rfl⟩ := truncate_surjective q e R y
    rw [← map_add, h, h, h, map_add]
  map_mul' x y := by
    obtain ⟨x, rfl⟩ := truncate_surjective q e R x
    obtain ⟨y, rfl⟩ := truncate_surjective q e R y
    rw [← map_mul, h, h, h, map_mul]

/-- Apply a homomorphism coefficientwise in truncated Witt vectors. -/
public def map (f : R →+* S) : W R →+* W S :=
  via ((truncate e).comp (WittVector.map f))
    (fun x => .mk q (fun i => f (x.coeff i))) (by intro x; ext; simp)

@[simp]
public theorem coeff_map (f : R →+* S) (x : W R) (i) :
    (map f x).coeff i = f (x.coeff i) := by rfl

private theorem pow_zero [CharP R q] : (q : W R) ^ e = 0 := by
  rw [← map_natCast (truncate e), ← map_pow, ← RingHom.mem_ker, WittVector.mem_ker_truncate]
  exact fun _ h => WittVector.coeff_p_pow_eq_zero _ _ h.ne

variable (q e) in
/-- Truncated Teichmüller. -/
public def teich : R →*₀ W R where
  toFun x := truncate e (WittVector.teichmuller q x)
  map_one' := by simp
  map_mul' := by simp
  map_zero' := by simp

@[simp]
public theorem map_teich (f : R →+* S) (x : R) :
    map f (teich q e x) = teich q e (f x) := by
  change map _ (truncate _ (WittVector.teichmuller _ x)) =
    truncate _ (WittVector.teichmuller _ _)
  rw [← WittVector.map_teichmuller]
  ext
  simp only [coeff_map, WittVector.coeff_truncate, WittVector.map_coeff]

end Naturality

/-! ## A basis lifted from characteristic q -/

section Approximation

variable {R ι : Type} [CommRing R] [CharP R q] [PerfectRing R q] [Algebra (ZMod q) R]
variable (b : Module.Basis ι (ZMod q) R)
open WittVector (teichmuller constantCoeff truncate)

/-- Lift one digit of a Witt vector: after correcting by a combination
of basis lifts, the constant coefficient vanishes so we can divide by q. -/
private theorem approxStep [Fintype ι] (x : WittVector q R) :
    ∃ (a : ι → ℕ) (y : WittVector q R), x = (∑ i, a i * teichmuller q (b i)) + q * y := by
  let z := constantCoeff x
  let a i := (b.repr z i).val
  have lift (i) : (a i : R) = algebraMap (ZMod q) R (b.repr z i) := by
    rw [← map_natCast (algebraMap (ZMod q) R)]
    congr 1
    exact ZMod.natCast_zmod_val _
  use a
  have : (q : WittVector q R) ∣ x - ∑ i, a i * teichmuller q (b i) := by
    rw [← Ideal.mem_span_singleton, ← WittVector.ker_constantCoeff, RingHom.mem_ker]
    rw [map_sub, map_sum, sub_eq_zero]
    simp only [map_mul, map_natCast, lift]
    change z = ∑ i, _ * b i
    simp_rw [← Algebra.smul_def]
    exact (b.sum_repr z).symm
  obtain ⟨y, hy⟩ := this
  exact ⟨y, sub_eq_iff_eq_add'.mp hy⟩

private theorem approx [Fintype ι] (x : WittVector q R) (d : ℕ) :
    ∃ (a : ι → ℕ) (y : WittVector q R),
      x = (∑ i, a i * teichmuller q (b i)) + (q : WittVector q R) ^ d * y := by
  induction d generalizing x with
  | zero => exact ⟨0, x, by simp⟩
  | succ d ih =>
    obtain ⟨a, y, rfl⟩ := approxStep b x
    obtain ⟨a', z, rfl⟩ := ih y
    refine ⟨fun i => a i + q * a' i, z, ?_⟩
    simp only [Nat.cast_add, Nat.cast_mul, add_mul, mul_assoc, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, mul_add, ← add_assoc, ← mul_assoc, pow_succ']

include b in
variable (e) in
/-- The `(ℤ/q^e)^ι` coordinates surject onto the Witt vectors via basis lifts. -/
private theorem exists_pack_surjective [Finite ι] :
    ∃ f : (ι → ZMod (q ^ e)) →+ W R, Function.Surjective f := by
  let := Fintype.ofFinite ι
  let c : ZMod (q ^ e) →+* W R :=
    ZMod.castHom (ringChar.dvd (by rw [Nat.cast_pow, pow_zero])) _
  refine ⟨{ toFun := fun a => ∑ i, c (a i) * teich q e (b i)
            map_zero' := by simp
            map_add' := by simp [add_mul, Finset.sum_add_distrib] }, ?_⟩
  intro x
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective q e R x
  obtain ⟨a, y, rfl⟩ := approx b x e
  refine ⟨fun i => a i, ?_⟩
  change (∑ i, c (a i) * teich q e (b i)) = _
  simp only [map_natCast, map_add, map_sum, map_mul, map_pow, pow_zero, zero_mul, add_zero]
  rfl

end Approximation

variable (q e) in
/-- Pack the prime-power labels bijectively onto a finite Witt grid. -/
public theorem galois_pack {n : ℕ} (hn : n ≠ 0) :
    Nonempty ((Fin n → ZMod (q ^ e)) ≃+ W (GaloisField q n)) := by
  let := Fintype.ofFinite (GaloisField q n)
  obtain ⟨f, hf⟩ := exists_pack_surjective e
    (Module.finBasisOfFinrankEq _ _ (GaloisField.finrank q hn))
  refine ⟨AddEquiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨hf, ?_⟩)⟩
  rw [TruncatedWittVector.card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [← Nat.card_eq_fintype_card, GaloisField.card _ _ hn, pow_right_comm]

/-! ## The grid seen in a fixed algebraically closed field -/

/-- A Witt grid encoding n-tuples. -/
public structure Grid (q : ℕ) [Fact q.Prime] (e n : ℕ) (F : Type) [Field F] where
  /-- The `q^n`-element scalar grid. -/
  grid : Finset F
  card : grid.card = q ^ n
  unit_pow : ∀ {x y}, x ∈ grid → y ∈ grid → x ≠ y → (x - y) ^ (q ^ n - 1) = 1
  /-- Encode a prime-power n-tuple as one truncated Witt vector. -/
  enc : (Fin n → ZMod (q ^ e)) →+ TruncatedWittVector q e F
  injective : Function.Injective enc
  inside : ∀ x i, (enc x).coeff i ∈ grid
  covers : ∀ y : TruncatedWittVector q e F, (∀ i, y.coeff i ∈ grid) → y ∈ Set.range enc

variable (q e) in
/-- Embed the Galois field in F to construct the grid. -/
public theorem grid_nonempty (F : Type) [Field F] [IsAlgClosed F] [CharP F q] {n : ℕ}
    (hn : n ≠ 0) : Nonempty (Grid q e n F) := by
  classical
  let := Fintype.ofFinite (GaloisField q n)
  have card := GaloisField.card q _ hn
  rw [Nat.card_eq_fintype_card] at card
  let := ZMod.algebra F q
  let f : GaloisField q n →+* F := (IsAlgClosed.lift (R := ZMod q)).toRingHom
  obtain ⟨b⟩ := galois_pack q e hn
  refine ⟨⟨Finset.univ.image f, ?_, ?_, (map f).toAddMonoidHom.comp b.toAddMonoidHom, ?_, ?_, ?_⟩⟩
  · rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, card]
  · intro x y hx hy h
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hy
    rw [← map_sub, ← map_pow, ← card, FiniteField.pow_card_sub_one_eq_one _
      (sub_ne_zero.mpr (ne_of_apply_ne f h)), map_one]
  · intro x y h
    refine b.injective (TruncatedWittVector.ext fun i => f.injective ?_)
    simpa [coeff_map] using congrArg (·.coeff i) h
  · simp [coeff_map]
  · intro y hy
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy
    choose x hx using hy
    refine ⟨b.symm (.mk q x), TruncatedWittVector.ext fun i => ?_⟩
    simp [coeff_map, hx]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittPacking
end

end

/-!
# Interpolation on Witt grids

For integer forms `L_i`, we simultaneously interpolate products of selectors
`∏ᵢ sel (a_i * L_i(y) - b_i)` (with arbitrary Witt-vector parameters).
For n>0 the selector is a cardinal polynomial: one at zero, vanishing
elsewhere on the q^n-grid. Multiplied by `q^c` the grid side is then large
enough to interpolate these products, since Witt operations in coordinates
are fixed polynomials.

We invoke `OAI.NumberTheory.Transcendence.Grid.eval_mvL_interp` for multivariate interpolation.
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittPacking

variable {q e n : ℕ} [Fact q.Prime]
local notation "W" => TruncatedWittVector q e
local notation "G" => ZMod (q ^ e)

variable {R S F : Type} [CommRing R] [CommRing S] [Field F]

/-- Indicator of zero on the `q^n` grid (for n > 0). -/
public def sel (n : ℕ) (x : W R) : R :=
  ∏ i, (1 - x.coeff i ^ (q ^ n - 1))

public theorem map_sel (f : R →+* S) (n : ℕ) (x : W R) :
    f (sel n x) = sel n (map f x) := by
  simp [sel]

public theorem sel_sub_enc (hn : n ≠ 0) (g : Grid q e n F)
    (x y : Fin n → G) :
    sel n (g.enc x - g.enc y) = if x = y then 1 else 0 := by
  have hq : q ^ n - 1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (one_lt_pow₀ (Fact.out : q.Prime).one_lt hn)
  split
  · rename_i h
    simp [h, sel, hq]
  rename_i h
  rw [← map_sub]
  have : g.enc (x - y) ≠ 0 := by
    rw [map_sub]
    exact sub_ne_zero.mpr (fun e => h (g.injective e))
  rw [ne_eq, TruncatedWittVector.ext_iff, not_forall] at this
  obtain ⟨i, hi⟩ := this
  rw [TruncatedWittVector.coeff_zero] at hi
  have h0 : 0 ∈ g.grid := by simpa using g.inside 0 i
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  have h1 := g.unit_pow (g.inside (x - y) i) h0 hi
  rw [sub_zero] at h1
  exact sub_eq_zero.mpr h1.symm

variable {A I : Type}
local notation "P" => MvPolynomial (A × Fin e)

private def coords (x : A → W F) (i : A × Fin e) : F :=
  (x i.1).coeff i.2

open MvPolynomial hiding map

section Degree

variable [Fintype A] [Fintype I]

omit [Fact q.Prime] [Fintype A] in
private theorem degree_sel (f : I → W (P R)) :
    totalDegree (∏ i, sel n (f i)) ≤ q ^ n * ∑ i, ∑ j, totalDegree ((f i).coeff j) := by
  refine (totalDegree_finsetProd ..).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold sel
  refine (totalDegree_finsetProd ..).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  refine (totalDegree_sub ..).trans (max_le (by simp) ?_)
  exact (totalDegree_pow ..).trans (Nat.mul_le_mul_right _ (Nat.sub_le ..))

variable (q e F) in
/-- Choose a degree bound uniform in the parameters by first working
over a coefficient ring of *all* functions on the parameter space. -/
private theorem degree_bound (L : I → A → ℤ) :
    ∃ d : ℕ, ∀ n (a b : I → W F),
      ∃ p : P F, p.totalDegree ≤ q ^ n * d ∧
        ∀ y, eval (coords y) p =
          ∏ i, sel n (a i * (∑ j, L i j • y j) - b i) := by
  let B := (I → W F) × (I → W F)
  let R := B → F
  let const (f : B → W F) : W (P R) :=
    .mk q fun j => C (fun u => (f u).coeff j)
  let Y (i : A) : W (P R) := .mk q fun j => X (i, j)
  let v (i : I) : W (P R) :=
    const (fun u => u.1 i) * (∑ j, L i j • Y j) - const (fun u => u.2 i)
  refine ⟨∑ i, ∑ j, totalDegree ((v i).coeff j), fun n a b => ?_⟩
  let p := ∏ i, sel n (v i)
  let specialize := Pi.evalRingHom (fun _ : B => F) (a, b)
  refine ⟨MvPolynomial.map specialize p, ?_, ?_⟩
  · refine le_trans ?_ (degree_sel v)
    unfold totalDegree
    exact Finset.sup_mono (support_map_subset ..)
  intro y
  let ev := (eval (coords y)).comp (MvPolynomial.map specialize)
  have econst (f : B → W F) : map ev (const f) = f (a, b) := by
    ext j
    rw [coeff_map]
    change eval _ (MvPolynomial.map _ (C _)) = _
    rw [map_C, eval_C]
    rfl
  have eY (i : A) : map ev (Y i) = y i := by
    ext j
    rw [coeff_map]
    change eval _ (MvPolynomial.map _ (X _)) = _
    rw [map_X, eval_X]
    rfl
  change ev (∏ i, sel n (v i)) = _
  simp only [map_prod, map_sel, v, map_sub, map_mul, econst, map_sum, map_zsmul, eY]

end Degree

/-- Encode an n-tuple of labels, componentwise. -/
@[expose]
public def Grid.vec (g : Grid q e n F) (y : Fin n → A → G) (j : A) : W F :=
  g.enc (fun i => y i j)

private def nodes (g : Grid q e n F) :
    (Fin n → A → G) ≃ (A × Fin e → g.grid) :=
  Equiv.ofBijective (fun y ij => ⟨coords (g.vec y) ij, g.inside ..⟩)
    ⟨by
      intro x y h
      funext i j
      have : g.vec x j = g.vec y j := by
        ext k
        exact congrArg Subtype.val (congrFun h (j, k))
      exact congrFun (g.injective this) i,
    by
      intro z
      let v (i : A) : W F := .mk q (fun j => (z (i, j)).val)
      choose x hx using fun i => g.covers (v i) (fun j => (z (i, j)).property)
      refine ⟨fun i j => x j i, ?_⟩
      funext ⟨i, j⟩
      apply Subtype.ext
      change (g.enc (x i)).coeff j = _
      rw [hx]
      rfl⟩

open OAI.NumberTheory.Transcendence.Grid

variable [Fintype A] [DecidableEq A]

private theorem interpolation_kernel (g : Grid q e n F) (z : A → W F) :
    ∃ k : (Fin n → A → G) → F, ∀ p : P F, p.totalDegree < q ^ n →
      ∑ y, k y * eval (coords (g.vec y)) p = eval (coords z) p := by
  let node (_ : A × Fin e) (i : g.grid) := i.val
  refine ⟨(fun y => eval (coords z) (mvL node (nodes g y))), ?_⟩
  intro p hp
  have hdeg (b) : degreeOf b p < Fintype.card g.grid := by
    rw [Fintype.card_coe, g.card]
    exact (degreeOf_le_totalDegree ..).trans_lt hp
  refine Eq.trans ?_ (eval_mvL_interp (z := node) (fun _ => Subtype.val_injective) hdeg _)
  apply Fintype.sum_equiv (nodes g)
  intro y
  exact mul_comm ..

variable (q e F) in
/-- For products of selectors on the n-grid, interpolate from the (n+c)-grid,
with fixed c. The weights are independent of the parameters a,b. -/
public theorem interpolation [Fintype I] (L : I → A → ℤ) :
    ∃ c : ℕ, ∀ n (g : Grid q e (n + c) F) (z : A → W F),
      ∃ k : (Fin (n + c) → A → G) → F, ∀ (a b : I → W F),
        (∑ y, k y * ∏ i, sel n (a i * (∑ j, L i j • g.vec y j) - b i)) =
          ∏ i, sel n (a i * (∑ j, L i j • z j) - b i) := by
  have hq : q.Prime := Fact.out
  obtain ⟨d, hd⟩ := degree_bound q e F L
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt d hq.one_lt
  refine ⟨c, fun n g z => ?_⟩
  obtain ⟨k, hk⟩ := interpolation_kernel g z
  refine ⟨k, fun a b => ?_⟩
  obtain ⟨p, hdeg, hp⟩ := hd n a b
  simp_rw [← hp]
  apply hk
  rw [pow_add]
  exact hdeg.trans_lt (Nat.mul_lt_mul_of_pos_left hc (pow_pos hq.pos _))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittPacking
