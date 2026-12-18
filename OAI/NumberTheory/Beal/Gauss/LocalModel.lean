module

public import OAI.NumberTheory.Beal.LocalModel
public import OAI.NumberTheory.Beal.Cone.PriceModel
public import OAI.NumberTheory.Beal.ScaledModel
import OAI.NumberTheory.Transcendence.Arith.Place.Value
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import OAI.NumberTheory.Beal.Gauss.System
public import OAI.NumberTheory.Beal.Gauss.PriceAt

section
-- merged from OAI.NumberTheory.Beal.LocalModel.Construction

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel

open Cone Filter Polynomial
open scoped Classical

namespace Construction

private theorem primitive {B : Type} [Field B] [CharZero B] {x : B}
    (hx : IsAlgebraic ℚ x) :
    ∃ f : ℤ[X], f.IsPrimitive ∧ aeval x f = 0 := by
  let := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  obtain ⟨f, hn, he⟩ := hx.restrictScalars ℤ
  refine ⟨f.primPart, f.isPrimitive_primPart, ?_⟩
  rw [f.eq_C_content_mul_primPart, map_mul, aeval_C] at he
  exact (mul_eq_zero.mp he).resolve_left
    (Int.cast_ne_zero.mpr (mt content_eq_zero_iff.mp hn))

private theorem integral_of_primitive {R : Type} [CommRing R] {p : ℕ}
    (hp : p.Prime) (hr : (p : R) = 0) {x : R} {f : ℤ[X]}
    (hf : f.IsPrimitive) (he : aeval x f = 0) :
    IsIntegral ℤ x := by
  let : Fact p.Prime := ⟨hp⟩
  let : Algebra (ZMod p) R := (ZMod.castHom (ringChar.dvd hr) R).toAlgebra
  have hx : IsAlgebraic (ZMod p) x := by
    refine ⟨f.map (algebraMap ℤ (ZMod p)), ?_, by rw [aeval_map_algebraMap, he]⟩
    intro h
    refine (Nat.prime_iff_prime_int.mp hp).not_isUnit (hf _ ((C_dvd_iff_dvd_coeff _ _).mpr fun i => ?_))
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa using congrArg (fun g : (ZMod p)[X] => g.coeff i) h
  exact isIntegral_trans x hx.isIntegral

section

variable {B : Type} [Field B] (p : Nat.Primes) (P : PriceAt B)
variable {S : Subring B}

private def ball (hS : S ≤ P.int) (n : ℕ) : Ideal S where
  carrier := {x | P.av x ≤ P.av p.val ^ n}
  add_mem' {x y} hx hy := (P.ultra (x : B) y).trans (max_le hx hy)
  zero_mem' := (map_zero P.av).le.trans (pow_nonneg (P.av.nonneg _) _)
  smul_mem' r x hx := (map_mul P.av (r : B) x).le.trans <|
    (mul_le_of_le_one_left (P.av.nonneg _) (hS r.property)).trans hx

private abbrev RingAt (hS : S ≤ P.int) (n : ℕ) := S ⧸ ball p P hS n

private abbrev π (hS : S ≤ P.int) (n : ℕ) : S →+* RingAt p P hS n :=
  Ideal.Quotient.mk (ball p P hS n)

private theorem aeval_zero (hS : S ≤ P.int) (n : ℕ) (x : S) (f : ℤ[X]) :
    aeval (π p P hS n x) f = 0 ↔ P.av (aeval (x : B) f) ≤ P.av p.val ^ n := by
  change aeval ((π p P hS n).toIntAlgHom x) f = 0 ↔
    P.av (aeval (S.subtype.toIntAlgHom x) f) ≤ _
  rw [aeval_algHom_apply, aeval_algHom_apply]
  exact Ideal.Quotient.eq_zero_iff_mem

private theorem cast_pow (hS : S ≤ P.int) (n : ℕ) :
    ((p.val ^ n : ℕ) : RingAt p P hS n) = 0 := by
  rw [← map_natCast (π p P hS n)]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  change P.av (((p.val ^ n : ℕ) : S) : B) ≤ P.av p.val ^ n
  simp

private def scalars : Subring B :=
  ((integralClosure ℤ (RingAt p P le_rfl 1)).toSubring.comap (π p P le_rfl 1)).map
    P.int.subtype

private theorem scalars_le_int : scalars p P ≤ P.int := by
  rintro x ⟨x, -, rfl⟩
  exact x.property

private theorem alg_mem [CharZero B] {x : B}
    (hx : P.av x ≤ 1) (ha : IsAlgebraic ℚ x) :
    x ∈ scalars p P := by
  obtain ⟨f, hf, he⟩ := primitive ha
  let y : P.int := ⟨x, hx⟩
  have hzero : (p.val : RingAt p P le_rfl 1) = 0 := by
    simpa using cast_pow p P le_rfl 1
  refine ⟨y, integral_of_primitive p.property hzero (x := π p P le_rfl 1 y) hf ?_, rfl⟩
  refine (aeval_zero p P le_rfl 1 y f).mpr ?_
  change P.av (aeval x f) ≤ _
  rw [he, map_zero]
  exact pow_nonneg (P.av.nonneg _) _

private theorem lt_mem [CharZero B] {x : B}
    (hx : P.av x < 1) : x ∈ scalars p P := by
  have hp := P.av.pos (Nat.cast_ne_zero.mpr p.property.ne_zero)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hp hx
  let y : P.int := ⟨x, hx.le⟩
  refine ⟨y, ?_, rfl⟩
  change IsIntegral ℤ (π p P le_rfl 1 y)
  refine ⟨X ^ k, monic_X_pow _, ?_⟩
  refine (aeval_zero p P le_rfl 1 y (X ^ k)).mpr ?_
  simpa using hk.le

private theorem integral (hS : S ≤ P.int) (h : S ≤ scalars p P)
    (n : ℕ) (x : S) : IsIntegral ℤ (π p P hS n x) := by
  obtain ⟨y, hy, he⟩ := h x.property
  change (y : B) = x at he
  change IsIntegral ℤ (π p P le_rfl 1 y) at hy
  obtain ⟨f, hf, hy⟩ := hy
  have hh := (aeval_zero p P le_rfl 1 y f).mp hy
  rw [pow_one, he] at hh
  refine ⟨f ^ n, hf.pow _, ?_⟩
  refine (aeval_zero p P hS n x (f ^ n)).mpr ?_
  rw [map_pow, map_pow]
  exact pow_le_pow_left₀ (P.av.nonneg _) hh n

private theorem finite_of_cover {R T : Type} [CommRing R] [CommRing T]
    [Algebra.FiniteType ℤ T] (f : T →+* R) (hf : Function.Surjective f)
    (hint : ∀ x, IsIntegral ℤ (f x))
    (n : ℕ) (hn : n ≠ 0) (hr : (n : R) = 0) : Finite R := by
  have hI : Algebra.IsIntegral ℤ R := by
    constructor
    intro x
    obtain ⟨y, rfl⟩ := hf x
    exact hint y
  have hF : Module.Finite ℤ R := Algebra.finite_iff_isIntegral_and_finiteType.mpr
    ⟨hI, Algebra.FiniteType.of_surjective f.toIntAlgHom hf⟩
  let : NeZero n := ⟨hn⟩
  let : Algebra (ZMod n) R := (ZMod.castHom (ringChar.dvd hr) R).toAlgebra
  have := Module.Finite.of_restrictScalars_finite ℤ (ZMod n) R
  exact Module.finite_of_finite (ZMod n)

private theorem finite (hS : S ≤ P.int) (h : S ≤ scalars p P)
    [Algebra.FiniteType ℤ S] (n : ℕ) :
    Finite (RingAt p P hS n) :=
  finite_of_cover (π p P hS n) Ideal.Quotient.mk_surjective
    (integral p P hS h n) _ (pow_ne_zero n p.property.ne_zero)
    (cast_pow p P hS n)

private theorem finiteType_closure {s : Set B} (hs : s.Finite) :
    Algebra.FiniteType ℤ (Subring.closure s) :=
  (Subalgebra.fg_iff_finiteType _).mp
    (Subalgebra.fg_def.mpr ⟨s, hs, Algebra.adjoin_int s⟩)

end
end Construction

open Construction

variable {B : Type} [Field B] [CharZero B]

theorem exists_of_price (p : Nat.Primes) (P : PriceAt B) (hp : P.av p.val < 1)
    (halg : Nonempty (AlgebraicClosure ℚ →+* B)) (base : Finset B) :
    ∃ L : LocalModel B p, L.toPriceAt = P ∧ ∀ x ∈ base, x ∈ L.O → ∀ i, x ∈ L.S i := by
  let O := scalars p P
  let s (i : ι B) := ((base : Set B) ∪ ((fun f : ℕ → B => f (prec i)) '' i.2)) ∩ O
  have hs (i) : (s i).Finite :=
    (base.finite_toSet.union (i.2.finite_toSet.image _)).inter_of_left _
  let S (i) := Subring.closure (s i)
  have hO (i) : S i ≤ O := Subring.closure_le.mpr fun _ h => h.2
  have hS (i) : S i ≤ P.int := (hO i).trans (scalars_le_int p P)
  have hft (i) : Algebra.FiniteType ℤ (S i) := finiteType_closure (hs i)
  have hev : ∀ (x : ℕ → B), (∀ n, x n ∈ O) → ∀ᶠ i in U B, x (prec i) ∈ S i := by
    intro x hx
    filter_upwards [eventually_ge_mem 0 {x}] with i hi
    exact Subring.subset_closure
      ⟨Or.inr ⟨x, hi.2 (Finset.mem_singleton_self x), rfl⟩, hx _⟩
  let L : LocalModel B p := {
    toPriceAt := P
    av_p_lt := hp
    hasQbar := halg
    O := O
    O_le_int := scalars_le_int p P
    mem_O_of_lt := lt_mem p P
    mem_O_of_alg := alg_mem p P
    S := S
    S_le_O := hO
    eventually_mem_S_seq := hev
    R := fun i => RingAt p P (hS i) (prec i)
    finite := fun i => Construction.finite p P (hS i) (hO i) _
    π := fun i => Construction.π p P (hS i) _
    π_surj := fun _ => Ideal.Quotient.mk_surjective
    π_eq_zero := fun _ => Ideal.Quotient.eq_zero_iff_mem }
  exact ⟨L, rfl, fun _ hx ho _ => Subring.subset_closure ⟨Or.inl hx, ho⟩⟩

/-- Copy to keep definitional equality of underlying ordinary price. -/
def withPrice {p : Nat.Primes} (L : LocalModel B p) (P : PriceAt B) (h : L.toPriceAt = P) :
    LocalModel B p :=
  { L with
    toPriceAt := P
    av_p_lt := by subst P; exact L.av_p_lt
    O_le_int := by subst P; exact L.O_le_int
    mem_O_of_lt := by subst P; exact L.mem_O_of_lt
    mem_O_of_alg := by subst P; exact L.mem_O_of_alg
    π_eq_zero := by subst P; exact L.π_eq_zero }

/-- Construct inner laboratory above any price over `p`. -/
def make (p : Nat.Primes) (P : PriceAt B) (hp : P.av p.val < 1)
    (halg : Nonempty (AlgebraicClosure ℚ →+* B)) (base : Finset B) :
    LocalModel B p :=
  (exists_of_price p P hp halg base).choose.withPrice P
    (exists_of_price p P hp halg base).choose_spec.1

theorem mem_make {p : Nat.Primes} {P : PriceAt B} {hp : P.av p.val < 1}
    {halg : Nonempty (AlgebraicClosure ℚ →+* B)} {base : Finset B} {x : B} (hx : x ∈ base)
    (ho : x ∈ (make p P hp halg base).O) (i : ι B) :
    x ∈ (make p P hp halg base).S i :=
  (exists_of_price p P hp halg base).choose_spec.2 _ hx ho i

end OAI.NumberTheory.Beal.LocalModel
end
end

end

section
-- merged from OAI.NumberTheory.Beal.ScaledModel.Construction

/-! Constructor for zoom laboratories. -/

@[expose] public section
noncomputable section
open NumberField OAI.NumberTheory.Transcendence.Arith Filter Topology
open scoped Classical

namespace OAI.NumberTheory.Beal.ScaledModel
open Cone

variable {K : Type} [Field K] [NumberField K]
variable (v : FinPlace K) (κ : ℝ)
variable {B : Type} [Field B] [CharZero B]
variable (emb : K →+* B)

open RingOfIntegers

@[no_expose] def makeBase : Finset B :=
  Finset.univ.image fun i => emb (basis K i)

variable (hq : Nonempty (AlgebraicClosure ℚ →+* B))

theorem make_mem (P : PriceAt B) (hp : P.av v.resPrime.val < 1)
    (x : 𝓞 K) (j : LocalModel.ι B) :
    emb x ∈ (LocalModel.make v.resPrime P hp hq (makeBase emb)).S j := by
  let e := emb.comp (algebraMap (𝓞 K) K)
  change e x ∈ _
  rw [← (basis K).sum_repr x, map_sum]
  apply Subring.sum_mem
  intro i hi
  rw [map_zsmul]
  apply Subring.zsmul_mem
  apply LocalModel.mem_make
  · exact Finset.mem_image.mpr ⟨_, hi, rfl⟩
  · exact LocalModel.mem_O_of_isIntegral _ (IsIntegral.map e.toIntAlgHom (RingOfIntegers.isIntegral _))

/-- Zoom lab from any family of prices, given the heated absolute value
identity and an algebraic closure of the rationals in the arena field. -/
def ofPrices {I : Type} (u : Ultrafilter I)
    (P : I → PriceAt B) (b t : I → ℝ)
    (b_pos : ∀ i, 0 < b i) (t_pos : ∀ i, 0 < t i)
    (tendsto_b : Tendsto b u atTop)
    (tendsto_bt : Tendsto (fun i => b i * t i) u (𝓝 κ))
    (bt_eq : 0 < κ → ∀ i, b i * t i = κ)
    (av_emb : ∀ i x, (P i).av (emb x) = v.abv x ^ t i) : ScaledModel v κ where
  B := B
  emb := emb
  I := I
  u := u
  lab i := LocalModel.make _ (P i) (by
    rw [← map_natCast emb, av_emb]
    exact Real.rpow_lt_one (v.abv.nonneg _) v.abv_resPrime_lt_one (t_pos i))
    hq (makeBase emb)
  b := b
  t := t
  b_pos := b_pos
  t_pos := t_pos
  tendsto_b := tendsto_b
  tendsto_bt := tendsto_bt
  bt_eq := bt_eq
  av_emb := av_emb
  emb_mem x i j := make_mem _ _ _ _ _ x j

end OAI.NumberTheory.Beal.ScaledModel
end
end

end

/-!
## ZLabs for Gauss zooms

Links empirical product formula prices to zoom laboratories.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Filter Topology

variable {K : Type} [Field K] [NumberField K]

namespace Gauss
variable {A : Type} [Field A] {i : K →+* A}

namespace Zoom
variable {S : System i} (Q : Zoom S)

theorem tendsto_b_real : Tendsto (fun j => (Q.b j : ℝ)) Q.U atTop :=
  tendsto_natCast_atTop_atTop.comp Q.tendsto_b

theorem b_pos_real (j : Q.I) : (0 : ℝ) < Q.b j :=
  Nat.cast_pos.mpr (Q.b_pos j)

theorem thermal_bt (κ : ℝ) (j : Q.I) : Q.b j * (κ / Q.b j) = κ :=
  mul_div_cancel₀ _ (Q.b_pos_real j).ne'

end Zoom

private theorem closure_nonempty (k : Type) [Field k] [Algebra k A] [IsAlgClosed A] :
    Nonempty (AlgebraicClosure k →+* A) :=
  ⟨(IsAlgClosed.lift (R := k)).toRingHom⟩

variable [CharZero A] [IsAlgClosed A]

theorem System.hasQbar (S : System i) : Nonempty (AlgebraicClosure ℚ →+* S.B) :=
  (closure_nonempty ℚ).map fun f => S.arena.emb.comp f

namespace Zoom
variable {S : System i} (Q : Zoom S)

/-- Cold zoom laboratory, built on the cold-simulating samples
(so at positive temperatures). -/
def coldLab (v : FinPlace K) : ScaledModel v 0 :=
  ScaledModel.ofPrices v 0 (S.arena.emb.comp i) S.hasQbar Q.U
    (fun j => S.lab (Q.cold v j)) (fun j => Q.b j) Q.t
    Q.b_pos_real Q.t_pos Q.tendsto_b_real Q.tendsto_t
    (fun h => (lt_irrefl _ h).elim)
    (fun j => S.av_base (Q.t_pos j) (Q.cold v j))

/-- Thermal zoom laboratory attached to a thermal zoom sample. -/
def thermalLab {v : FinPlace K} {κ : ℝ} (hκ : 0 < κ) (z : Q.Z v κ) : ScaledModel v κ :=
  ScaledModel.ofPrices v κ (S.arena.emb.comp i) S.hasQbar Q.U
    (fun j => S.lab (Q.pr z j)) (fun j => Q.b j) (fun j => κ / Q.b j)
    Q.b_pos_real (fun j => div_pos hκ (Q.b_pos_real j)) Q.tendsto_b_real
    (by simp only [Q.thermal_bt]; exact tendsto_const_nhds) (fun _ => Q.thermal_bt κ)
    (fun j => S.av_base (div_pos hκ (Q.b_pos_real j)) (Q.pr z j))

theorem coldLab_price (v : FinPlace K) (j : Q.I) :
    ((Q.coldLab v).lab j).toPriceAt = S.lab (Q.cold v j) := rfl

end Zoom
end Gauss

namespace ScaledModel

variable {v : FinPlace K} {κ : ℝ}

theorem hasQbar_for_scale (L : ScaledModel v κ) : Nonempty (AlgebraicClosure ℚ →+* L.B) := by
  obtain ⟨i,_⟩ := (show ∀ᶠ _ in L.u.toFilter, True from Eventually.of_forall fun _ => trivial).exists
  exact (L.lab i).hasQbar

/-- Change units. Preserves the arena field, outer index, and prices up to
rescaling. Rebuilds inner laboratory data. -/
def scale (L : ScaledModel v κ) (g : ℝ) (hg : 0 < g) : ScaledModel v κ :=
  ofPrices v κ L.emb L.hasQbar_for_scale L.u
    (fun i => (L.lab i).toPriceAt.scale hg)
    (fun i => g * L.b i) (fun i => L.t i / g)
    (fun i => mul_pos hg (L.b_pos i)) (fun i => div_pos (L.t_pos i) hg)
    (L.tendsto_b.const_mul_atTop hg)
    (L.tendsto_bt.congr (by intro; field_simp))
    (fun hκ i => Eq.trans (by field_simp) (L.bt_eq hκ i))
    (fun i x => by rw [Cone.PriceAt.scale_av, L.av_emb,
      ← Real.rpow_mul (v.abv.nonneg _), div_eq_mul_inv])

end ScaledModel
end OAI.NumberTheory.Beal
