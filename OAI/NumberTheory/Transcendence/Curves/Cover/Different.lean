module

public import OAI.NumberTheory.Transcendence.Curves.Cover.Frame
public import OAI.NumberTheory.Transcendence.Curves.Taylor.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Algebra.Field.GeomSum

/-!
# Tame different bounds

At a finite point, a frame evaluates on branches to give a matrix with
regular entries; when all branches defined, we prove its inverse has entries of order >−1. Similarly
at infinity after the frame weight shift. Orders here are relative to the base
coordinate: multiply by the ramification index in Laurent series.

The key is that the reduction of the evaluation matrix modulo the local
base parameter is injective on **constant** vectors by our frame properties.
Averaging rotations then lets us recognize constant terms of regular vectors,
controlling the inverse matrix.

Multiplying the trace-dual basis by d therefore makes it regular at all
finite points, with a controlled twist at infinity. This forces each weight
to be at most deg d.
We apply the results locally at zero to the cusp algebra, in particular
to show integrality of idempotents against any frame. Then we analyze
differentiation: a primitive whose derivative has at most a simple pole
is regular, in a sense normalized to the punctured line. The resulting
dimension count will give a lower bound on the number of independent periods.

* `Frame.traceDual_some`, `Frame.traceDual_none`,
  `Frame.d_traceDual_W`, `Frame.wt_le`
* `Frame.local_order_iff`, `Frame.branch_order_iff`
* `Cusp.evalBranch`, `Frame.order_cusp_iff`, `Frame.mulMat_idempotent`
* `LaurentSeries.euler` log-parameter derivative
* `Branch.euler_apply`, `d_delta_mem`, `smul_delta_mem_iff`,
  `finrank_W_sub`, `irregularity_le`
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open HahnSeries LaurentSeries

namespace LocalBounds
variable {k : Type} [Field k] {e : ℕ+}

private theorem average {u : kˣ} (hu : IsPrimitiveRoot (u : k) (e : ℕ))
    {s : k⸨X⸩} (hs : HasOrder s 0) :
    HasOrder (C ((e : ℕ) * s.coeff 0) -
      ∑ i ∈ Finset.range e, rescale (u^i) s) e := by
  refine hasOrder_iff.mpr fun j hj => ?_
  simp only [coeff_sub, coeff_sum, coeff_rescale]
  rcases lt_trichotomy j 0 with h|rfl|h
  · simp [hs.coeff_eq_zero h, h.ne]
  · simp
  lift j to ℕ using h.le
  have hj' := hu.pow_ne_one_of_pos_of_lt (by omega) (Int.ofNat_lt.mp hj)
  simp only [zpow_natCast, Units.val_pow_eq_pow_val, ← Finset.sum_mul]
  simp_rw [pow_right_comm _ _ j]
  rw [geom_sum_eq hj', pow_right_comm, hu.pow_eq_one]
  simp [show j ≠ 0 by omega]

variable [CharZero k] [IsAlgClosed k] {P I : Type} [Fintype I]
  (B : P → I → k⸨X⸩)
  (hB : ∀ p i, HasOrder (B p i) 0)
  (hrot : ∀ p (u : kˣ), u^(e:ℕ) = 1 → ∃ q, ∀ i, rescale u (B q i) = B p i)
  (hred : ∀ c : I → k, (∀ p, HasOrder (∑ i, C (c i) * B p i) e) → ∀ i, c i = 0)
include hB hrot hred

theorem detect (v : I → k⸨X⸩) (hv : ∀ i, HasOrder (v i) 0)
    (h : ∀ p, HasOrder (∑ i, v i * B p i) e)
    (i : I) : (v i).coeff 0 = 0 := by
  obtain ⟨x,hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (e:ℕ)
  let u := Units.mk0 x (hx.ne_zero e.ne_zero)
  have hu : IsPrimitiveRoot (u : k) (e : ℕ) := hx
  have hpow : u^(e:ℕ) = 1 := Units.ext (by simp [hu.pow_eq_one])
  refine (mul_eq_zero.mp (hred (fun i => (e:ℕ) * (v i).coeff 0) ?_ i)).resolve_left (by simp)
  intro p
  have ha : HasOrder (∑ i, (∑ j ∈ Finset.range e, rescale (u^j) (v i)) * B p i) e := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine hasOrder_sum fun j _ => ?_
    obtain ⟨q,hq⟩ := hrot p (u^j) (by rw [pow_right_comm, hpow, one_pow])
    simpa only [map_sum, map_mul, hq] using (h q).rescale (u^j)
  rw [← sub_add_cancel (∑ i, C ((e:ℕ) * (v i).coeff 0) * B p i)
    (∑ i, (∑ j ∈ Finset.range e, rescale (u^j) (v i)) * B p i)]
  refine HasOrder.add ?_ ha
  rw [← Finset.sum_sub_distrib]
  refine hasOrder_sum fun i _ => ?_
  rw [← sub_mul]
  exact ((average hu (hv i)).mul (hB p i)).mono (by omega)

theorem bound (v : I → k⸨X⸩) {n : ℤ}
    (h : ∀ p, HasOrder (∑ i, v i * B p i) n) :
    ∀ i, HasOrder (v i) (n + (1-e)) := by
  suffices ∀ m, (∀ i, HasOrder (v i) m) → ∀ i, HasOrder (v i) (n + (1-e)) by
    obtain ⟨m,hm⟩ := exists_forall_hasOrder v
    exact this m hm
  intro m
  induction m using (measure (fun m => (n + (1-e) - m).toNat)).wf.induction with
  | h m ih =>
    intro hm
    rcases le_or_gt (n + (1-e)) m with hm'|hm'
    · exact fun i => (hm i).mono hm'
    have hlt : (n + (1-e) - (m+1)).toNat < (n + (1-e) - m).toNat := by omega
    refine ih (m+1) hlt (fun i => hasOrder_iff.mpr fun j hj => ?_)
    rcases lt_or_eq_of_le (show j ≤ m by omega) with hj'|rfl
    · exact (hm i).coeff_eq_zero hj'
    have hzero := detect B hB hrot hred (fun i => single (-j) 1 * v i)
      (fun i => hasOrder_single_one_mul_iff.mpr (by simpa using hm i)) (by
        intro p
        simp only [mul_assoc, ← Finset.mul_sum, hasOrder_single_one_mul_iff]
        exact (h p).mono (by omega)) i
    simpa only [coeff_single_mul, one_mul, zero_sub, neg_neg] using hzero

end LocalBounds
open Polynomial hiding C expand
variable {k K : Type} [Field k] [Field K] {L : Line k} {A : Cover L}
  {ι : k →+* K} {I : Type}

theorem Branch.ordinary {x : K} {e : ℕ+}
    (p : A.Branch ι (some x) e)
    (hx : L.d.eval₂ ι x ≠ 0) (a : A) :
    HasOrder (p.val a) 0 := by
  obtain ⟨n,hn⟩ := exists_d_pow_smul_reg a
  have h := p.hasOrder_some hn
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, Branch.smul] at h
  refine cancel_order (mt (L.subst_poly_eq_zero ..).mp (pow_ne_zero _ L.ne)) h ?_
  rw [Line.order_subst_some, rootMultiplicity_eq_zero]
  · simp
  · rw [IsRoot, eval_map, eval₂_pow]
    exact pow_ne_zero _ hx
namespace Frame

variable (F : A.Frame I) {x : Option K} {e : ℕ+}

/-- Relative pole at the local point for the given basis vector. -/
def shift (x : Option K) (i : I) : ℤ :=
  match x with
  | some _ => 0
  | none => F.wt i

def localEntry (p : A.Branch ι x e) (i : I) : K⸨X⸩ :=
  single (F.shift x i * e) 1 * p.val (F i)

theorem regular_localEntry (p : A.Branch ι x e) (i : I) :
    HasOrder (F.localEntry p i) 0 := by
  rw [localEntry, hasOrder_single_one_mul_iff]
  cases x with
  | some x => simpa [shift] using p.hasOrder_some (F.mem_reg i)
  | none => simpa [shift] using p.hasOrder_none (F.mem_W i)

theorem rescale_localEntry (p : A.Branch ι x e) (i : I) (u : Kˣ)
    (hu : u^(e:ℕ) = 1) :
    rescale u (F.localEntry p i) =
      F.localEntry (p.rescale u hu) i := by
  rw [localEntry, localEntry, map_mul, rescale_single, zpow_mul', zpow_natCast, hu]
  simp

def localDual (p : A.Branch ι x e) (i : I) : K⸨X⸩ :=
  single (-(F.shift x i * e)) 1 * p.val (A.traceDual F.toBasis i)

theorem local_dot [Fintype I] [DecidableEq (A.Branch ι x e)]
    (he : A.Unwinds ι x e) (p q : A.Branch ι x e) :
    ∑ i, F.localDual q i * F.localEntry p i = if p = q then 1 else 0 := by
  rw [← he.isSplitting.dot F.toBasis p q]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [localDual, localEntry, mul_mul_mul_comm, single_mul_single, neg_add_cancel, mul_one,
    show single 0 (1:K) = (1:K⸨X⸩) from rfl, one_mul, mul_comm]

private theorem repr_sum [Fintype I] (r : I → L.R) (i : I) :
    F.repr (∑ j, r j • F j) i = r i := by
  classical
  simp [Finsupp.single_apply]
section Closed

variable [CharZero k] [IsAlgClosed k] [Fintype I]

private theorem red_some (x : k) (hx : L.d.eval x = 0)
    (he : A.Unwinds (.id k) (some x) e) (c : I → k)
    (h : ∀ p : A.Branch (.id k) (some x) e,
      HasOrder (∑ i, C (c i) * F.localEntry p i) e)
    (i : I) : c i = 0 := by
  let a := ∑ j, algebraMap k[X] L.R (Polynomial.C (c j)) • F j
  have ha : a ∈ A.reg := A.reg.sum_mem fun j _ => by
    rw [IsScalarTower.algebraMap_smul]
    exact A.reg.smul_mem (F.mem_reg j) _
  obtain ⟨b,hb,hba⟩ := divide_at_puncture hx he ha (by
    intro p
    simp only [a, map_sum, Branch.smul, Line.subst_poly, eval₂_C]
    simpa [localEntry,shift] using h p)
  have hpol : Polynomial.C (c i) = (X - Polynomial.C x) * F.coordPoly i b := by
    apply L.injective
    rw [_root_.map_mul, F.algebraMap_coordPoly hb, ← smul_eq_mul, ← Finsupp.smul_apply,
      ← map_smul, IsScalarTower.algebraMap_smul, hba]
    unfold a
    rw [repr_sum]
  simpa using congrArg (eval x) hpol
omit [IsAlgClosed k] in
private theorem red_none
    (he : A.Unwinds (.id k) none e) (c : I → k)
    (h : ∀ p : A.Branch (.id k) none e,
      HasOrder (∑ i, C (c i) * F.localEntry p i) e)
    (i : I) : c i = 0 := by
  obtain ⟨n,hn⟩ := (Set.finite_range F.wt).bddAbove
  have hn (j) : F.wt j ≤ n := hn ⟨j,rfl⟩
  let f (j) := Polynomial.C (c j) * X ^ (n - F.wt j)
  let a := ∑ j, algebraMap k[X] L.R (f j) • F j
  have ha : a ∈ A.reg := A.reg.sum_mem fun j _ => by
    rw [IsScalarTower.algebraMap_smul]
    exact A.reg.smul_mem (F.mem_reg j) _
  have hp (p : A.Branch (.id k) none e) :
      p.val a = single (-(n : ℤ)*e) 1 * ∑ j, C (c j) * F.localEntry p j := by
    simp only [a, map_sum, Branch.smul, Line.subst_poly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [f, localEntry, shift, single_pow, hn, ← mul_assoc, single_mul_single,
      show -(((n : ℤ)-F.wt j)*e) = -((n:ℤ)*e)+F.wt j*e by ring]
  have hw : a ∈ A.W ((n : ℤ)-1) := he.mem_W_iff.mpr ⟨ha,fun p => by
    rw [hp, hasOrder_single_one_mul_iff]
    exact (h p).mono (le_of_eq (by ring))⟩
  have hi := F.mem_W_iff.mp hw i
  unfold a at hi
  rw [F.repr_sum, Line.algebraMap_mem_Bdd] at hi
  by_contra hz
  have hc : Polynomial.C (c i) ≠ 0 := C_ne_zero.mpr hz
  specialize hi (mul_ne_zero hc (pow_ne_zero _ X_ne_zero))
  unfold f at hi
  rw [natDegree_mul hc (pow_ne_zero _ X_ne_zero), natDegree_C, natDegree_X_pow] at hi
  omega
private theorem localDual_closed_split (x : Option k)
    (he : A.Unwinds (.id k) x e) (p : A.Branch (.id k) x e) (i : I) :
    HasOrder (F.localDual p i) (1-e) := by
  have : DecidableEq (A.Branch (.id k) x e) := Classical.typeDecidableEq _
  by_cases hreg : ∃ y, x = some y ∧ L.d.eval y ≠ 0
  · obtain ⟨y,rfl,hy⟩ := hreg
    rw [localDual, hasOrder_single_one_mul_iff]
    exact (p.ordinary hy _).mono (by simp [shift]; have := e.pos; omega)
  rw [← zero_add ((1:ℤ)-e)]
  refine LocalBounds.bound F.localEntry F.regular_localEntry ?_ ?_ (F.localDual p)
    (fun q : A.Branch (.id k) x e => ?_) i
  · intro q u hu
    obtain ⟨r,rfl⟩ := (Branch.rescale_bijective u hu).surjective q
    exact ⟨r,fun _ => F.rescale_localEntry ..⟩
  · cases x with
    | none => exact F.red_none he
    | some x => exact F.red_some x (by_contra fun h => hreg ⟨x,rfl,h⟩) he
  · rw [F.local_dot he]
    split
    · exact hasOrder_one
    · exact hasOrder_zero _

omit [CharZero k] [IsAlgClosed k] in
theorem hasOrder_of_expand_strict {d : ℕ+} {n : ℤ} {s : k⸨X⸩}
    (h : HasOrder (expand d s) (d*n + 1)) :
    HasOrder s (n+1) := by
  refine hasOrder_iff.mpr fun j hj => ?_
  rw [← coeff_expand_mul d]
  exact h.coeff_eq_zero (Int.lt_add_one_iff.mpr
    (mul_le_mul_of_nonneg_left (by omega) (by positivity)))

private theorem localDual_closed {x : Option k}
    (p : A.Branch (.id k) x e) (i : I) :
    HasOrder (F.localDual p i) (1-e) := by
  obtain ⟨d,hd⟩ := A.exists_unwinds (.id k) x
  rw [show (1:ℤ)-e = - (e:ℤ)+1 by ring]
  apply hasOrder_of_expand_strict (d := d)
  have hh := F.localDual_closed_split x (hd.of_dvd (dvd_mul_right d e)) (p.expand d) i
  simpa [localDual, mul_assoc, mul_left_comm, sub_eq_add_neg, add_comm] using hh

end Closed
variable [CharZero k]

theorem bound_localDual (p : A.Branch ι x e) (i : I) :
    HasOrder (F.localDual p i) (1-e) := by
  have := F.finiteIndex
  let := Fintype.ofFinite I
  let g := algebraMap K (AlgebraicClosure K)
  let u := A.change (g.comp ι)
  have := charZero_of_injective_ringHom (g.comp ι).injective
  rw [← hasOrder_mapHom_iff g.injective]
  have hh := (u.frame F).localDual_closed
    ((u.branch (.id _) _ _).symm (p.map g)) i
  have he : (u.frame F).shift (x.map g) i = F.shift x i := by
    cases x <;> rfl
  rw [localDual, he, u.frame_toBasis, u.traceDual, u.basis_apply,
    u.branch_symm_apply, Branch.map_apply] at hh
  rwa [localDual, map_mul, mapHom_single, map_one]

theorem traceDual_some {x : K} (p : A.Branch ι (some x) e) (i : I) :
    HasOrder (p.val (A.traceDual F.toBasis i)) (1-e) := by
  simpa [localDual,shift] using F.bound_localDual p i

theorem traceDual_none (p : A.Branch ι none e) (i : I) :
    HasOrder (p.val (A.traceDual F.toBasis i)) (((F.wt i : ℤ)-1)*e + 1) := by
  have h := F.bound_localDual p i
  rw [localDual, hasOrder_single_one_mul_iff, shift] at h
  exact h.mono (le_of_eq (by ring))

theorem d_traceDual_reg (i : I) :
    L.d • A.traceDual F.toBasis i ∈ A.reg := by
  let g := algebraMap k (AlgebraicClosure k)
  refine reg_of_branch (ι := g) (IsAlgClosed.splits _) fun y hy => ?_
  obtain ⟨e,he⟩ := A.exists_unwinds g (some y)
  refine ⟨e,he,fun p => ?_⟩
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, Branch.smul]
  refine ((hasOrder_order _).mul (F.traceDual_some p i)).mono ?_
  have h : 1 ≤ rootMultiplicity y (L.d.map g) :=
    (rootMultiplicity_pos (Polynomial.map_ne_zero L.ne)).mpr
      (by rw [IsRoot, eval_map]; exact hy)
  have := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h) (show 0 ≤ (e : ℤ) by positivity)
  rw [Line.order_subst_some]
  omega

theorem d_traceDual_none (p : A.Branch ι none e) (i : I) :
    HasOrder (p.val (L.d • A.traceDual F.toBasis i))
      (-((L.d.natDegree : ℤ)+1-F.wt i)*e + 1) := by
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, Branch.smul]
  exact ((hasOrder_order _).mul (F.traceDual_none p i)).mono (le_of_eq (by
    rw [Line.order_subst_none]; ring))

theorem d_traceDual_W (i : I) :
    L.d • A.traceDual F.toBasis i ∈ A.W ((L.d.natDegree : ℤ)+1-F.wt i) :=
  Cover.mem_W_iff.mpr ⟨F.d_traceDual_reg i,
    fun _ _ _ _ p => (F.d_traceDual_none p i).mono (by omega)⟩

theorem wt_le (i : I) : F.wt i ≤ L.d.natDegree := by
  by_contra! h
  obtain ⟨e,he⟩ := A.exists_unwinds (algebraMap k (AlgebraicClosure k)) none
  have hh : 0 ≤ -((L.d.natDegree : ℤ)+1-F.wt i)*e :=
    mul_nonneg (by omega) (by positivity)
  have hz := he.zero (F.d_traceDual_reg i)
    (fun p => (F.d_traceDual_none p i).mono (by omega))
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R] at hz
  exact (A.traceDual F.toBasis).ne_zero i
    (L.d_unit.smul_left_cancel.mp (hz.trans (smul_zero _).symm))

end Frame
end OAI.NumberTheory.Transcendence.Curves.Cover

namespace LaurentSeries
open HahnSeries

variable {R : Type*} [CommRing R]

/-- X times the Laurent derivative. -/
def euler : R⸨X⸩ →ₗ[R] R⸨X⸩ :=
  LinearMap.mulLeft R (single 1 1) ∘ₗ derivative R

theorem euler_apply (s : R⸨X⸩) : euler s = single 1 1 * derivative R s := rfl

@[simp] theorem coeff_euler (s : R⸨X⸩) (i : ℤ) :
    (euler s).coeff i = (i : R) * s.coeff i := by
  rw [euler_apply, coeff_single_mul]
  simp [derivative_apply, hasseDeriv_coeff, zsmul_eq_mul]

@[simp] theorem euler_single (i : ℤ) (r : R) :
    euler (single i r) = single i ((i : R)*r) := by
  ext j
  by_cases h : j = i <;> simp [h]

@[simp] theorem euler_C (r : R) : euler (C r) = 0 := by simp

theorem HasOrder.euler {s : R⸨X⸩} {i : ℤ} (h : HasOrder s i) : HasOrder (euler s) i :=
  hasOrder_iff.mpr fun _ hj => by simp [h.coeff_eq_zero hj]

theorem hasOrder_euler_iff [CharZero R] [IsDomain R] {s : R⸨X⸩} {i : ℤ} (hi : i ≤ 0) :
    HasOrder (euler s) i ↔ HasOrder s i := by
  refine ⟨fun h => hasOrder_iff.mpr fun j hj => ?_, HasOrder.euler⟩
  have h' := h.coeff_eq_zero hj
  simpa [(hj.trans_le hi).ne] using h'

theorem euler_mul (s t : R⸨X⸩) : euler (s*t) = euler s*t + s*euler t := by
  ext i
  have hs := hasOrder_order s
  have ht := hasOrder_order t
  rw [coeff_euler, coeff_add, hs.coeff_mul ht, hs.euler.coeff_mul ht, hs.coeff_mul ht.euler,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_euler, coeff_euler, Int.cast_sub]
  ring

end LaurentSeries

namespace OAI.NumberTheory.Transcendence.Curves.Cover
open HahnSeries LaurentSeries
open Polynomial hiding C expand

variable {k K : Type} [Field k] [Field K] {L : Line k} {A : Cover L}
  {ι : k →+* K} {x : Option K} {e : ℕ+}

theorem Branch.euler_apply (p : A.Branch ι x e) (a : A) :
    euler (p.val a) = p.val (A.δ a) * euler (Line.coord x e) := by
  simpa only [p.t] using A.derivation_at p.val (fun b => euler (p.val b)) (by simp)
    (by intros; simp only [map_mul, euler_mul]; ring)
    (by simp) a

private theorem order_mul_iff {s t : K⸨X⸩} (hs : s ≠ 0) (n : ℤ) :
    HasOrder (s*t) n ↔ HasOrder t (n-s.order) := by
  refine ⟨fun h => cancel_order hs h (by omega), fun h => ?_⟩
  exact ((hasOrder_order s).mul h).mono (by omega)

variable [CharZero K] {a : A} {q : k[X]}

private theorem coord_euler (x : Option K) (e : ℕ+) :
    euler (Line.coord x e) ≠ 0 ∧
      (euler (Line.coord x e)).order = x.elim (-(e:ℤ)) (fun _ => e) := by
  cases x <;> simp [order_single]
theorem Branch.order_smul_delta_some {y : K} (p : A.Branch ι (some y) e)
    (hq : q ≠ 0) (n : ℤ) :
    HasOrder (p.val (q • A.δ a))
      (n + ((rootMultiplicity y (q.map ι) : ℤ)-1)*e) ↔
        HasOrder (euler (p.val a)) n := by
  rw [p.euler_apply, mul_comm (p.val _), order_mul_iff (coord_euler ..).1, (coord_euler ..).2,
    ← IsScalarTower.algebraMap_smul (R := k[X]) L.R, p.smul,
    order_mul_iff (mt (L.subst_poly_eq_zero ..).mp hq), Line.order_subst_some, Option.elim_some]
  ring_nf

theorem Branch.order_smul_delta_none (p : A.Branch ι none e)
    (hq : q ≠ 0) (n : ℤ) :
    HasOrder (p.val (q • A.δ a)) (-(n+q.natDegree-1)*e) ↔
      HasOrder (euler (p.val a)) (-n*e) := by
  rw [p.euler_apply, mul_comm (p.val _), order_mul_iff (coord_euler ..).1, (coord_euler ..).2,
    ← IsScalarTower.algebraMap_smul (R := k[X]) L.R, p.smul,
    order_mul_iff (mt (L.subst_poly_eq_zero ..).mp hq), Line.order_subst_none, Option.elim_none]
  ring_nf

variable {n : ℤ}

theorem smul_delta_mem [IsAlgClosed K] (hq : q ≠ 0)
    (hz : ∀ y : K, L.d.eval₂ ι y = 0 → q.eval₂ ι y = 0)
    (ha : a ∈ A.W n) :
    q • A.δ a ∈ A.W (n+q.natDegree-1) := by
  have := ι.charZero
  obtain ⟨e,he⟩ := A.exists_unwinds ι none
  refine he.mem_W_iff.mpr ⟨?_,
    fun p => (p.order_smul_delta_none hq _).mpr (p.hasOrder_none ha).euler⟩
  refine reg_of_branch (ι := ι) (IsAlgClosed.splits _) fun y hy => ?_
  obtain ⟨e,he⟩ := A.exists_unwinds ι (some y)
  have m := (rootMultiplicity_pos (p := q.map ι) (Polynomial.map_ne_zero hq)).mpr
    (by rw [IsRoot, eval_map]; exact hz y hy)
  exact ⟨e,he,fun p =>
    ((p.order_smul_delta_some hq _).mpr (p.hasOrder_some ha.1).euler).mono (by
      rw [zero_add]; exact mul_nonneg (by omega) (by positivity))⟩

theorem smul_delta_mem_iff [IsAlgClosed K] (hq : q ≠ 0)
    (hz : ∀ y : K, L.d.eval₂ ι y = 0 → rootMultiplicity y (q.map ι) = 1)
    (hn : 0 ≤ n) :
    q • A.δ a ∈ A.W (n+q.natDegree-1) ↔ a ∈ A.W n := by
  have := ι.charZero
  constructor
  · intro h
    obtain ⟨e,he⟩ := A.exists_unwinds ι none
    refine he.mem_W_iff.mpr ⟨?_,fun p =>
      (hasOrder_euler_iff (mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity))).mp
        ((p.order_smul_delta_none hq n).mp (p.hasOrder_none h))⟩
    refine reg_of_branch (ι := ι) (IsAlgClosed.splits _) fun y hy => ?_
    obtain ⟨e,he⟩ := A.exists_unwinds ι (some y)
    refine ⟨e,he,fun p =>
      (hasOrder_euler_iff le_rfl).mp ((p.order_smul_delta_some hq 0).mp ?_)⟩
    simpa [hz y hy] using p.hasOrder_some h.1
  · refine smul_delta_mem (ι := ι) hq fun y hy => ?_
    rw [← eval_map]
    exact (rootMultiplicity_pos (Polynomial.map_ne_zero hq)).mp (by rw [hz y hy]; decide)

variable [CharZero k] (A)
open Module

theorem finrank_W_sub {m n : ℤ} (hm : L.d.natDegree ≤ m+1) (hn : L.d.natDegree ≤ n+1) :
    (finrank k (A.W m) : ℤ) - finrank k (A.W n) = A.deg * (m-n) := by
  rw [A.frame.finrank_W m, A.frame.finrank_W n, Nat.cast_sum, Nat.cast_sum,
    ← Finset.sum_sub_distrib]
  have he : (A.deg : ℤ) * (m-n) = ∑ _ : Fin A.deg, (m-n) := by simp [mul_sub]
  rw [he]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := A.frame.wt_le i
  omega
variable [IsAlgClosed k] [Nontrivial A]
  {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Lower bound for the dimension of periods, given a linear test whose
vanishing only happens for differentials of functions. -/
theorem irregularity_le (S : Finset k) (hS : ∀ y, y ∈ S ↔ L.d.eval y = 0)
    (f : A →ₗ[k] V) (hf : ∀ a, f a = 0 → ∃ b, A.δ b = a) :
    1 + A.deg * ((S.card : ℤ) - 1) ≤ finrank k V := by
  set q : k[X] := (S.val.map fun s => X - Polynomial.C s).prod
  have hqd : q ∣ L.d := (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map
    ((Multiset.le_iff_subset S.nodup).mpr fun y hy => (mem_roots L.ne).mpr ((hS y).mp hy)))).trans
    (prod_multiset_X_sub_C_dvd L.d)
  have hu : IsUnit (algebraMap k[X] A q) := by simpa only [← IsScalarTower.algebraMap_apply] using
    (isUnit_of_dvd_unit (map_dvd _ hqd) L.d_unit).map (algebraMap L.R A)
  set n : ℤ := (L.d.natDegree : ℤ)
  have key (b : A) : q • A.δ b ∈ A.W (n + q.natDegree - 1) ↔ b ∈ A.W n :=
    smul_delta_mem_iff (ι := RingHom.id k)
      (monic_multiset_prod_of_monic _ _ fun s _ => monic_X_sub_C s).ne_zero (fun y hy => by
      classical
      rw [Polynomial.map_id, ← count_roots, roots_multiset_prod_X_sub_C]
      exact Multiset.count_eq_one_of_mem S.nodup ((hS y).mpr (by simpa using hy))) (by positivity)
  set m := n + q.natDegree - 1
  let g : A.W m →ₗ[k] V := f ∘ₗ LinearMap.mulLeft k (↑hu.unit⁻¹ : A) ∘ₗ (A.W m).subtype
  let h : A.W n →ₗ[k] A.W m := LinearMap.codRestrict (A.W m)
    (LinearMap.mulLeft k (algebraMap k[X] A q) ∘ₗ (A.δ : A →ₗ[k] A) ∘ₗ (A.W n).subtype)
    fun b => by simpa [Algebra.smul_def] using (key b).mpr b.2
  have hker : LinearMap.ker g ≤ LinearMap.range h := by
    intro x hx
    obtain ⟨b, hb⟩ := hf _ hx
    have hx' : q • A.δ b = x := by simp [Algebra.smul_def, hb, ← mul_assoc]
    exact ⟨⟨b, (key b).mp (hx' ▸ x.2)⟩,
      Subtype.ext (by simp [h, ← hx', Algebra.smul_def])⟩
  have := A.finite_W m
  have := A.finite_W n
  have := g.finrank_range_add_finrank_ker
  have := h.finrank_range_add_finrank_ker
  have := Submodule.finrank_mono hker
  have := Submodule.finrank_le (LinearMap.range g)
  have := Submodule.one_le_finrank_iff.mpr ((Submodule.ne_bot_iff (LinearMap.ker h)).mpr
    ⟨⟨1, A.W_mono (by positivity) A.one_mem_W⟩, by simp [h], by simp⟩)
  have := A.finrank_W_sub (m := m) (n := n) (by omega) (by omega)
  rw [(by simp [m, q, add_sub_assoc] : m - n = S.card - 1)] at this
  zify at *
  linarith

end OAI.NumberTheory.Transcendence.Curves.Cover
