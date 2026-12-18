module

public import OAI.NumberTheory.Transcendence.Shared.TaylorSeries
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import OAI.NumberTheory.Transcendence.Curves.Cover.Defs
public import OAI.NumberTheory.Transcendence.Curves.Punctured
public import OAI.NumberTheory.Transcendence.MatrixApprox.Defs
public import Mathlib.Analysis.Normed.Ring.Ultra
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Tape
public import OAI.NumberTheory.Transcendence.Shared.MatOp
public import OAI.NumberTheory.Transcendence.MatrixApprox.Basic
public import OAI.NumberTheory.Transcendence.MumfordTate.L.TapeAlgebra
public import OAI.NumberTheory.Transcendence.Shared.TaylorShift

section
-- merged from OAI.NumberTheory.Transcendence.MumfordTate.L.Payload

/-!
# Jets in a payload (§§L.2–9 of paper 1, analytic part)

This file states the complex-analytic jet programming theorem we need
(`JetTheorem`). It combines:

* uniform continuation for the good operation;
* localization (extraction of paths) for the terminal operation;
* the generic-rank mechanism for bridging two payloads.

Think of a payload as the same operator script in two languages:
a raw one over the ring of power series and a model one in flat coordinates.
It also specifies the changes of coordinates. With regularity and quantitative
bounds on this data, `JetTheorem` guarantees approximations of **single gates**,
each comprising many jet shortenings and station calls.

We allow bad conditioning in the raw coordinates, useful for working in
algebraic bundle frames with uniformity in the number of sheets (see the
application in §B). Analytic bounds can instead be expressed via
auxiliary physical coordinates. This setting handles even the *good* operation,
asked only to work modulo low rank. When bridging, raw coordinates suffice.

Norm bounds are mostly logarithmic; logs natural throughout. Inputs use
operator norms (on sup-norm spaces); results use `MatrixApprox.Near`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open Curves MatrixApprox
open Matrix
open scoped Kronecker Matrix.Norms.Operator

/-! ## Coordinate conventions -/

variable {K X X' Y Y' : Type}

/-- Taylor expansion of a function into matrices. -/
def matSeries (x : ℂ) (f : ℂ → Matrix Y X ℂ) :
    Matrix Y X (PowerSeries ℂ) :=
  of fun i j => taylorSeries x (fun z => f z i j)

end OAI.NumberTheory.Transcendence.MumfordTate.L
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.MumfordTate.L.TapeBounds

/-!
# Cost of jet programs

For the norm bounds here we use the supremum entry norm in ultrametric
spaces, and otherwise the ℓ∞ operator norm (max absolute row sum).
This convention makes rectangular multiplication always submultiplicative.
(The former is also an ℓ∞ operator norm, though not the one given by row
sums.)

`Paid b A` indicates the norm bound exp b in this convention.
There is no rank/dimension factor in the resulting tape bounds.

Logs natural throughout.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L

open Matrix MatrixApprox
open Real (exp)
open scoped Matrix.Norms.Operator Kronecker

variable {K U V W X Y : Type} [NormedField K]
  [Fintype U] [Fintype V] [Fintype W] [Fintype X] [Fintype Y]
  {a b : ℝ} {A B : Matrix U V K}

open Classical in
/-- Charge for adding two terms at the same cost bound. -/
def fee (K : Type) [NormedField K] : ℝ :=
  if IsUltrametricDist K then 0 else 1

theorem fee_le : fee K ≤ 1 := by unfold fee; split <;> norm_num

open Classical in
def Paid (b : ℝ) (A : Matrix U V K) : Prop :=
  if IsUltrametricDist K then MatSmall b A else ‖A‖ ≤ exp b

namespace Paid

theorem arch (h : ¬ IsUltrametricDist K) : Paid a A ↔ ‖A‖ ≤ exp a := by
  rw [Paid, ite_eq_right h]

theorem mono (h : Paid a A) (hab : a ≤ b) : Paid b A := by
  unfold Paid at *
  split_ifs at h ⊢
  · exact h.mono hab
  · exact h.trans (Real.exp_le_exp.mpr hab)

theorem of_op (h : ‖A‖ ≤ exp a) : Paid a A := by
  unfold Paid
  split
  · exact MatSmall.of_op h
  · exact h

theorem small (h : Paid a A) : MatSmall a A := by
  unfold Paid at h
  split at h
  · exact h
  · exact MatSmall.of_op h

theorem op {A : Matrix U V ℂ} (h : Paid a A) : ‖A‖ ≤ exp a := by
  have hc : ¬ IsUltrametricDist ℂ := by
    intro
    have := IsUltrametricDist.norm_natCast_le_one ℂ 2
    norm_num at this
  exact (arch hc).mp h

theorem zero : Paid a (0 : Matrix U V K) :=
  of_op (by rw [norm_zero]; exact Real.exp_nonneg _)

theorem one [DecidableEq U] : Paid 0 (1 : Matrix U U K) :=
  of_op (by rw [Real.exp_zero]; exact opNorm_one_le)

public theorem two_le_exp : 2 ≤ exp 1 := by
  simpa [one_add_one_eq_two] using Real.add_one_le_exp 1

theorem add (h : Paid a A) (k : Paid a B) : Paid (a + fee K) (A + B) := by
  unfold Paid fee at *
  split_ifs at h k ⊢
  · rw [add_zero]
    exact fun i j => (IsUltrametricDist.norm_add_le_max (A i j) (B i j)).trans
      (max_le (h i j) (k i j))
  · refine (norm_add_le ..).trans ((add_le_add h k).trans ?_)
    rw [Real.exp_add, ← mul_two]
    exact mul_le_mul_of_nonneg_left two_le_exp (Real.exp_nonneg _)

theorem mul (h : Paid a A) {B : Matrix V W K} (k : Paid b B) : Paid (a + b) (A * B) := by
  unfold Paid at *
  split_ifs at h k ⊢
  · intro i j
    rw [Matrix.mul_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_nonneg _)
      fun _ _ => norm_mul_le_exp (h ..) (k ..)
  · rw [Real.exp_add]
    exact (linfty_opNorm_mul ..).trans (mul_le_mul h k (norm_nonneg _) (Real.exp_nonneg _))

theorem kron (h : Paid a A) {B : Matrix X Y K} (k : Paid b B) :
    Paid (a + b) (A ⊗ₖ B) := by
  unfold Paid at *
  split_ifs at h k ⊢
  · exact fun _ _ => norm_mul_le_exp (h ..) (k ..)
  · rw [Real.exp_add]
    exact (opNorm_kronecker_le ..).trans (mul_le_mul h k (norm_nonneg _) (Real.exp_nonneg _))

theorem kron_one (h : Paid a A) (X : Type) [Fintype X] [DecidableEq X] :
    Paid a (A ⊗ₖ (1 : Matrix X X K)) := by
  simpa only [add_zero] using h.kron (one (U := X))

private theorem blocks_exp (n : ℕ) (a : ℝ) : n * exp a ≤ exp (a + n) := by
  rw [Real.exp_add, mul_comm]
  exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _)) (Real.exp_nonneg _)

theorem blocks {A : Matrix (U × X) (V × Y) K} (h : ∀ i j, Paid a (A.prodBlock i j)) :
    Paid (a + Fintype.card V * fee K) A := by
  unfold Paid fee at *
  split_ifs with hu
  · rw [mul_zero, add_zero]
    simp only [hu, ite_true] at h
    exact fun i j => h i.1 j.1 i.2 j.2
  · rw [mul_one]
    simp only [hu, ite_false] at h
    exact (opNorm_le_card_block (Real.exp_nonneg _) h).trans (blocks_exp ..)

theorem entries (h : MatSmall a A) : Paid (a + Fintype.card V * fee K) A := by
  unfold Paid fee
  split_ifs
  · rwa [mul_zero, add_zero]
  · rw [mul_one]
    exact h.op.trans (blocks_exp ..)

theorem conv (p q : ℕ) {F : Matrix Y X (PowerSeries K)}
    (h : ∀ i < p, Paid a (F.map (PowerSeries.coeff i))) :
    Paid (a + q * fee K) (conv p q F) := by
  rw [show (q : ℝ) = Fintype.card (Fin q) by rw [Fintype.card_fin]]
  refine blocks (fun i j => ?_)
  by_cases e : j.val ≤ i.val
  · rw [show (L.conv p q F).prodBlock i j = F.map (PowerSeries.coeff (i.val - j.val)) by
      ext; simp [L.conv, e]]
    exact h _ (by omega)
  · rw [show (L.conv p q F).prodBlock i j = 0 by ext; simp [L.conv, e]]
    exact zero

end Paid

end OAI.NumberTheory.Transcendence.MumfordTate.L
end
end

end

/-!
# Matrix series in the jet theory

Taylor expansion API, norm estimates in the sup operator norm, inverse
coordinate change formulas.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open Curves Matrix
open scoped Kronecker Matrix.Norms.Operator Polynomial PowerSeries Topology
open Filter Metric

section
variable {I J S T : Type} {f f' : ℂ → Matrix I J ℂ} {g : ℂ → Matrix J S ℂ}
  {x : ℂ} {r : ℝ}

theorem matSeries_apply (x : ℂ) (f : ℂ → Matrix I J ℂ) (i j) :
    matSeries x f i j = taylorSeries x (fun z => f z i j) := rfl

theorem matSeries_congr (h : f =ᶠ[𝓝 x] f') :
    matSeries x f = matSeries x f' := by
  refine Matrix.ext fun i j => taylorSeries_congr ?_
  filter_upwards [h] with z hz using congrArg (· i j) hz

theorem matSeries_const (x : ℂ) (C : Matrix I J ℂ) :
    matSeries x (fun _ => C) = C.map PowerSeries.C :=
  Matrix.ext fun _ _ => taylorSeries_const ..

theorem matSeries_poly (x : ℂ) (A : Matrix I J ℂ[X]) :
    matSeries x (fun z => A.map (Polynomial.eval z)) = asSeries (move x A) :=
  Matrix.ext fun _ _ => taylorSeries_polynomial ..

variable [Fintype I] [Fintype J] [Fintype S] [Fintype T]

theorem matSeries_mul (h : AnalyticAt ℂ f x) (k : AnalyticAt ℂ g x) :
    matSeries x (fun z => f z * g z) = matSeries x f * matSeries x g := by
  refine Matrix.ext fun i j => ?_
  simp only [matSeries_apply, Matrix.mul_apply]
  rw [taylorSeries_fun_sum (f := fun a z => f z i a * g z a j)
    (fun a _ => (h.op_apply i a).mul (k.op_apply a j))]
  exact Finset.sum_congr rfl fun a _ => taylorSeries_mul (h.op_apply i a) (k.op_apply a j)

theorem _root_.Matrix.hasSum_iff_entry {I J R α : Type*} [AddCommMonoid R]
    [TopologicalSpace R] {f : α → Matrix I J R} {A : Matrix I J R} {L : SummationFilter α} :
    HasSum f A L ↔ ∀ i j, HasSum (fun n => f n i j) (A i j) L := by
  unfold HasSum
  change Tendsto (fun s i j => (∑ n ∈ s, f n) i j) _ (𝓝 (fun i j => A i j)) ↔ _
  simp only [Matrix.sum_apply]
  exact tendsto_pi_nhds.trans (forall_congr' fun _ => tendsto_pi_nhds)

theorem matSeries_coeff (h : AnalyticAt ℂ f x) (n : ℕ) :
    (matSeries x f).map (PowerSeries.coeff n) = tcoeff f x n := by
  obtain ⟨r, hr, hb⟩ := eventually_nhds_iff_ball.mp h.eventually_analyticAt
  have hd : DifferentiableOn ℂ f (ball x r) := AnalyticOnNhd.differentiableOn hb
  refine Matrix.ext fun i j => coeff_taylorSeries_of_eventually_hasSum
    (a := fun n => tcoeff f x n i j) ?_ n
  filter_upwards [ball_mem_nhds x hr] with z hz
  refine (Matrix.hasSum_iff_entry.mp
    (Complex.hasSum_taylorSeries_on_ball hd hz) i j).congr_fun ?_
  intro k
  simp only [tcoeff, Matrix.smul_apply, smul_eq_mul]
  ring

theorem norm_matSeries_coeff_le (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall x r)) {C : ℝ}
    (hb : ∀ z ∈ sphere x r, ‖f z‖ ≤ C) (n : ℕ) :
    ‖(matSeries x f).map (PowerSeries.coeff n)‖ ≤ C / r ^ n := by
  rw [matSeries_coeff (hf x (mem_closedBall_self hr.le))]
  exact norm_tcoeff_le hr (hf.differentiableOn.diffContOnCl_ball Set.Subset.rfl) hb n


open Real

theorem paid_matSeries_coeff {a b : ℝ} (hr : exp (-a) ≤ r)
    (hf : AnalyticOnNhd ℂ f (closedBall x r))
    (hb : ∀ z ∈ sphere x r, ‖f z‖ ≤ exp b) (n : ℕ) :
    Paid (b + n * a) ((matSeries x f).map (PowerSeries.coeff n)) := by
  refine Paid.of_op ((norm_matSeries_coeff_le ((exp_pos _).trans_le hr) hf hb n).trans ?_)
  rw [exp_add, ← div_inv_eq_mul, ← exp_neg, ← mul_neg, exp_nat_mul]
  exact div_le_div_of_nonneg_left (exp_pos _).le (by positivity)
    (pow_le_pow_left₀ (exp_pos _).le hr n)

theorem paid_conv_matSeries (p q : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hr : exp (-a) ≤ r)
    (hf : AnalyticOnNhd ℂ f (closedBall x r))
    (hb : ∀ z ∈ sphere x r, ‖f z‖ ≤ exp b) :
    Paid (b + p * a + q) (conv p q (matSeries x f)) := by
  refine (Paid.conv (a := b + p * a) p q (fun i hi => (paid_matSeries_coeff hr hf hb i).mono
      (by gcongr))).mono ?_
  exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) fee_le)


/-! ## Action on finite jets -/

/-- Action by multiplication on `m`-jets at `x`. -/
abbrev germJet (m : ℕ) (x : ℂ) (f : ℂ → Matrix I J ℂ) :=
  conv m m (matSeries x f)

variable (m : ℕ)

section
omit [Fintype I] [Fintype J]
theorem germJet_congr (h : f =ᶠ[𝓝 x] f') :
    germJet m x f = germJet m x f' := by rw [germJet, matSeries_congr h]

theorem germJet_const (x : ℂ) (A : Matrix I J ℂ) :
    germJet m x (fun _ => A) = 1 ⊗ₖ A := by rw [germJet, matSeries_const, conv_map_C]

end

theorem germJet_mul (h : AnalyticAt ℂ f x) (k : AnalyticAt ℂ g x) :
    germJet m x (fun z => f z * g z) = germJet m x f * germJet m x g := by
  unfold germJet
  rw [matSeries_mul h k, conv_mul_conv le_rfl]


end
end OAI.NumberTheory.Transcendence.MumfordTate.L
