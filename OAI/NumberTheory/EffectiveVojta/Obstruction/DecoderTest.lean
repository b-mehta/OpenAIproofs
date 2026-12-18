module

public import OAI.NumberTheory.EffectiveVojta.Obstruction.HelperAndTargetStacks
public import OAI.NumberTheory.ABC.Cost.Tail
public import OAI.NumberTheory.ABC.Cost.UpperDefs
import all OAI.NumberTheory.ABC.Cost.TailResult
import OAI.NumberTheory.ABC.Cost.TailRectangle
import OAI.NumberTheory.ABC.Cost.UpperBasic
import OAI.NumberTheory.ABC.ScaleLogs
public import OAI.NumberTheory.ABC.Cost.FocusSpec
import OAI.NumberTheory.ABC.Cost.RestoreTest

section
-- merged from OAI.NumberTheory.EffectiveVojta.Obstruction.StackRemainderBound

/-!
# Price bound for the stacked transport errors

The split condition gives horizontal and vertical rank bounds. The rectangle
lemma converts these into a price bound on the high-discrepancy terms. The
numerical estimates are from `OAI.NumberTheory.ABC.Cost.TailResult`.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage.Residue

open OAI.NumberTheory.ABC Cost OAI.NumberTheory.Transcendence.Tensor
open Fintype (card)
open Real (log exp)

variable {P : ProbeParameters} {T : ℕ} {d : Stage P T}
    {p : ℕ} [Fact p.Prime] (r : d.Residue p)

private abbrev errorStack :=
  tailTensor P.σ.beta d.minus d.plus (fun i j => Transport.red p (d.R i j))
    r.Fminus r.Fplus

private theorem horizontal_rank (hN : P.σ.N ≤ exp (labelCost P.σ)) :
    (hcut (errorStack r)).rank ≤
      exp (adjust P.σ + (log (card d.DN) + log (card (Fin P.σ.n → r.B)))) := by
  have hlabels : card (Fin P.σ.N) * exp (thresh P.σ * (-P.σ.kappa * P.σ.B)) ≤
      exp (thresh P.σ * (-P.σ.lam * P.σ.B)) := by
    refine le_trans (mul_le_mul_of_nonneg_right (by simpa using hN :
      (card (Fin P.σ.N) : ℝ) ≤ exp (labelCost P.σ)) (Real.exp_pos _).le) ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (rate_with_labels P.σ)
  have hlam : -P.σ.lam * P.σ.B ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr P.σ.lam_pos.le) P.σ.B_pos.le
  have hkappa : -P.σ.kappa * P.σ.B ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr P.σ.kappa_pos.le) P.σ.B_pos.le
  have hthresh : 2 * thresh P.σ ≤ P.σ.beta * P.σ.n := by rw [thresh]; exact le_of_eq (by ring)
  have rank_bound := rank_hcut_tail P.σ.beta d.minus d.plus
    (fun i j => Transport.red p (d.R i j)) r.Fminus r.Fplus hlam hkappa hthresh hlabels r.split
  rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  simpa only [errorStack, adjust, OAI.NumberTheory.Transcendence.MatrixApprox.LowRank, DN,
    Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, mul_pow]
    using rank_bound

private theorem vertical_rank (hN : P.σ.N ≤ exp (labelCost P.σ)) :
    (vcut (errorStack r)).rank ≤ exp (vertical P.σ) := by
  unfold errorStack
  refine le_trans (rank_vcut_tail ..) ?_
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_pow, vertical, Real.exp_add, Real.exp_nat_mul]
  gcongr
  · exact Real.le_exp_of_log_le d.size_minus
  · exact Real.le_exp_of_log_le d.size_plus

public theorem aspect_multi :
    log (card (Fin P.σ.n → r.V)) ≤ P.σ.n * P.σ.S ^ 5 + log (card (Fin P.σ.n → r.B)) := by
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, ← mul_add]
  exact mul_le_mul_of_nonneg_left r.aspect (Nat.cast_nonneg _)

/-- Price of the stack of high-discrepancy terms, before restoring
masks and probes. -/
public theorem tail_bound (R : UpperPrice (ZMod p)) {w : ℝ} {n : ℕ}
    (mid : R.HasMid w n) (hw : 2 ≤ w)
    (hn : Nat.card (TailIdx P.σ.n (Fin P.σ.N) d.D r.B r.V) ≤ n) :
    R.Cheap
      ((Layout.atom P.σ.scene.A _).prod
        ((Layout.atom P.σ.scene.L _).prod
          ((Layout.atom P.σ.scene.M _).prod (.atom P.σ.scene.T _))))
      (tailTensor P.σ.beta d.minus d.plus (fun i j => Transport.red p (d.R i j))
        r.Fminus r.Fplus)
      (dist P.σ.scene.L P.σ.scene.M * log (card d.DN) +
        dist P.σ.scene.A P.σ.scene.T * log (card (Fin P.σ.n → r.B)) - P.σ.n * P.σ.S ^ 180) := by
  have ht : 0 ≤ P.σ.scene.t :=
    one_div_nonneg.mpr (pow_nonneg P.σ.S_pos.le _)
  have hN : P.σ.N ≤ exp (labelCost P.σ) := Real.le_exp_of_log_le P.σ.log_N_le
  exact (R.cheap_rectangle P.σ.scene ht mid hw hn
    (horizontal_rank r hN) (vertical_rank r hN)).mono
    (budget P.σ _ (aspect_multi r))

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage.Residue
end

end

/-!
# Decoder as a test

Postcompose the stage decoder by the target probe; at the target
this restores the probe. This gives us the robust identities to
express the test errors by the tail (`Restore.test_error`). Then
the same restriction and price calculation as before gives the test
with cheap errors.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage.Residue

open OAI.NumberTheory.ABC Cost Restore OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ABC.Transport (red)

variable {P : ProbeParameters} {T : ℕ} {d : Stage P T}
  {p : ℕ} [Fact p.Prime] (r : d.Residue p)

local notation "down" => Int.castRingHom (ZMod p)

open scoped Kronecker in
private lemma restore (e : d.PlusN) :
    ∃ D : Matrix ((Fin P.σ.n → r.B) × d.Row) ((Fin P.σ.n → r.V) × d.Row) (ZMod p),
      (∀ i, Robust P.σ.beta D r.π (fun t => r.Fplus i t (e t)) (red p (d.diff i)) 0) ∧
      Robust P.σ.beta D r.π (fun t => r.Fplus P.star t (e t))
        (red p (d.probe P.star false)) (red p (d.probe P.star false)) := by
  obtain ⟨dec, hd⟩ := r.decode e
  refine ⟨(1 ⊗ₖ red p (d.probe P.star false)) * dec, ?_, ?_⟩
  · intro i g J hJ hg
    have : red p (d.diff i) = red p (d.probe i false) - red p (d.probe i true) :=
      Matrix.map_sub down (down).map_sub _ _
    rw [this, Matrix.mul_assoc, (hd i g J hJ hg).1, Matrix.mul_zero, Matrix.kronecker_zero]
  · intro g J hJ hg
    rw [Matrix.mul_assoc, (hd P.star g J hJ hg).2 rfl, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]

private lemma isStack (p : ℕ) [Fact p.Prime] (z : d.Blocks) :
    IsStack d.minus d.plus (fun i t => red p (d.R i t))
      (fun i _ => red p (z i)) (Int.castRingHom (ZMod p) ∘ d.stack z) := by
  intro a x i j y k e h
  rw [cast_stack_apply]
  split_ifs <;> rfl

/-- General error bound with input probes S decoding to probes Q. -/
private lemma cheap_error (R : UpperPrice (ZMod p))
    {w : ℝ} {n : ℕ} (mid : R.HasMid w n) (hw : 2 ≤ w)
    (hn : Nat.card (TailIdx P.σ.n (Fin P.σ.N) d.D r.B r.V) ≤ n)
    {S Q : Fin P.σ.N → Unit → Matrix d.Row d.Col (ZMod p)}
    {U U' : d.Index → ZMod p}
    (hU : IsStack d.minus d.plus (fun i t => red p (d.R i t)) S U)
    (hU' : IsStack d.minus d.plus (fun i t => red p (d.R i t)) Q U')
    (D : d.PlusN → Matrix ((Fin P.σ.n → r.B) × d.Row) ((Fin P.σ.n → r.V) × d.Row) (ZMod p))
    (hd : ∀ e i j, Robust P.σ.beta (D e) r.π (fun t => r.Fplus i t (e t)) (S i j) (Q i j)) :
    R.Cheap (d.layout.prod (.wire P.σ.scene.A P.σ.scene.T (Fin P.σ.n → r.B)))
      (act (feed r.Fminus) (readKernel D) U - tmul U' (wire (Fin P.σ.n → r.B) (ZMod p)))
      (d.referencePrice + dist P.σ.scene.A P.σ.scene.T * Real.log (Nat.card (Fin P.σ.n → r.B)) -
        P.σ.n * P.σ.S ^ 180) := by
  have hβ : 0 ≤ P.σ.beta := by unfold Scale.beta; positivity
  rw [test_error hU hU' hβ r.proj_minus r.proj_plus hd]
  have ht := r.tail_bound R mid hw hn
  have ht1 := R.tmul' ht (R.wire P.σ.scene.A P.σ.scene.L d.MinusN)
  have ht2 := R.tmul' ht1 (R.wire P.σ.scene.M P.σ.scene.T d.PlusN)
  have ht3 := R.tmul' ht2 (R.wire P.σ.scene.M P.σ.scene.T d.Row)
  refine R.mono' (R.res' ht3 (route_res ..)) ?_
  simp only [Nat.card_eq_fintype_card, referencePrice, StackBound.benchmark, StackBound.fee]
  exact le_of_eq (by abel)

/-- A two-site test with cheap errors. -/
public theorem test (R : UpperPrice (ZMod p))
    {w : ℝ} {n : ℕ} (mid : R.HasMid w n) (hw : 2 ≤ w)
    (hn : Nat.card (TailIdx P.σ.n (Fin P.σ.N) d.D r.B r.V) ≤ n) :
    HasTest R P.σ.scene.A P.σ.scene.T (Fin P.σ.n → r.B) (Fin P.σ.n → r.V) d.layout
      (down ∘ d.U) (down ∘ d.C)
      (d.referencePrice + dist P.σ.scene.A P.σ.scene.T * Real.log (Nat.card (Fin P.σ.n → r.B)) -
        P.σ.n * P.σ.S ^ 180) := by
  choose D hD using restore r
  refine ⟨feed r.Fminus, readKernel D, ?_, ?_, ?_, ?_⟩
  -- Locality of the test kernels
  · intro x y hxy
    funext p v
    unfold feed
    rw [hxy.1.1 rfl]
  · intro x y hxy
    funext q v u
    unfold readKernel
    rw [hxy.1.2.2.2 rfl, hxy.2 rfl]
  -- On the helper stack the ideal result is zero
  · have z : tmul (0 : d.Index → ZMod p) (wire (Fin P.σ.n → r.B) (ZMod p)) = 0 := by
      funext x
      simp
    rw [← sub_zero (act _ _ _), ← z]
    refine cheap_error r R mid hw hn (isStack p d.helpers)
      (IsStack.zero _ _ _) D ?_
    intro e i j
    unfold helpers
    split
    · rw [red, Matrix.map_zero (h := (down).map_zero)]
      exact Robust.zero _ _
    · exact (hD e).1 i
  -- On the singleton stack the ideal result is that same stack with a packet wire
  · have hc := isStack p (d.spike (d.probe P.star false))
    refine cheap_error r R mid hw hn hc hc D ?_
    intro e i j
    unfold spike
    split
    · next h => rw [h]; exact (hD e).2
    · rw [red, Matrix.map_zero (h := (down).map_zero)]
      exact Robust.zero _ _

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage.Residue
