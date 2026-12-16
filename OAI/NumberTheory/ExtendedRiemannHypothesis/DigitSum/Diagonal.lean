module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.Invariant
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.FiniteRead
import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Representation
import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.CenteredPrice
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.SpectralAlgebra
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Residue
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Width

/-!
# Initializing with output labels

We set the outputs `y` by concatenating two blocks: the first `m` digits
and a box of `extra m` further digits. The alphabet is the product of the
two blocks (over all lanes), and we hold the pair at each anchor.

For the hypothetical read appearing in the ledger, initially we just read
the first block. The price can be evaluated directly on this diagonal,
with the extra block as an independent factor. We keep all the final
copies present (in the manuscript's assembly estimate, one keeps just
the extra block). As `y` is a faithful encoding, this just means holding
the two blocks at the final site as well.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open NumberField Primes Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {K : Type} [Field K] [NumberField K] (Q : DigitPrime K)

section label

variable (m n : ℕ)

/-- Two blocks of fresh digits. -/
private abbrev Label : Type :=
  (Fin n → ZMod (Q.q ^ m)) × (Fin n → ZMod (Q.q ^ extra m))

variable {n}

private noncomputable def output (i : Fin n) (t : Label Q m n) : 𝓞 K :=
  Q.rep m (t.1 i) + Q.β m * Q.rep (extra m) (t.2 i)

private lemma red_output (t : Label Q m n) (i : Fin n) :
    Q.red m (output Q m i t) = t.1 i := by
  rw [output, map_add, Q.red_rep, map_mul, Q.red_β, zero_mul, add_zero]

private lemma output_injective : Function.Injective
    (fun t : Label Q m n => fun i => output Q m i t) := by
  intro t u h
  have h₀ : t.1 = u.1 := by
    funext i
    rw [← red_output, ← red_output, show output Q m i t = output Q m i u from congrFun h i]
  refine Prod.ext h₀ ?_
  funext i
  have e : output Q m i t = output Q m i u := congrFun h i
  rw [output, output, h₀] at e
  have h₁ := mul_left_cancel₀ (Q.β_ne_zero m) (add_left_cancel e)
  simpa using congrArg (Q.red (extra m)) h₁

private lemma output_width (i : Fin n) (t : Label Q m n) :
    WidthLE (output Q m i t) (outputWidth Q m) := by
  apply (WidthLE.add (Q.width_rep _ _) ((Q.width_β m).mul (Q.width_rep _ _))).mono
  have h := mul_nonneg (Nat.cast_nonneg (extra m)) Q.c_pos.le
  rw [outputWidth, add_le_add_iff_right]
  exact max_le (by linarith [Q.C_pos]) (by linarith)

variable (n)

/-- Diagonal product, with a given set of holdings. -/
private def diagonal (a : Finset Plane) : View Plane (Label Q m n) :=
  (View.copies a id).prod (View.copies a id)

private def emptyLows : Empty → Low Q (Label Q m n) := Empty.elim

variable (a : Finset Plane)

private lemma rel_diagonal (u : Plane) (x y : Label Q m n) :
    (diagonal Q m n a).rel u x y ↔ (u ∈ a → x = y) := by
  simp only [diagonal, View.rel_prod, View.rel_copies, id_eq, Prod.ext_iff, imp_and]

private lemma final_diagonal :
    (diagonal Q m n a).withFinal (emptyLows Q m n) (output Q m) =
      diagonal Q m n (insert finalSite a) := by
  ext
  simp only [View.withFinal, View.rel_sup, View.rel_withLows, rel_diagonal,
    IsEmpty.forall_iff, and_true, View.rel_copy, (output_injective Q m).eq_iff,
    Finset.mem_insert, or_imp]
  exact and_comm

private lemma price_diagonal {k : Type} [Field k] (p : ColdPrice k) :
    p.center (diagonal Q m n a) =
      (Cell.hull a).width * (n * (m * log Q.q)) +
        (Cell.hull a).width * (n * (extra m * log Q.q)) := by
  rw [diagonal, p.center_prod, p.center_copies, p.center_copies, Cell.width_hull,
    log_card_vec, log_card_vec]

private lemma price_read {k : Type} [Field k] (p : ColdPrice k) [FiniteRead] (f : Profile) :
    p.readCost (diagonal Q m n a) (residue Q m (output Q m)) f =
      n * (m * log Q.q) * ((f ⊔ Profile.span a).mass - (Profile.span a).mass) := by
  have e : residue (n := n) Q m (output Q m) = id ∘ Prod.fst :=
    funext fun _ => funext fun _ => red_output ..
  rw [e, diagonal, p.readCost_prod_fst, p.readCost_diag, log_card_vec]

end label

private lemma span_mass (a : Finset Plane) :
    (Profile.span a).mass = (Cell.hull a).width :=
  (Cell.width_eq_angular _).symm

variable {Q} {sa : ScaleParams} {s : Scale Q.q sa}
variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {D n : ℕ} {r : ReadFrame}

/-- Initialize with two blocks, held on the same set of anchors. -/
public lemma attainable_initial [FiniteRead] (fit : Fits Q D s) (hr : r.Good) :
    Attainable Q s H J D r n s.m := by
  refine ⟨Label Q s.m n, inferInstance, inferInstance, Empty, inferInstance,
    diagonal Q s.m n r.anchors, emptyLows Q s.m n, output Q s.m, output Q s.m,
    ⟨⟨nofun, by simpa using by positivity, by simpa using by positivity, nofun, nofun, nofun⟩,
    fun i u hu x x' h => by rw [(rel_diagonal Q _ _ _ u x x').1 h hu], output_width Q s.m,
    fun i e => (output_width Q _ i e).mono fit.initial, fun _ _ _ _ _ _ => by simp, ?_⟩⟩
  rw [final_diagonal, price_diagonal, price_diagonal, price_read, span_mass, Cell.hull_insert,
    sup_comm (Cell.seg _)]
  have h1 := hr.width
  have h2 := hr.integral.trans (sub_le_sub_right (Profile.mass_mono (sup_le_sup_left
    (Profile.span_mono (Finset.subset_insert finalSite r.anchors)) r.F)) _)
  have h3 := mul_nonneg (credit_nonneg s.m_le_N) (penalty_nonneg Q D)
  have hL := log_q_pos Q
  simp only [ReadFrame.cell, span_mass] at h1 h2
  simp only [charge, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, quota]
  linear_combination (n : ℝ) * extra s.m * log Q.q * h1 + (n : ℝ) * s.m * log Q.q * h2 +
    (n : ℝ) * h3

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
