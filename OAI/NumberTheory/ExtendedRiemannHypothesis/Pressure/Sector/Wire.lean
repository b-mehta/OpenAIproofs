module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Defs
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Rate
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Geometric
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Sum
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.API


/-!
# The one-row one-tap system

Evaluate via the geometric partition sum. Each contributing sector
is exactly a shared word-label between the two sites.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor

variable {K L X I : Type} [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    (a : Graded K L X I) (x : X) (i : I)

private noncomputable def diag : ℕ →+ Deg X I :=
  (Finsupp.singleAddHom x).prod (Finsupp.singleAddHom i)

private theorem diag_fst (k : ℕ) : (diag x i k).1 x = k := Finsupp.single_eq_same
private theorem diag_snd (k : ℕ) : (diag x i k).2 i = k := Finsupp.single_eq_same

variable [Subsingleton X] [Subsingleton I] [Subsingleton L] [Nonempty L]
    (hcoeff : ∀ l d, a.coeff l d = if d.1 x = d.2 i then 1 else 0)

include hcoeff

omit [Subsingleton L] [Nonempty L] in
private theorem on_diag {n : ℕ} {d : Deg X I} {z}
    (h : a.sector n d z ≠ 0) :
    (∀ j, diag x i ((z.2 j).1 x) = z.2 j) ∧
    diag x i (∑ j, (z.2 j).1 x) = d := by
  have hd (j) : diag x i ((z.2 j).1 x) = z.2 j := by
    have ne := Finset.prod_ne_zero_iff.mp h _ (Finset.mem_univ j)
    rw [hcoeff] at ne
    refine Prod.ext (Finsupp.ext (fun y => ?_)) (Finsupp.ext (fun l => ?_))
    · rw [Subsingleton.elim y x, diag_fst]
    · rw [Subsingleton.elim l i, diag_snd]
      exact by_contra fun h => ne (ite_eq_right h)
  exact ⟨hd, by simp [map_sum, hd]⟩

private theorem cost_wire {n : ℕ} (hn : 0 < n) (k : ℕ) :
    a.cost p n (diag x i k) = ↑(‖a.tap i - a.row x‖ * Real.log (Nat.card (Word n k))) := by
  classical
  obtain ⟨_, _⟩ := Nat.card_pos_iff.mp (Word.card_pos hn k)
  let f (w : Word n k) : (Fin n → L) × Word n (diag x i k) :=
    (fun _ => Classical.arbitrary L, ⟨fun j => diag x i (w j), by rw [← map_sum, w.sum_eq]⟩)
  have hf : Function.Injective f := fun w w' h => Word.ext fun j => by
    simpa [f, diag_fst] using congrArg (fun z => (z.2 j).1 x) h
  have hs : a.sector n (diag x i k) = View.push f 1 := by
    funext z
    by_cases hz : z ∈ Set.range f
    · obtain ⟨w, rfl⟩ := hz
      simp [View.push_injective f hf, sector, f, hcoeff, diag_fst, diag_snd]
    · rw [View.push_of_notMem f 1 hz]
      by_contra h
      obtain ⟨h1, h2⟩ := on_diag a x i hcoeff h
      refine hz ⟨⟨fun j => (z.2 j).1 x, ?_⟩, Prod.ext (Subsingleton.elim _ _) (Word.ext h1)⟩
      simpa only [diag_fst] using congrArg (fun d => d.1 x) h2
  have hV : (a.sectorView n (diag x i k)).comap f = View.copies {a.tap i, a.row x} id := by
    refine View.ext fun s w w' => ?_
    simp [f, View.rel_copies, sectorView, Subsingleton.elim _ x, Subsingleton.elim _ i, diag_fst,
      diag_snd, Word.ext_iff]
    exact ⟨fun h hs j => hs.elim ((h j).2 i) ((h j).1 x),
      fun h j => ⟨fun _ hs => h (.inr hs) j, fun _ hs => h (.inl hs) j⟩⟩
  rw [cost, hs, ← p.cost_comap, hV, p.cost_copies (by simp), Flat.Cap.width_pair, dist_eq_norm]

theorem pressure_wire {b : ℝ} (hb : b < 0)
    (hscore : ∀ d : Deg X I, d.1 x = d.2 i → a.score d = b * d.1 x) :
    a.pressure p =
      (‖a.tap i - a.row x‖ * Real.log (1 / (1 - Real.exp (b / ‖a.tap i - a.row x‖))) : ℝ) := by
  let r := ‖a.tap i - a.row x‖
  have hr : 0 ≤ r := norm_nonneg _
  have rate_eq {n : ℕ} (hn : 0 < n) (k : ℕ) :
      a.rate p n (diag x i k) = (r * Real.log (Nat.card (Word n k)) + b * k) / n := by
    rw [rate, cost_wire p a x i hcoeff hn, WithBot.unbotD_coe,
      hscore _ (by rw [diag_fst, diag_snd]), diag_fst]
  apply le_antisymm
  · refine pressure_le _ (fun n hn d hs => ?_)
    obtain ⟨z, hz⟩ := Function.ne_iff.mp hs
    rw [← (on_diag a x i hcoeff hz).2, rate_eq hn]
    exact EReal.coe_le_coe ((Word.wire_le_iff hr hb).mp le_rfl n hn _)
  · by_contra! h
    obtain ⟨z, hz, hz'⟩ := EReal.exists_between_coe_real h
    refine hz'.not_ge (EReal.coe_le_coe ((Word.wire_le_iff hr hb).mpr (fun n hn k => ?_)))
    rw [← rate_eq hn, ← EReal.coe_le_coe_iff]
    refine (a.rate_le_pressure p hn ?_).trans hz.le
    rw [ne_eq, ← a.cost_eq_bot p, cost_wire p a x i hcoeff hn]
    exact WithBot.coe_ne_bot

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
