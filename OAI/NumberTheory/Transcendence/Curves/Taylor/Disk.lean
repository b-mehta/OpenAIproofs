module

public import OAI.NumberTheory.Transcendence.Curves.Taylor.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import OAI.NumberTheory.Transcendence.Curves.RCost.Split
public import OAI.NumberTheory.Transcendence.Curves.Taylor.FiberMap

/-!
# Matching sheets over an ultrametric disk

Two geometric points are disk-matched when all regular function values at the second
are obtained by summing Taylor series at the first, with no choice of path.
Elementary properties here; existence over suitable disks as a separate result
(`DiskKit`, interface here).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence

open Filter
open scoped Topology

namespace Curves.Cover

variable {k : Type} [Field k] {L : Line k} (A : Cover L)

theorem hasse_hasse [CharZero k] (i j : ℕ) (a : A) :
    A.hasse i (A.hasse j a) = (i+j).choose j * A.hasse (i+j) a := by
  have e := Function.iterate_add_apply (A.δ : A → A) i j a
  rw [iterate_δ, iterate_δ, iterate_δ, ← nsmul_eq_mul j.factorial, map_nsmul, nsmul_eq_mul] at e
  apply smul_right_injective A (show (i.factorial : k) * j.factorial ≠ 0 by simp [Nat.factorial_ne_zero])
  beta_reduce
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_natCast, map_natCast]
  rw [← Nat.add_choose_mul_factorial_mul_factorial] at e
  push_cast at e
  linear_combination -e

end Curves.Cover
end OAI.NumberTheory.Transcendence
