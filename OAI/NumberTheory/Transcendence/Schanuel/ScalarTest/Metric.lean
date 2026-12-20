module

public import OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.IntegerBand
import OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Permutation
import OAI.NumberTheory.Transcendence.Schanuel.Growth.Contractions

/-!
# Metric realization by spark
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter Register
open scoped Alphabet

namespace ScalarTest

variable {ι : Type} {M : DigitScale ι}
  (W : ScalarTest M) (s : Bool) {L : ι → ℕ}

variable [StateSpace.Facts] [DigitScale.Facts] [DigitPhase.DecodingBounds]

open Growth.LimitState

local notation "boundary" => step M.toScaledFamily (L + M.N) Unit L

variable (hL : Broad M L)
include hL

local notation "qid" => qIso_bitsChart M Unit (Eq.refl (L + M.N))

theorem day_glint : (W.day s L).rep.sq (W.spark s L) = 0 := by
  rw [spark_eq_run, StateFamily.sq_comm]
  have h := ((W.wick_represents s hL).run (fun i => (ComplexDigits.unit (L i)).symm)).pack
    (StateFamily.represents_anchor _ (fun i => ComplexDigits (M.N i) Unit) 1)
  exact h.close_run (qid).symm (W.day s L).represents

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel
