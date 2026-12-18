module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Integers reduced modulo large numbers -/

@[expose] public section

namespace OAI.Algebra

open Filter

/-- A nonzero integer stays nonzero modulo every large enough `p`. -/
lemma eventually_intCast_ne_zero {n : ℤ} (h : n ≠ 0) : ∀ᶠ p : ℕ in atTop, (n : ZMod p) ≠ 0 :=
  (eventually_gt_atTop n.natAbs).mono fun _ hp e => h
    (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e)
      (by rwa [Int.natAbs_natCast]))

end OAI.Algebra
