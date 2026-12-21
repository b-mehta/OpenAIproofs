/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

This file was modified.
-/
/-
The statement is from Formal Conjectures. The proof in this file was written for this repository.
It uses Mathlib's proofs for exponents 3 and 4, and Mathlib's reductions to odd prime exponents
and to coprime bases.
https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/NumberTheory/FLT/Basic.lean#L216-L234
-/
import Mathlib.NumberTheory.FLT.Three
import Mathlib.NumberTheory.FLT.Four
import OAI.NumberTheory.Beal.Pair
import OAI.NumberTheory.Beal.Cyclic.Rational
import OAI.NumberTheory.Beal.Cyclic.Bridge
import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
import OAI.NumberTheory.Beal.SpectralBound.Inequality

namespace OAI.NumberTheory.Beal

open Cyclic

/-- Fermat's Last Theorem: exponent 3 is Mathlib's `fermatLastTheoremThree`; an odd prime
`p ≥ 5` is the signature `(p, p, p)` of `Pair.allFour`, applied after dividing the three
bases by their gcd. -/
theorem fermatLastTheorem : FermatLastTheorem := by
  have rb := rationalBounds (global_of_spectral @Spectral.inequality localBridge)
  refine FermatLastTheorem.of_odd_primes fun p hp hodd => ?_
  rcases (show p = 3 ∨ 5 ≤ p by
    have := hp.two_le; rcases hodd with ⟨k, hk⟩; omega) with rfl | p5
  · exact fermatLastTheoremThree
  apply fermatLastTheoremWith_of_fermatLastTheoremWith_coprime
  intro a b c ha hb hc hg e
  have hab : (a^p).Coprime (b^p) := by
    apply Nat.coprime_of_dvd
    intro q hq qa qb
    have qc : q ∣ c^p := e ▸ dvd_add qa qb
    have hd : q ∣ Finset.gcd {a, b, c} id := by
      rw [Finset.dvd_gcd_iff]
      simp [hq.dvd_of_dvd_pow qa, hq.dvd_of_dvd_pow qb, hq.dvd_of_dvd_pow qc]
    rw [hg] at hd
    exact hq.one_lt.ne' (Nat.dvd_one.mp hd)
  have hr : ReducedExponent p := ⟨by omega, .inl hp⟩
  exact Pair.allFour rb hr hr hr (by omega) le_rfl le_rfl
    ⟨pow_pos (Nat.pos_of_ne_zero ha) _, pow_pos (Nat.pos_of_ne_zero hb) _,
      pow_pos (Nat.pos_of_ne_zero hc) _, hab,
      by rw [← e]; exact Nat.coprime_add_self_right.mpr hab.symm,
      by rw [← e, Nat.add_comm]; exact Nat.coprime_add_self_right.mpr hab,
      Or.inr (Or.inr e.symm)⟩

end OAI.NumberTheory.Beal
