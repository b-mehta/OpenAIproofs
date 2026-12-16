module

public import OAI.NumberTheory.Transcendence.Arith.Place.Below
import OAI.NumberTheory.Transcendence.Arith.Place.Product
public import OAI.NumberTheory.Transcendence.Arith.Galois

/-!
# Places over the bottom field

Identify its finite places with rational primes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith


namespace FinPlace

variable {K : Type*} [Field K] [NumberField K]

lemma resPrime_surjective : Function.Surjective (resPrime (K := K)) := by
  intro p
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨v, hv⟩ := pPlaces_nonempty K p.val
  exact ⟨v, Subtype.ext (mem_pPlaces.mp hv)⟩

lemma deg_one (v : FinPlace K) (h : Module.finrank ℚ K = 1) : v.deg = 1 :=
  Nat.le_antisymm (v.place.deg_le_finrank.trans h.le) v.deg_pos

lemma absNorm_of_rank_one (v : FinPlace K) (h : Module.finrank ℚ K = 1) :
    v.asIdeal.absNorm = v.resPrime.val := by
  rw [v.absNorm_eq, (mul_eq_one.mp (v.deg_one h)).2, pow_one]

end FinPlace

end OAI.NumberTheory.Transcendence.Arith
