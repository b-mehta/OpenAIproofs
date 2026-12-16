module

import OAI.NumberTheory.Transcendence.Arith.Local.Unramified
import OAI.NumberTheory.Transcendence.Arith.Local.CycloBasis
import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import OAI.NumberTheory.Transcendence.Shared.ModCyc
public import Mathlib.RingTheory.RamificationInertia.Basic
public import OAI.NumberTheory.Transcendence.Arith.Local.Place
public import OAI.NumberTheory.Transcendence.Torsion.ZHat

/-!
# Complete splitting and cyclotomic characters

This file relates complete splitting to Galois groups and embeddings;
computes cyclotomic characters on Frobenius and inertia; and proves
surjectivity results, including for the p-adic character on local inertia.
See headers of `Local.Basic` and `Local.Action` for scoped instances.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IntermediateField Filter
open scoped Topology

variable {p : ℕ} [Fact p.Prime]

/-! ### Complete splitting -/

/-! ### Global cyclotomic characters -/

theorem modCyc_eq_iff {n : ℕ} [NeZero n] {z : qbar} (hz : IsPrimitiveRoot z n)
    (σ : GQ) (u : (ZMod n)ˣ) :
    modCyc n σ = u ↔ σ z = z ^ u.val.val := by
  rw [modCyc_spec σ hz.pow_eq_one]
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  exact Units.ext (ZMod.val_injective _ (hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h))

/-! ### Inertia surjectivity at p -/

theorem exists_inertia_of_primitive {n : ℕ} {x y : Qpbar p}
    (hx : IsPrimitiveRoot x (p ^ n)) (hy : IsPrimitiveRoot y (p ^ n)) :
    ∃ g ∈ inertia p, g x = y := by
  cases n with
  | zero =>
      have hx' : x = 1 := by simpa using hx.pow_eq_one
      have hy' : y = 1 := by simpa using hy.pow_eq_one
      exact ⟨1, one_mem _, hx'.trans hy'.symm⟩
  | succ n =>
      have hn := norm_p p (unram p)
      have hd := unramNorm_unram p
      have h : IsConjRoot (unram p) y x :=
        (hy.ultra_minpoly hn hd).trans (hx.ultra_minpoly hn hd).symm
      obtain ⟨g, hg⟩ := h.exists_algEquiv
      refine ⟨g.restrictScalars ℚ_[p], ?_, hg⟩
      rw [← fixingSubgroup_unram, IntermediateField.mem_fixingSubgroup_iff]
      exact fun z hz => g.commutes ⟨z, hz⟩

variable (ι : qbar →+* Qpbar p)

theorem modCyc_inertia_surjective (n : ℕ) (u : (ZMod (p ^ n))ˣ) :
    ∃ g ∈ inertia p, modCyc (p ^ n) (resQ ι g) = u := by
  have hz := isPrimitiveRoot_tateRoot (p ^ n)
  have hz' := hz.map_of_injective ι.injective
  obtain ⟨g, hg, he⟩ := exists_inertia_of_primitive hz'
    (hz'.pow_of_coprime _ (ZMod.val_coe_unit_coprime u))
  refine ⟨g, hg, (modCyc_eq_iff hz ..).mpr (ι.injective ?_)⟩
  rw [resQ_apply, he, map_pow]

theorem modCyc_inertia_prime_surjective (u : (ZMod p)ˣ) :
    ∃ g ∈ inertia p, modCyc p (resQ ι g) = u := by
  have h := modCyc_inertia_surjective ι 1
  rw [pow_one] at h
  exact h u

variable (p)

variable {p}

/-! ### Evaluation away from p -/

namespace IsGeoFrob

variable {q : ℕ} {g : GQp p} {n : ℕ}

theorem modCyc_inv (hg : IsGeoFrob g q) (hn : ¬ p ∣ n) :
    (modCyc n (resQ ι (g⁻¹))).val = q := by
  have : NeZero n := ⟨by rintro rfl; exact hn (dvd_zero _)⟩
  apply injective_tateChar
  rw [← gal_tateRoot, tateChar_natCast]
  apply ι.injective
  rw [resQ_apply, map_pow]
  exact hg.root hn (by rw [← map_pow, tateRoot_pow, map_one])

theorem modCyc_mul (hg : IsGeoFrob g q) (hn : ¬ p ∣ n) :
    (modCyc n (resQ ι g)).val * q = 1 := by
  rw [← hg.modCyc_inv ι hn, map_inv, map_inv]
  exact Units.mul_inv _

end IsGeoFrob

theorem modCyc_inertia {g : GQp p} (hg : g ∈ inertia p)
    {n : ℕ} (hn : ¬ p ∣ n) : modCyc n (resQ ι g) = 1 :=
  Units.ext (by simpa using (isGeoFrob_one.mpr hg).modCyc_mul ι hn)

variable {ι} {K : IntermediateField ℚ ℂ}

namespace IsGeoFrobK

variable {σ : GK K} {n : ℕ}

theorem modCyc_inv (h : IsGeoFrobK K ι σ) (hn : ¬ p ∣ n) :
    (modCyc n ((σ : GQ)⁻¹)).val = resCard K ι := by
  obtain ⟨g, hg, he⟩ := h
  rw [← he, ← map_inv]
  exact hg.2.modCyc_inv ι hn

end IsGeoFrobK

end OAI.NumberTheory.Transcendence.Arith.Local
