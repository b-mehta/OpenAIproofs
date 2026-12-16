module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.Chebotarev
public import OAI.NumberTheory.Transcendence.Arith.CFT.Spec
import Mathlib.GroupTheory.FiniteAbelian.Duality
public import OAI.NumberTheory.Transcendence.Arith.Prime.PrimeIdeal
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Henselian
import OAI.NumberTheory.Transcendence.Arith.Adele.Ray
import OAI.NumberTheory.Transcendence.Arith.Relative
-- Use private lemmas about HasMean

/-!
# Chebotarev via cyclic preimages

For finite G and g ∈ G, rational prime p, count pairs (v,x):
v of degree one over p and x ∈ G conjugating a Frobenius representative
into g. We bound this count (cofinitely) by a weight with natural
mean one. This already implies Chebotarev, since summing the bounds
over all g gives no room left over.

Use the fixed field L of the preimage of H = zpowers g:
lift each pair (v,x) to a place w of L over v with g as a
Frobenius; as at most |H| pairs map to a given w, we need only count
primes of L giving g in its cyclic extension. Here use characters
and `PIT`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.Chebotarev

open Arith Arith.Local Arith.CFT Arith.Prime.PIT Filter
open scoped Classical

variable {K : IntermediateField ℚ ℂ} [NumberField K]
variable {G : Type} [Group G]

namespace Abelian

variable (q : GK K →* G) (sur : Function.Surjective q)
    (ho : IsOpen (q.ker : Set (GK K)))

def hits (g : G) (p : Nat.Primes) :=
  (ones K p).filter fun v => ∃ σ ∈ Frobs v, q σ = g

def eval (χ : G →* (↥qbar)ˣ) : G →* ℂ :=
  (qbar.val.toMonoidHom.comp (Units.coeHom _)).comp χ

def gal (χ : G →* (↥qbar)ˣ) : GalChar K :=
  ⟨(Units.coeHom _).comp (χ.comp q), Subgroup.isOpen_mono
    (fun x hx => by
      change ((χ (q x)) : qbar) = 1
      rw [MonoidHom.mem_ker.mp hx, map_one, Units.val_one]) ho⟩

open scoped IsMulCommutative in
lemma orthog [IsMulCommutative G] [Finite G] [Fintype (G →* (↥qbar)ˣ)] (g : G) :
    ∑ χ, eval χ g = if g = 1 then (Nat.card G : ℂ) else 0 := by
  split_ifs with h
  · rw [h, ← CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G qbar]
    simp [Nat.card_eq_fintype_card]
  obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G qbar h
  have ne : eval χ g ≠ 1 :=
    fun he => hχ (Units.ext (Subtype.ext he))
  by_contra hn
  apply ne
  apply mul_right_cancel₀ hn
  rw [Finset.mul_sum, one_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft χ) _ _ fun _ => rfl

variable [Reciprocity]

def ψ (χ : G →* (↥qbar)ˣ) : Hecke K := (gal q ho χ).hecke

include sur in
lemma ψ_eq_one (χ : G →* (↥qbar)ˣ) :
    ψ q ho χ = 1 ↔ χ = 1 := by
  rw [ψ, ← GalChar.hecke_one, GalChar.injective_hecke.eq_iff]
  constructor
  · intro he
    refine MonoidHom.ext fun g => ?_
    obtain ⟨σ, rfl⟩ := sur g
    exact Units.ext (show gal q ho χ σ = 1 from he ▸ rfl)
  · rintro rfl; exact CFT.Char.ext fun _ => rfl

variable [Finite G] [IsMulCommutative G]

lemma local_sum [Fintype (G →* (↥qbar)ˣ)] (g : G) (v : FinPlace K)
    (hu : ∀ χ, (ψ q ho χ).Unramified v) (σ : GK K) (hσ : σ ∈ Frobs v) :
    ∑ χ, eval χ g * ((ψ q ho χ).euler v : ℂ) =
      if q σ = g then (Nat.card G : ℂ) else 0 := by
  obtain ⟨p, ι, rfl, hσ⟩ := hσ
  refine (Finset.sum_congr rfl (fun χ _ => show _ = eval χ (g * (q σ)⁻¹) by
    rw [ψ, (gal q ho χ).match_hecke.euler ι (hu χ)
      (g := σ⁻¹) (by rwa [inv_inv]), map_mul, ← map_inv q]
    rfl)).trans ?_
  rw [orthog, mul_inv_eq_one, eq_comm (a := g)]

end Abelian

end OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.Chebotarev
