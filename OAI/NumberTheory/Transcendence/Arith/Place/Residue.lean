module

public import OAI.NumberTheory.Transcendence.Arith.Place.Approx
public import OAI.NumberTheory.Transcendence.Arith.Local.Basic

/-! # Residue field of a completion -/

@[expose] public section
noncomputable section

open NumberField IsLocalRing

namespace OAI.NumberTheory.Transcendence.Arith
open Local

variable {K : Type*} [Field K] [NumberField K]

namespace FinPlace

variable (v : FinPlace K)

/-- Map on integers. -/
def intHom : 𝓞 K →+* integers v.place.Completion :=
  ((algebraMap K v.place.Completion).comp (algebraMap (𝓞 K) K)).codRestrict _
    (fun x => mem_integers.mpr (by
      rw [RingHom.comp_apply, Place.norm_algebraMap]; exact abv_le_one v x))

lemma norm_intHom (x : 𝓞 K) : ‖v.intHom x‖ = v.abv (x:K) :=
  v.place.norm_algebraMap x

/-- Reduction to the residue field. -/
def red : 𝓞 K →+* res v.place.Completion :=
  (residue _).comp v.intHom

lemma red_surjective : Function.Surjective v.red := by
  intro y
  obtain ⟨x,rfl⟩ := residue_surjective y
  obtain ⟨z,hz⟩ := v.approx_integer x x.prop zero_lt_one
  exact ⟨z,residue_eq_iff_norm.mpr hz⟩

@[simp] lemma red_eq_zero (x : 𝓞 K) : v.red x = 0 ↔ x ∈ v.asIdeal := by
  rw [red, RingHom.comp_apply, residue_eq_zero_iff_norm, norm_intHom, abv_lt_one_iff]

lemma ker_red : RingHom.ker v.red = v.asIdeal :=
  Ideal.ext fun _ => red_eq_zero ..

def residueEquiv : 𝓞 K ⧸ v.asIdeal ≃+* res v.place.Completion :=
  (Ideal.quotEquivOfEq v.ker_red.symm).trans
    (RingHom.quotientKerEquivOfSurjective v.red_surjective)

lemma card_res : Nat.card (res v.place.Completion) = v.asIdeal.absNorm :=
  (Nat.card_congr v.residueEquiv.toEquiv.symm).trans
    (Ideal.absNorm_eq_natCard v.asIdeal).symm

end FinPlace

lemma PPlace.card_res {p : ℕ} (v : PPlace K p) :
    Nat.card (res v.place.Completion) = v.val.asIdeal.absNorm :=
  v.val.card_res

end OAI.NumberTheory.Transcendence.Arith
