module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.Plots
public import OAI.NumberTheory.Transcendence.AffineSol

/-!
# Plots of affine complex points
-/

@[expose] public section
noncomputable section

open Topology Filter OAI.NumberTheory.Transcendence.Analytic

namespace OAI.NumberTheory.Transcendence.Sol

variable {R A B : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [CommRing B] [Algebra R B]
  {ι : R →+* ℂ}
  {X : Type*} [TopologicalSpace X] [Plots X] {x : X} {k : Reg}

instance : Plots (Sol ι A) :=
  Plots.induced (fun y => (y : A → ℂ))

theorem regAt_coe_iff {f : X → Sol ι A} :
    RegAt k (fun x => (f x : A → ℂ)) x ↔ RegAt k f x :=
  (regAt_induced_iff _ isEmbedding.isInducing).symm

theorem regAt_iff {f : X → Sol ι A} :
    RegAt k f x ↔ ∀ᶠ y in 𝓝 x, ∀ a : A, RegAt k (fun x => f x a) y :=
  regAt_coe_iff.symm.trans regAt_pi'

theorem regAt_apply (p : Sol ι A) (a : A) : RegAt k (fun y => y a) p :=
  (regAt_coe_iff.mpr regAt_id).apply a

theorem regAt_comp (p : Sol ι B) (f : A →ₐ[R] B) :
    RegAt k (fun y => y.comp f) p :=
  regAt_iff.mpr <| Eventually.of_forall fun _ a => regAt_apply _ (f a)

end OAI.NumberTheory.Transcendence.Sol
