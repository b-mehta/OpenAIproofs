module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Archimedean

/-!
## Sparse support relabeling
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}

namespace LocalPrice
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

variable {σ : K →+* ℂ} (P : LocalPrice v (some σ) t)

lemma extend_local [Nonempty Y] {p : I → X} {q : I → Y}
    (h : ∀ i j a, LX.rel a (p i) (p j) → LY.rel a (q i) (q j)) :
    ∃ f, LX.Local LY f ∧ ∀ i, f (p i) = q i := by
  have ft (a) : Function.FactorsThrough (LY.coord a ∘ q) (LX.coord a ∘ p) :=
    fun i j e => LY.at_coord _ _ _ (h i j a ((LX.coord_eq_iff ..).mp e))
  choose g hg using fun a => (Function.factorsThrough_iff _).mp (ft a)
  let f x := LY.legEquiv.symm fun a => g a (LX.coord a x)
  have e x a : LY.coord a (f x) = g a (LX.coord a x) :=
    congrFun (LY.legEquiv.apply_symm_apply _) a
  refine ⟨f, fun a x y hr => ?_, fun i => LY.separate fun a => ?_⟩
  · rw [← LY.coord_eq_iff,e,e, LX.at_coord _ _ _ hr]
  · rw [← LY.coord_eq_iff,e]
    exact congrFun (hg a).symm i

lemma sparse [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] {x : X → K} {y : Y → K}
    (p : I → X) (q : I → Y)
    (hl : ∀ i j a, LX.rel a (p i) (p j) ↔ LY.rel a (q i) (q j))
    (he : ∀ i, x (p i) = y (q i))
    (hx : ∀ j, x j ≠ 0 → j ∈ Set.range p)
    (hy : ∀ j, y j ≠ 0 → j ∈ Set.range q) :
    P.ρ LX x = P.ρ LY y := by
  obtain ⟨f,lf,ef⟩ := extend_local (fun i j a => (hl i j a).mp)
  obtain ⟨g,lg,eg⟩ := extend_local (fun i j a => (hl i j a).mpr)
  let z (j : X × Y) := if ∃ i, (p i, q i) = j then x j.1 else 0
  have ex : x = z ∘ (fun j => (j,f j)) := funext fun j => by
    dsimp [z]
    split_ifs with c
    · rfl
    · exact by_contra fun h => c ((hx j h).elim fun i e => ⟨i, by rw [← e, ef]⟩)
  have ey : y = z ∘ (fun j => (g j,j)) := funext fun j => by
    dsimp [z]
    split_ifs with c
    · obtain ⟨i,h⟩ := c
      obtain rfl : q i = j := congrArg Prod.snd h
      rw [eg,he]
    · exact by_contra fun h => c ((hy j h).elim fun i e => ⟨i, by rw [← e, eg]⟩)
  rw [ex,ey]
  trans P.ρ (LX.prod LY) z
  · exact P.embed (LX.local_id.prod lf) (fun _ _ e => congrArg Prod.fst e) z
      fun j n => ite_eq_right fun ⟨i, e⟩ => n ⟨p i, e ▸ Prod.ext rfl (ef _)⟩
  · exact (P.embed (lg.prod LY.local_id) (fun _ _ e => congrArg Prod.snd e) z
      fun j n => ite_eq_right fun ⟨i, e⟩ => n ⟨q i, e ▸ Prod.ext (eg _) rfl⟩).symm

end LocalPrice
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
