module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Space
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Hull

/-!
# Spatial results

Passage between `Rates` and TensorPrice prices with optional modularity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor WireGeometry
open Schanuel TensorPrice
open Filter Topology
open scoped Classical

variable {K F S T I : Type} [Field K] [Field F]

def back (σ : K →+* F) (p : Price F S) : Rates K S :=
  ⟨fun x => p (Obj.base σ x), (Full.rates p).base σ⟩

lemma back_obj (σ : K →+* F) (p : Price F S) (x : Obj K S) :
    back σ p x = p (Obj.base σ x) := rfl

lemma back_d (σ : K →+* F) (p : Price F S) :
    (back σ p).d = p.d := by
  funext a b; rw [Rates.d,back_obj,← Raw.base_obj,Raw.base_edge]; rfl

lemma Rates.back (p : Rates K S) :
    ∃ (E : Type) (_ : Field E) (σ : K →+* E) (q : Price E S),
      p = TensorRate.back σ q := by
  obtain ⟨E,_,σ,_,_,q,h⟩ := p.big
  exact ⟨E,_,σ,q,Subtype.ext (funext fun x => (h x).symm)⟩

theorem priceHull : PriceHull where
  hull := Crossing.hull
  joint p x f g h _ ht a b := Crossing.joint p f g h ht (fun i => Crossing.between p (a i) (b i)) x

theorem jointConvexity [PriceHull] : JointConvexity := by
  intro K S T _ p x f g h t ht a b
  obtain ⟨E,_,σ,q,rfl⟩ := p.back
  rw [back_d] at a b
  simp only [back_obj,← Obj.map_base]
  exact PriceHull.joint q _ f g h t ht a b

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
