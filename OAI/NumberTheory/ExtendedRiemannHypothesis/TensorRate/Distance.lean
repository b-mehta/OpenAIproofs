module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Restriction
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.BaseChange

/-!
# Prices of placements

Building especially on TensorPrice.Labels. Passing through a TensorPrice
price on a larger field gives all its cost laws on arbitrary rates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor Schanuel TensorPrice
open scoped Classical
variable {K F S T I J X : Type} [Field K] [Field F]

namespace PlacementMetric

variable (p : Price K S)

lemma d_self (a : S) : p.d a a = 0 := by
  apply p.pure_cost
  exact Layout.At.pure (s := a) (fun _ _ e =>
    congrArg (wire _ K) (Prod.ext (e.1 rfl) (e.2 rfl)))

lemma triangle (a b c : S) : p.d a c ≤ p.d a b + p.d b c :=
  (p.res (wiring.join a b c (Fin 2))).trans (p.mul_le _ _)

lemma pair (a b : S) : p.width (cond · a b) = p.d a b := by
  rw [p.d_symm,Price.d,Raw.edge_label,Price.width,
    show (cond · a b) = (fun i : Bool => if i then a else b)
      from funext fun i => by cases i <;> rfl]

@[implicit_reducible] def pseudo : PseudoMetricSpace S where
  dist := p.d
  dist_self := d_self p
  dist_comm := p.d_symm
  dist_triangle := triangle p

lemma pull_eq (f g : T → S) (h : ∀ i, p.d (f i) (g i) = 0) :
    p.pull f = p.pull g := by
  apply Subtype.ext
  funext x
  obtain ⟨r,rfl⟩ := x.exists_rep
  have h' : ∀ i, p.d (g i) (f i) = 0 := fun i => (p.d_symm ..).trans (h i)
  let b := p.move r r.lay.finite_supp.toFinset (by simp)
  exact le_antisymm (by simpa [h] using b f g) (by simpa [h'] using b g f)

lemma separate :
    ∃ (B : Type) (_ : MetricSpace B) (f : S → B) (q : Price K B),
      q.d = dist ∧ Function.Surjective f ∧ q.pull f = p := by
  let := pseudo p
  let f : S → SeparationQuotient S := SeparationQuotient.mk
  have surj : Function.Surjective f := SeparationQuotient.surjective_mk
  obtain ⟨g,hg⟩ := surj.hasRightInverse
  refine ⟨_,inferInstance,f,p.pull g,?_,surj,?_⟩
  · funext a b
    rw [Price.d_pull]
    exact congrArg₂ dist (hg a) (hg b)
  · apply Subtype.ext
    funext x
    rw [Price.pull_apply,Price.pull_apply,Obj.map_map]
    have eq := pull_eq p (g ∘ f) id (fun i => by
      change dist (f (g (f i))) (f i) = _
      rw [hg,dist_self])
    rw [← Price.pull_apply,eq,Price.pull_apply,Obj.map_id]


end PlacementMetric

lemma base_tensor (σ : K →+* F) [Finite X] (L : Layout S X) (t : X → K) :
    Obj.base σ (Raw.of L t).obj = (Raw.of L (σ ∘ t)).obj := rfl

lemma base_sum (σ : K →+* F) [Finite X] [Fintype J] (L : Layout S X) (t : J → X → K) :
    Obj.base σ (Raw.of L (∑ j, t j)).obj = (Raw.of L (∑ j, σ ∘ t j)).obj := by
  rw [base_tensor, show σ ∘ (∑ j, t j) = ∑ j, σ ∘ t j by ext; simp]

lemma Reads.field {L : Layout S X} {t : J → X → K} {s : S}
    (h : Reads L t s) (σ : K →+* F) : Reads L (fun j => σ ∘ t j) s := by
  intro i j x y a b
  exact h i j x y (by simpa using a) (by simpa using b)

lemma rates_rules (p : Rates K S) : PlacementRules p := by
  obtain ⟨E,_,σ,_,_,q,g⟩ := p.big
  have D : p.d = q.d := (funext fun a => funext (g.d a)).symm
  have W {I : Type} [Finite I] (f : I → S) : p.width f = q.width f := (g.width f).symm
  exact {
    width_mono := fun _ _ h => by rw [W,W]; exact q.width_mono h
    width_pair := fun _ _ => by rw [D,W,PlacementMetric.pair]
  }

theorem placementRules : Placements where
  rules := rates_rules

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
