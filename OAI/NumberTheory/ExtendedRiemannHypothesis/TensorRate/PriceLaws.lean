module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic

/-!
# Interfaces for rates

* `PriceCorrespondence` ordinary spectra identification. In particular
  outside number fields: the dual ticket formalism of TensorPrice gives
  exactly rates.
* `PriceHull` joint convexity & CAT hull on TensorPrice prices.
* `LabelCopyBound` copying on TensorPrice prices (infinite fields).
* `Recession` dilation limits on a flat.
* `RankLine` existence of the line for TensorPrice prices.

These don't depend on knowing existence of flat prices above dimension 1.
(This matters for one application.)

Also:

* `ProfileSpan` identifies with an earlier plane convention.
* `Planar` existence of floor price.

For more API on TensorPrice prices also try TensorPrice.Labels onwards. In
particular, if trying *not* to invoke existence of the plane, don't
use TensorPrice.Laws (which includes the plane);
e.g., TensorPrice.AsymptoticOrder.of_prices instead of Laws.compare.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

class PriceCorrespondence : Prop where
  rates {K S : Type} [Field K] (p : Price K S) : IsRates (p : Obj K S → ℝ)

  price {K S : Type} [Field K] (h : ¬ NumberField K) (p : Rates K S) :
    IsPrice (p : Obj K S → ℝ)

  lift {K F S : Type} [Field K] [Field F] (σ : K →+* F)
    (h : ¬ NumberField F) (p : Rates K S) :
    ∃ q : Price F S, ∀ x, q (Obj.base σ x) = p x

  base {K F S : Type} [Field K] [Field F] (σ : K →+* F) (p : Rates F S) :
    IsRates (fun x => p (Obj.base σ x))

  pull {K S T : Type} [Field K] (p : Rates K T) (f : S → T) :
    IsRates (fun x => p (Obj.map f x))

  direct {K S X I J : Type} [Field K] [Finite X] [Finite I] [Nonempty I] [Fintype J]
    (p : Price K S)
    (L : Layout S X) (t : J → X → K) (g : I → S)
    (supp : L.supp ⊆ Set.range g)
    (read : ∀ i, Reads L t (g i)) :
    SoftEq (p.width g) (p.ρ (Raw.of L (∑ j, t j)).obj) (fun j => p.ρ (Raw.of L (t j)).obj)

/-- CAT(0) geometry. -/
class PriceHull : Prop where
  hull {K S : Type} [Field K] (p : Price K S) :
    ∃ (T : Type) (_ : MetricSpace T) (_ : CompleteSpace T)
      (_ : CAT.Space T) (q : Price K T) (f : S → T),
      q.d = dist ∧ q.pull f = p

  joint {K S T : Type} [Field K] (p : Price K T)
    (x : Obj K S) (f g h : S → T) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hf : ∀ i, p.d (f i) (h i) ≤ t * p.d (f i) (g i))
    (hg : ∀ i, p.d (h i) (g i) ≤ (1 - t) * p.d (f i) (g i)) :
    p (Obj.map h x) ≤ (1 - t) * p (Obj.map f x) + t * p (Obj.map g x)

/-- Copy cost. -/
class LabelCopyBound : Prop where
  copy {K S X J A B : Type} [Field K] [Infinite K]
    [Finite X] [Fintype J] [Nonempty J] [Finite A] [Finite B] [Nonempty A]
    (p : Price K S)
    (L : Layout S X) (t : J → X → K) (a : A → S) (b : B → S)
    (read : ∀ i, Reads L t (a i)) :
    p (stamp L t b).obj ≤ p (Raw.of L (∑ j, t j)).obj +
      (p.width (Sum.elim a b) - p.width a) * bits J

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
