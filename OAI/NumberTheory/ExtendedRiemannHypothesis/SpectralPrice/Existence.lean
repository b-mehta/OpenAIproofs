import OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice.Laws
import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Convexity
import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy.Cost
import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Entropy
import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.FlatLaw
import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Triangle

/-!
# Unconditional spectral-space inputs

The tensor rate estimates imply all the spectral comparison laws.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

attribute [local instance] priceHull labelCopyBound

theorem spectralPrice : SpectralPrice where
  canon := priceCorrespondence
  world := priceHull
  placements := placementRules
  flat := flatLaw_of_jointConvexity jointConvexity triangleWidthLaw
  copy := entropyCopyLaw
  triangle := triangleWidthLaw
  cloning := labelCopyBound

end OAI.NumberTheory.ExtendedRiemannHypothesis
