module

public import Mathlib.Algebra.Order.Positive.Field
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Analysis.Convex.PathConnected

/-! # Positive radius
The scale factor used for the radial coordinate in the expanding-arcs theorem. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arcs

abbrev Radius := { x : ℝ // 0 < x }

end OAI.NumberTheory.Transcendence.Arcs
