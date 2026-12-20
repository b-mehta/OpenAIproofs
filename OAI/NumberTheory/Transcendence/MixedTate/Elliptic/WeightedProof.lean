module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weighted
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Theta

/-! # Weights and Lambert sums: assemble the analytic results -/

noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

open Poch

public theorem Weighted.assemblyStep : Weighted where
  analytic_X ht := (X_joint ht).ana.div analyticAt_const (pow_ne_zero _ tatePeriod_ne_zero)
  analytic_Y ht := (Y_joint ht).ana.div analyticAt_const (pow_ne_zero _ tatePeriod_ne_zero)

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
