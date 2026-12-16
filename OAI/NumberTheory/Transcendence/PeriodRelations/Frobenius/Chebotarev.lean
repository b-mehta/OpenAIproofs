module

public import OAI.NumberTheory.Transcendence.Arith.Local.Place
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Henselian

/-!
# Natural Chebotarev: interface
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius

open Arith Arith.Local Filter

variable {K : IntermediateField ℚ ℂ} [NumberField K]

def Frobs (v : FinPlace K) : Set (GK K) :=
  {σ | ∃ p : Nat.Primes, ∃ ι : qbar →+* Qpbar p, finPlace K ι = v ∧ IsGeoFrobK K ι σ}

end OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius
