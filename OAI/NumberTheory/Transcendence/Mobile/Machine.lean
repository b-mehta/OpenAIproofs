module

public import OAI.NumberTheory.Transcendence.Mobile.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

open Matrix
open Real (exp)
open PolyAction

/-- Bundle the data constant through the proof. -/
structure Layout extends Config where
  B : Type
  J : Type
  [finB : Fintype B]
  [finJ : Fintype J]
  [decB : DecidableEq B]
  [decJ : DecidableEq J]
  [nonemptyJ : Nonempty J]
  valid : toConfig.Valid B
  cardJ : (Fintype.card J : ℝ) ≤ exp ℓ

namespace Layout

attribute [instance] finB finJ decB decJ nonemptyJ

variable (e : Layout)

variable {e} {R : Type}

variable (e)

variable {e}

/-- Place a matrix on each sector, rerouted along a permutation. -/
def routed {S V U : Type} [DecidableEq S] [Zero R]
    (p : Equiv.Perm S) (A : S → Matrix V U R) : Matrix (S × V) (S × U) R :=
  Matrix.of fun i j => if i.1 = p j.1 then A j.1 i.2 j.2 else 0

end Layout
end OAI.NumberTheory.Transcendence.Mobile
