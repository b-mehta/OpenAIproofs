module

public import OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Defs
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Unique
public import Mathlib.LinearAlgebra.Quotient.Basic
public import OAI.NumberTheory.Transcendence.Groups.RSys.Defs

/-! Reindexing a Tate triangular matrix. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.TMatrix

open Matrix Groups

variable {n m k : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    [DecidableEq k] [Fintype k]

variable (p : TMatrix n) (e : n ≃ m)

def reindex : TMatrix m where
  deg i := p.deg (e.symm i)
  P := glReindex e p.P
  triangular i j h := by simpa using p.triangular _ _ h

theorem reindex_apply (i j) :
    (p.reindex e).P i j = p.P (e.symm i) (e.symm j) := rfl

end OAI.NumberTheory.Transcendence.MixedTate.TMatrix
