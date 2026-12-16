module

public import OAI.NumberTheory.Transcendence.Shared.Matrix.Shift
public import OAI.NumberTheory.Transcendence.Shared.TatePeriod

/-!
# Tate triangular comparison matrices

Degree convention: Tate ℚ(1) has degree 1. Weight = −2 degree.
No geometric or rationality hypothesis on a `TMatrix`; the *shape* of its matrix encodes
compatibility with the weight filtration and frames on gradeds. The de Rham basis
is understood Hodge-split. This gives an `HSys` (developed separately).
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexConjugate

namespace OAI.NumberTheory.Transcendence.MixedTate

/-- A Tate triangular matrix with prescribed Tate diagonal. -/
@[ext]
structure TMatrix (n : Type) [DecidableEq n] [Fintype n] where
  deg : n → ℤ
  P : GL n ℂ
  triangular : TriDeg deg tatePeriod P.val

namespace TMatrix

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

/-- Construct without providing the inverse. -/
def ofMatrix (d : n → ℤ) (M : Matrix n n ℂ) (h : TriDeg d tatePeriod M) : TMatrix n :=
  ⟨d, (h.isUnit tatePeriod_ne_zero).unit, h⟩

variable (p : TMatrix n)

/-- Extension of ℚ(0) by ℚ(d+1), period z. Coordinate 0 is ℚ(d+1). -/
def step (d : ℕ) (z : ℂ) : TMatrix (Fin 2) :=
  ofMatrix ![(d:ℤ)+1, 0] !![tatePeriod ^ (d+1), z; 0, 1] <| by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, cons_val_zero,
      cons_val_one] at hij
    · simp [zpow_add₀ tatePeriod_ne_zero, pow_succ]
    · omega
    · rfl
    · simp

lemma step_P (d : ℕ) (z : ℂ) :
    (step d z).P.val = !![tatePeriod ^ (d+1), z; 0, 1] := rfl

end TMatrix
end OAI.NumberTheory.Transcendence.MixedTate
