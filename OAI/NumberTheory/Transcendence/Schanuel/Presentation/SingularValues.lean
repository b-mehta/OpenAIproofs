module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Unitary gates and scaled singular value criterion
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso

open Filter Matrix Circuit
open scoped BigOperators Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι} {A B : ThermalReg w}

lemma Tight.unitary (A : ThermalReg w) (M : Mats A.toFrame A)
    (h : ∀ i, M i * (M i)ᴴ = 1) :
    Tight w.U w.temp M :=
  .of_norm_le (fun i => (w.temp_pos i).le) (.of_forall fun i =>
    (CStarRing.norm_of_mem_unitary (U := M i) ⟨mul_eq_one_comm.mp (h i), h i⟩).le)

def unitary (A : ThermalReg w) (M : Mats A.toFrame A)
    (h : ∀ i, M i * (M i)ᴴ = 1) : A ⇝ A :=
  ⟨M, fun i => (M i)ᴴ, .tight h (fun i => mul_eq_one_comm.mp (h i))
    (.unitary _ _ h) (.unitary _ _ fun i => by simpa using mul_eq_one_comm.mp (h i))⟩

@[simp] lemma mat_unitary (A : ThermalReg w) (M : Mats A.toFrame A) (h) :
    (unitary A M h).mat = M := rfl

lemma phase_rot (A : ThermalReg w) (f : ∀ i, A i → ℂ) (h : ∀ i j, ‖f i j‖ = 1) (i : ι) :
    diagonal (f i) * (diagonal (f i))ᴴ = 1 := by
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext j
  change _ * starRingEnd ℂ (f i j) = 1
  rw [Complex.mul_conj', h, Complex.ofReal_one, one_pow]

abbrev phase (A : ThermalReg w) (f : ∀ i, A i → ℂ) (h : ∀ i j, ‖f i j‖ = 1) : A ⇝ A :=
  unitary A _ (phase_rot A f h)

@[simp] lemma mat_phase (A : ThermalReg w) (f : ∀ i, A i → ℂ) (h) (i : ι) :
    (phase A f h).mat i = diagonal (f i) := rfl
