module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-! # Diagonal, permutation and inverse-transpose matrices -/

@[expose] public section
noncomputable section
open Matrix

namespace OAI.LinearAlgebra.GeneralLinear

abbrev Mat (m n : ℕ) (R : Type) := Matrix (Fin m) (Fin n) R
abbrev Gn (n : ℕ) (R : Type) [CommRing R] := GL (Fin n) R

namespace Gn

variable {m n : ℕ} {R S : Type} [CommRing R] [CommRing S]

-- Wrappers. `Gn.map` sometimes needs explicit (n:=n).
abbrev map (f : R →+* S) : Gn n R →* Gn n S := GeneralLinearGroup.map f
def perm (R : Type) [CommRing R] : Equiv.Perm (Fin n) →* Gn n R :=
  Matrix.permMatrixHom.toHomUnits

lemma val_perm (w : Equiv.Perm (Fin n)) :
    (perm R w).val = (w⁻¹).permMatrix R := rfl

lemma perm_apply (w : Equiv.Perm (Fin n)) (i j : Fin n) :
    perm R w i j = if i = w j then 1 else 0 := by
  simp [val_perm, Equiv.symm_apply_eq]

def diag : (Fin n → Rˣ) →* Gn n R := MonoidHom.toHomUnits {
  toFun a := diagonal fun i => (a i).val
  map_one' := diagonal_one
  map_mul' _ _ := (diagonal_mul_diagonal _ _).symm
}
@[simp] lemma val_diag (a : Fin n → Rˣ) :
    (diag a).val = diagonal (fun i => (a i).val) := rfl

def tinv : Gn n R ≃* Gn n R :=
  let t (g : Gn n R) : Gn n R := {
    val := g.invᵀ
    inv := g.valᵀ
    val_inv := by rw [← transpose_mul, g.val_inv, transpose_one]
    inv_val := by rw [← transpose_mul, g.inv_val, transpose_one]
  }
  { toFun := t, invFun := t
    left_inv := fun _ => rfl, right_inv := fun _ => rfl
    map_mul' := fun g h => Units.ext <| transpose_mul h.inv g.inv }

@[simp] lemma val_tinv (g : Gn n R) : (tinv g).val = (g⁻¹).valᵀ := rfl
variable (f : R →+* S)

theorem map_perm (w : Equiv.Perm (Fin n)) :
    map f (perm R w) = perm S w := by
  ext i j
  simp [perm_apply, apply_ite f]

end Gn
end OAI.LinearAlgebra.GeneralLinear
