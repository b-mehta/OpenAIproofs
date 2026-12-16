module

public import Mathlib.Data.Matrix.PEquiv
public import OAI.NumberTheory.Transcendence.MatrixApprox.Factor
public import OAI.NumberTheory.Transcendence.Groups.RSys.Rect
public import OAI.NumberTheory.Transcendence.Groups.RSys.Defs

/-!
# More matrix linear algebra

Pivots, reindexing, and duality.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix
open scoped Kronecker
open Function (Injective Surjective Bijective)
open MatrixApprox

variable {l m n p R K : Type*} [CommRing R] [Field K]

section

lemma msq_basisMap [Fintype m] [Fintype p] (e : m ≃ l) (d : n ≃ p)
    (A : Matrix m n R) :
    basisMap R e * A = reindex e d A * basisMap R d := by
  rw [basisMap_mul, mul_basisMap]
  ext
  simp

lemma msq_glReindex [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : n ≃ m) (a : GL n R) :
    basisMap R e * a.val = (glReindex e a).val * basisMap R e :=
  msq_basisMap e e _

variable [Fintype m]

lemma basisMap_symm_mul [DecidableEq n] (e : n ≃ m) :
    basisMap R e.symm * basisMap R e = 1 := by
  rw [← basisMap_transpose, basisMap_left_inv e.injective]

lemma basisMap_mul_symm [DecidableEq n] (e : m ≃ n) :
    basisMap R e * basisMap R e.symm = 1 :=
  basisMap_symm_mul e.symm

lemma mbij_basisMap [Fintype n] (e : m ≃ n) :
    Bijective (basisMap R e).mulVec := by
  classical
  exact ⟨minj_of_leftInverse (basisMap_symm_mul e),
    msurj_of_rightInverse (basisMap_mul_symm e)⟩

end

variable [Fintype m] [Fintype n]

open Module (finrank)

/-! ## Dot-product annihilator -/

/-- Annihilator via the dot product, i.e. coordinate description of
`Submodule.dualAnnihilator`. -/
def dotPerp (S : Submodule R (n → R)) : Submodule R (n → R) :=
  S.dualAnnihilator.comap (dotProductBilin R R)

lemma dotPerp_eq_comap [DecidableEq n] (S : Submodule R (n → R)) :
    dotPerp S = S.dualAnnihilator.comap (dotProductEquiv R n).toLinearMap := rfl

section
variable {S T : Submodule R (n → R)}

lemma mem_dotPerp {v : n → R} :
    v ∈ dotPerp S ↔ ∀ w ∈ S, v ⬝ᵥ w = 0 :=
  Submodule.mem_dualAnnihilator _

lemma le_dotPerp_of_le_dotPerp (h : T ≤ dotPerp S) : S ≤ dotPerp T :=
  fun _ hv => mem_dotPerp.mpr fun _ hw =>
    (dotProduct_comm ..).trans (mem_dotPerp.mp (h hw) _ hv)

lemma le_dotPerp_dotPerp (S : Submodule R (n → R)) : S ≤ dotPerp (dotPerp S) :=
  le_dotPerp_of_le_dotPerp le_rfl

end

lemma finrank_add_finrank_dotPerp (S : Submodule K (n → K)) :
    finrank K S + finrank K (dotPerp S) = Fintype.card n := by
  classical
  rw [dotPerp_eq_comap, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq,
    Subspace.finrank_add_finrank_dualAnnihilator_eq, Module.finrank_pi]

@[simp]
lemma dotPerp_dotPerp (S : Submodule K (n → K)) : dotPerp (dotPerp S) = S := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq (le_dotPerp_dotPerp S)
  rw [← add_left_inj (finrank K (dotPerp S)), finrank_add_finrank_dotPerp,
    add_comm, finrank_add_finrank_dotPerp]

end OAI.NumberTheory.Transcendence.Groups
