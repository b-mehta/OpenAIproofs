module

public import OAI.NumberTheory.Transcendence.Groups.RSys.RectField

/-!
# Reindexing and tensor isomorphisms

`RSys.reindex` API, including canonical reindexings for tensor operations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

/-! ## Reindexing and tensor operations -/

variable {n m k n' m' : Type}
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] [DecidableEq k] [Fintype k]
variable [DecidableEq n'] [Fintype n'] [DecidableEq m'] [Fintype m']

namespace RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable (X : RSys K I n) (Y : RSys K I m) (Z : RSys K I k)
variable (e : n ≃ n') (f : m ≃ m')

@[simp] lemma reindex_refl : X.reindex (.refl _) = X := rfl

lemma reindex_trans (g : n' ≃ k) : X.reindex (e.trans g) = (X.reindex e).reindex g := rfl

@[simp] lemma reindex_reindex_symm : (X.reindex e).reindex e.symm = X := by
  rw [← reindex_trans, Equiv.self_trans_symm, reindex_refl]

/-! ## The reindexing morphism -/

open MatrixApprox

lemma dR_reindex :
    X.dR (X.reindex e) (basisMap ℂ e) = basisMap ℂ e := by
  rw [dR, reindex_P, gl_mul_inv_eq, msq_glReindex]

lemma isHom_reindex : X.IsHom (X.reindex e) (basisMap ℂ e) where
  rat := fun σ _ => basisMap_map ℂ e σ
  rat_dR := by
    rw [dR_reindex]
    exact fun σ _ => basisMap_map ℂ e σ
  comm _ := msq_glReindex ..

lemma reindex_subquotient : (X.reindex e).Subquotient X :=
  ⟨.of n, X, _, _, X.isHom_reindex (.refl n), (mbij_basisMap _).1,
    X.isHom_reindex e, (mbij_basisMap _).2⟩

variable {p : Pred K I}

lemma Pred.TensorClosed.reindex (h : p.TensorClosed) {X : RSys K I n} (hx : p X)
    (e : n ≃ n') : p (X.reindex e) :=
  h.subquotient hx (X.reindex_subquotient e)

end RSys
end OAI.NumberTheory.Transcendence.Groups
