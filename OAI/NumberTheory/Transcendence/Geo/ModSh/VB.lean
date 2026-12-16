module

public import OAI.NumberTheory.Transcendence.Geo.QC.Finite
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Multi
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Tensor

/-!
# Vector bundles and rank

Building on `ModSh.VB`, we introduce `VBOfRank`; also products, tensor products.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.ModSh

open Filter Topology

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
  {M : ModSh R} {N : ModSh R} {x : X} {U : Set X}
  {ι κ : Type*} {a b : ℕ}

def VBOfRank (M : ModSh R) (n : ℕ) : Prop :=
  ∀ x : X, M.FreeAt x (Fin n)

lemma FreeAt.reindex (h : M.FreeAt x ι) (e : ι ≃ κ) : M.FreeAt x κ := by
  obtain ⟨U, hx, hU⟩ := h
  exact ⟨U, hx, hU.reindex e⟩

namespace VBOfRank

lemma exists_basis (h : M.VBOfRank a) (x : X) : Nonempty (Module.Basis (Fin a) (R x) (M x)) :=
  (h x).exists_basis

lemma finrank (h : M.VBOfRank a) (x : X) [Nontrivial (R x)] :
    Module.finrank (R x) (M x) = a := by
  obtain ⟨b⟩ := h.exists_basis x
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

end VBOfRank

lemma vbOfRank_of_freeAt [Finite ι] (h : ∀ x, M.FreeAt x ι) (e : Nat.card ι = a) :
    M.VBOfRank a :=
  fun x ↦ (h x).reindex (Finite.equivFinOfCardEq e)

end OAI.NumberTheory.Transcendence.ModSh
