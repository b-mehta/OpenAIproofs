module

public import OAI.NumberTheory.Transcendence.Geo.ModSh.Tensor
public import OAI.NumberTheory.Transcendence.Deep.Lisse.Near

/-!
# Generators of a sheaf module

A family in a sheaf module indexed by an auxiliary sheaf generates
the module if its stalkwise span is the top submodule. We package this
property (and well-definedness) as `ModSh.Generates`, and show how it
allows testing the sheaf map condition for linear and bilinear maps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.ModSh

open scoped TensorProduct

variable {X : Site} {R : RingSh X} {M : ModSh R}
  {A : X.pt → Type*} {a : Sheets A} {g : ∀ p, A p → M p}

structure Generates (M : ModSh R) (a : Sheets A) (g : ∀ p, A p → M p) : Prop where
  good : a.Map M.sheets g
  span (p : X.pt) : Submodule.span (R p) (Set.range (g p)) = ⊤

namespace Generates

lemma pull {Y : Site} (hg : Generates M a g) (f : Geom Y X) :
    Generates (f.pullMod M) (f.pullSheets a) (fun q ↦ g (f q)) :=
  ⟨f.pull_map hg.good, fun _ ↦ hg.span _⟩

lemma map_sl_iff {S : RingSh X} (hg : Generates M a g)
    (N : ModSh S) (σ : R.Hom S) (u : ∀ p, M p →ₛₗ[σ p] N p) :
    M.sheets.Map N.sheets (fun p ↦ u p) ↔
      a.Map N.sheets (fun p x ↦ u p (g p x)) :=
  ⟨fun h ↦ h.comp hg.good, M.map_of_span N σ u hg.good hg.span⟩

lemma map_iff (hg : Generates M a g) (N : ModSh R) (u : ∀ p, M p →ₗ[R p] N p) :
    M.sheets.Map N.sheets (fun p ↦ u p) ↔
      a.Map N.sheets (fun p x ↦ u p (g p x)) :=
  hg.map_sl_iff N (RingSh.Hom.id R) u

lemma map_pull_iff (hg : Generates M a g) {Y : Site} {S : RingSh Y} {f : Geom Y X}
    (N : ModSh S) (σ : RingSh.Map f R S) (u : ∀ p, M (f p) →ₛₗ[σ p] N p) :
    (f.pullSheets M.sheets).Map N.sheets (fun p ↦ u p) ↔
      (f.pullSheets a).Map N.sheets (fun p x ↦ u p (g (f p) x)) :=
  (hg.pull f).map_sl_iff N σ.toHom u

end Generates

end OAI.NumberTheory.Transcendence.ModSh
