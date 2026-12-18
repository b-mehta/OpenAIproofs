module

public import OAI.NumberTheory.Transcendence.Geo.ModSh.Multi
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Top
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Tensor
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Exterior
public import OAI.NumberTheory.Transcendence.Geo.ModSh.VB
public import OAI.NumberTheory.Transcendence.Geo.Wedge.Basis

section
-- merged from OAI.NumberTheory.Transcendence.Geo.ModSh.TopAlgebra

/-!
# Regularity and algebraic operations

For ringed spaces, regularity API including testing on generators.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.ModSh

open Filter Topology
open scoped TensorProduct

variable {X : Type} [TopologicalSpace X] {x : X} {U : Set X} {R : RingSh (TopSite X)}
  {M : ModSh R} {N : ModSh R} {P : ModSh R}
  {ι : Type*} [Finite ι]

lemma regAt_pi_iff {L : ι → ModSh R} {v : (pi L).Raw} :
    (pi L).RegAt x v ↔ ∀ i, (L i).RegAt x (fun y ↦ v y i) := by
  refine ⟨fun h i ↦ (proj L i).regAt h, fun h ↦ ?_⟩
  obtain ⟨V, hs, ho, hx⟩ := mem_nhds_iff.mp (eventually_all.mpr fun i ↦ (h i).eventually)
  exact ⟨⟨V, ho⟩, hx, fun i ↦ Sheets.RegOn.good (fun _ hy ↦ hs hy i)⟩

lemma regAt_pi {L : ι → ModSh R} {s : ∀ i, (L i).Raw} (h : ∀ i, (L i).RegAt x (s i)) :
    (pi L).RegAt x (fun y i ↦ s i y) :=
  regAt_pi_iff.mpr h

variable {s : M.Raw} {t : N.Raw}

lemma Multi.regAt {L : ι → ModSh R} (f : Multi L M) {v : ∀ i, (L i).Raw}
    (hv : ∀ i, (L i).RegAt x (v i)) :
    M.RegAt x (fun y ↦ f y (fun i ↦ v i y)) :=
  f.good.regAt (regAt_pi hv)

lemma Multi.regOn {L : ι → ModSh R} (f : Multi L M) {v : ∀ i, (L i).Raw}
    (hv : ∀ i, (L i).RegOn U (v i)) :
    M.RegOn U (fun y ↦ f y (fun i ↦ v i y)) :=
  fun _ hx ↦ f.regAt fun i ↦ hv i hx

lemma Alt.regAt (f : M.Alt N ι) {v : ι → M.Raw} (hv : ∀ i, M.RegAt x (v i)) :
    N.RegAt x (fun y ↦ f y (fun i ↦ v i y)) :=
  f.toMulti.regAt hv

lemma Alt.regOn (f : M.Alt N ι) {v : ι → M.Raw} (hv : ∀ i, M.RegOn U (v i)) :
    N.RegOn U (fun y ↦ f y (fun i ↦ v i y)) :=
  f.toMulti.regOn hv

end OAI.NumberTheory.Transcendence.ModSh
end

end

/-!
# Exterior powers on ringed spaces

Regularity and vector bundle criteria.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.ModSh

open Wedge (wedge)
open Set

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
  {M : ModSh R} {N : ModSh R} {x : X} {U : Set X} {n : ℕ}

lemma regAt_wedge (M : ModSh R) {v : Fin n → M.Raw}
    (hv : ∀ i, M.RegAt x (v i)) :
    (M.exterior n).RegAt x (fun y ↦ wedge (R y) n (fun i ↦ v i y)) :=
  (M.wedgeSh n).regAt hv

lemma regOn_wedge (M : ModSh R) {v : Fin n → M.Raw}
    (hv : ∀ i, M.RegOn U (v i)) :
    (M.exterior n).RegOn U (fun y ↦ wedge (R y) n (fun i ↦ v i y)) :=
  (M.wedgeSh n).regOn hv

variable {ι : Type*}

lemma FreeOn.exterior (h : M.FreeOn U ι) (n : ℕ) :
    (M.exterior n).FreeOn U (powersetCard ι n) := by
  let : LinearOrder ι := WellOrderingRel.isWellOrder.linearOrder
  obtain ⟨v, hv, b⟩ := freeOn_iff_basis.mp h
  refine freeOn_iff_basis.mpr ⟨_, fun s ↦ regOn_wedge M
    (fun i ↦ hv (powersetCard.ofFinEmbEquiv.symm s i)), fun y hy ↦ ?_⟩
  obtain ⟨c, hc⟩ := b y hy
  exact ⟨Wedge.basis n c, fun s ↦ by simp [Wedge.basis_apply, Function.comp_def, hc]⟩
lemma FreeAt.exterior (h : M.FreeAt x ι) (n : ℕ) :
    (M.exterior n).FreeAt x (powersetCard ι n) := by
  obtain ⟨U, hu, h⟩ := h
  exact ⟨U, hu, h.exterior n⟩

lemma VBOfRank.exterior {a : ℕ} (h : M.VBOfRank a) (n : ℕ) :
    (M.exterior n).VBOfRank (a.choose n) :=
  vbOfRank_of_freeAt (fun x ↦ (h x).exterior n) (by rw [powersetCard.card, Nat.card_fin])

lemma VBOfRank.exterior_top (h : M.VBOfRank n) : (M.exterior n).VBOfRank 1 := by
  simpa using h.exterior n

end OAI.NumberTheory.Transcendence.ModSh
