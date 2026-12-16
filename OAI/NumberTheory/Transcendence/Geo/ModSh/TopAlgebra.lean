module

public import OAI.NumberTheory.Transcendence.Geo.ModSh.Multi
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Top
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Tensor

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
