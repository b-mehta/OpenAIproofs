module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed
public import OAI.NumberTheory.Transcendence.Geo.Log.Divisors
public import OAI.NumberTheory.Transcendence.Deep.Frob.Free
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.AffineChart
import OAI.NumberTheory.Transcendence.Geo.Log.DivisorProof
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Cotangent
public import OAI.NumberTheory.Transcendence.Geo.Log.SNCDivisors

section
-- merged from OAI.NumberTheory.Vojta.Geometry.Logarithmic.Monomial

/-!
# Monomials in a log chart

On NC pairs over fields. Using `LogSch.DivisorFacts` we translate a log chart into a
free chart of the divisorial log structure. Hence every germ invertible off
the boundary is associated to a monomial in chart coordinates.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence Prelog LogSch

namespace OAI.NumberTheory.Vojta.Geometry

variable {ι : Type}

section

variable {A B : Type} [CommRing A] [CommRing B] {P : Prelog A} {Q : Prelog B}

def FreeGenerators (P : Prelog A) (z : ι → A) : Prop :=
  ∃ m : ι → P.M, P.IsFreeChart m ∧ ∀ i, P.α (m i) = z i

variable {f : A →+* B} {z : ι → A}

lemma FreeGenerators.map (h : FreeGenerators P z)
    {φ : P.Hom Q f} (hs : φ.IsStrict) : FreeGenerators Q (f ∘ z) := by
  obtain ⟨m, hm, e⟩ := h
  exact ⟨_, hm.map hs, fun i => (φ.comm (m i)).trans (congrArg f (e i))⟩

lemma FreeGenerators.of_bijective (φ : P.Hom Q f) (hf : Function.Bijective f)
    (hb : Function.Bijective φ.map) (h : FreeGenerators Q (f ∘ z)) :
    FreeGenerators P z := by
  let e := RingEquiv.ofBijective f hf
  let m := MulEquiv.ofBijective φ.map hb
  let ψ : Q.Hom P (↑e.symm : B →+* A) :=
    ⟨m.symm, fun n => e.injective (by
      change f (P.α (m.symm n)) = e (e.symm (Q.α n))
      rw [← φ.comm, e.apply_symm_apply]
      exact congrArg Q.α (m.apply_symm_apply n))⟩
  exact (show (e.symm : B →+* A) ∘ f ∘ z = z from
    funext fun i => e.symm_apply_apply _) ▸ h.map (φ := ψ) (.of_bijective m.symm.bijective)

end

variable {X Y : Scheme.{0}} {D : Set X}

/-- Zariski divisorial log structure. -/
abbrev boundaryLog (D : Set X) : PrelogSh.{0, 0, 0} X.𝒪 :=
  (divisorial X Dᶜ).log

abbrev boundaryStalk (D : Set X) (x : X) : Prelog.{0, 0} (X.Os x) :=
  (boundaryLog D).stalk x

abbrev boundaryStalkMap (p : Y ⟶ X) (D : Set X) (y : Y) :
    (boundaryStalk D (p y)).Hom (boundaryStalk (p ⁻¹' D) y) (p.mapOs y) :=
  (divisorialMap p (U := (p ⁻¹' D)ᶜ) (V := Dᶜ) (fun _ h => h)).log.stalk y

open Filter Topology

lemma map_mem_divisorialSub_iff (p : Y ⟶ X) [IsOpenImmersion p] (D : Set X) (y : Y)
    (a : X.Os (p y)) :
    p.mapOs y a ∈ divisorialSub Y (p ⁻¹' D)ᶜ y ↔
      a ∈ divisorialSub X Dᶜ (p y) := by
  obtain ⟨s, hs, rfl⟩ := X.exists_regAt a
  rw [← p.rawMap_apply, mem_divisorialSub Y _ ((p.regAt_rawMap_iff y s).mpr hs),
    mem_divisorialSub X _ hs,
    ← p.isOpenMap.map_nhds_eq p.continuous.continuousAt, eventually_map]
  simp only [p.rawMap_apply, isUnit_map_iff, Set.mem_compl_iff, Set.mem_preimage]

lemma bijective_boundaryStalkMap (p : Y ⟶ X) [IsOpenImmersion p] (D : Set X) (y : Y) :
    Function.Bijective (boundaryStalkMap p D y).map := by
  constructor
  · rintro ⟨a, _⟩ ⟨b, _⟩ h
    exact Subtype.ext ((p.bijective_mapOs y).injective
      (show p.mapOs y a = p.mapOs y b from congrArg (boundaryStalk _ _).α h))
  · rintro ⟨b, hb⟩
    obtain ⟨a, rfl⟩ := (p.bijective_mapOs y).surjective b
    exact ⟨⟨a, (map_mem_divisorialSub_iff p D y a).mp hb⟩, rfl⟩

variable {k : Type} [Field k] {π : X ⟶ Sp k} {x : X} {z : ι → X.Os x}

lemma boundaryLog_eq_ofDivisors {I : ι → X.IdealSheafData} (hs : π.SNC I)
    (hD : ∀ y, y ∈ D ↔ ∃ i, y ∈ (I i).support) :
    boundaryLog D = (ofDivisors I).log := by
  have e : Dᶜ = {y : X | ∀ i, y ∉ (I i).support} := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, hD, not_exists]
  rw [boundaryLog, e]
  have := DivisorFacts.assemblyStep
  exact DivisorFacts.equal hs

lemma freeGenerators_labels {I : ι → X.IdealSheafData} (hs : π.SNC I)
    (hD : ∀ y, y ∈ D ↔ ∃ i, y ∈ (I i).support)
    (he : ∀ i, (I i).stalk x = Ideal.span {z i}) :
    FreeGenerators (boundaryStalk D x) z := by
  rw [boundaryStalk, boundaryLog_eq_ofDivisors hs hD]
  let m : ι → (ofDivisors I).M x := fun i => ⟨z i,
    mem_divisorsSub_of_fg I (mem_monomials I i) (hs.fg i) (he i)⟩
  exact ⟨m, free_all (hs.sncAt x) m he, fun _ => rfl⟩

open AffineSpace

lemma CrossingChart.freeGenerators {a : X ⟶ 𝔸(ι; Sp k)}
    (h : CrossingChart π D a Set.univ) (x : X) :
    FreeGenerators (boundaryStalk D x) (fun i => a.rawMap (raw _ i) x) := by
  let e := (Equiv.Set.univ ι).symm
  apply freeGenerators_labels (h.labels.restrict e.injective)
  · exact fun y => (h.supports y).trans e.symm.exists_congr_left
  · exact fun i => stalk_comap_coordIdeal _ i _ _

namespace IsLogChart

variable [Fintype ι]

lemma freeGenerators (h : IsLogChart π D x z) (hD : NC π D) :
    FreeGenerators (boundaryStalk D x) z := by
  obtain ⟨U, hx, a, ha, e⟩ := h.exists_crossingChart hD.isClosed hD.isCartier
  let y : U.toScheme := ⟨x, hx⟩
  apply FreeGenerators.of_bijective (boundaryStalkMap U.ι D y)
    (U.ι.bijective_mapOs y) (bijective_boundaryStalkMap U.ι D y)
  convert ha.freeGenerators y using 1
  exact funext fun i => (e i).symm

end IsLogChart

end OAI.NumberTheory.Vojta.Geometry
end
end

end

/-! # Volumes of coordinate tuples -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S : Scheme.{0}} {f : X ⟶ S} {p : Y ⟶ X} {g : Y ⟶ S} {n : ℕ}

/-- Smooth of relative dimension n. -/
structure SmoothN (f : X ⟶ S) (n : ℕ) : Prop where
  smooth : Smooth f
  rdim : ∀ x, f.rdim x = n

namespace SmoothN

lemma exists_chart (h : SmoothN f n) (x : X) : ∃ z : Fin n → X.Os x, f.Chart x z :=
  have := h.smooth
  h.rdim x ▸ (f.smoothAt x).exists_chart

lemma cot (h : SmoothN f n) : (cotangent f).VBOfRank n :=
  have := h.smooth
  cotangent.vb h.rdim

lemma precomp (h : SmoothN f n) (p : Y ⟶ X) [Etale p] : SmoothN (p ≫ f) n :=
  have := h.smooth
  ⟨inferInstance, fun y => by rw [p.rdim_comp, h.rdim, p.rdim_of_etale, zero_add]⟩

def volume (h : SmoothN f n) (x : X) (z : Fin n → X.Os x) : X.Os x :=
  h.cot.volume x (cotangent.dx f x ∘ z)

lemma volume_chart (h : SmoothN f n) {x : X} {z : Fin n → X.Os x} (c : f.Chart x z) :
    IsUnit (h.volume x z) :=
  h.cot.isUnit_volume_iff _ |>.mpr ⟨_, funext (cotangent.basis_apply c)⟩

def jacobian (h : SmoothN f n) (k : SmoothN g n) (w : p ≫ f = g) : Y.Raw :=
  (cotangent.mapOver w).jacobian h.cot k.cot

variable (h : SmoothN f n) (k : SmoothN g n)

lemma reg_jacobian (w : p ≫ f = g) :
    (canonical g / p.lineMap (canonical f)).Reg (h.jacobian k w) :=
  (cotangent.mapOver w).reg_jacobian h.cot k.cot

lemma volume_pull (w : p ≫ f = g) (y : Y) (z : Fin n → X.Os (p y)) :
    k.volume y (p.mapOs y ∘ z) = h.jacobian k w y * p.mapOs y (h.volume (p y) z) := by
  rw [volume, volume, jacobian, ← (cotangent.mapOver w).volume_comp]
  exact congrArg (k.cot.volume y) (funext fun i => (cotangent.mapOver_dx w y (z i)).symm)

lemma isUnit_jacobian (w : p ≫ f = g) {y : Y} (hp : p.EtaleAt y) :
    IsUnit (h.jacobian k w y) :=
  have := h.smooth
  ((cotangent.mapOver w).isUnit_jacobian_iff h.cot k.cot y).mpr (cotangent.isBC_of_etaleAt w hp)

lemma volume_etale (w : p ≫ f = g) {y : Y} (hp : p.EtaleAt y) (z : Fin n → X.Os (p y)) :
    Associated (p.mapOs y (h.volume (p y) z)) (k.volume y (p.mapOs y ∘ z)) := by
  rw [h.volume_pull k w, mul_comm]
  exact associated_mul_unit_right _ _ (h.isUnit_jacobian k w hp)

end SmoothN

variable {K : Type} [Field K]

/-- SNC and smooth of relative dimension n. -/
structure SNCN (f : X ⟶ Sp K) (D : Set X) (n : ℕ) : Prop where
  snc : SNC f D
  dim : SmoothN f n

end OAI.NumberTheory.Vojta.Geometry
