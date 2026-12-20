module

public import OAI.NumberTheory.Vojta.Statements

/-!
# Canonical bundles and section values for effective bounded-degree inequalities

The exterior rank here equals the Krull dimension. The fibre of a module at
a point over a ring is the space of global sections of its pullback.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped Classical

namespace OAI.NumberTheory.Vojta.FixedRank

variable {X Y : Scheme.{0}} {k : Type} [Field k]

/-- Canonical bundle with exterior rank fixed by the Krull dimension. -/
def Canonical (π : X ⟶ sp k) (K : X.Modules) : Prop :=
  IsLine K ∧ ∃ (n : ℕ) (M : X.Modules), topologicalKrullDim X = n ∧
    IsKaehlerDifferentialSheaf π M ∧ IsLocallyFreeOfRank M n ∧ IsExteriorPower M K n

def IsLogCanonicalBundle (π : X ⟶ sp k) (D : X.IdealSheafData) (L : X.Modules) : Prop :=
  ∃ K B, Canonical π K ∧ LineOf D B ∧ Nonempty (L ≅ tensor K B)

def logCanonicalBundle (π : X ⟶ sp k) (D : X.IdealSheafData) : X.Modules :=
  letI : Nonempty X.Modules := ⟨.unit X.ringCatSheaf⟩
  Classical.epsilon (IsLogCanonicalBundle π D)

variable {R : Type} [CommRing R] {L : X.Modules}

/-- Section pullback. -/
def pull {U : X.Opens} (f : Y ⟶ X) (s : Γ(L, U)) : Γ(pb f L, f ⁻¹ᵁ U) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L).app U s

abbrev Fibre (L : X.Modules) (x : sp R ⟶ X) := (Γ(pb x L, ⊤) : Type)

-- Include map by identity for the scalar convention of Mathlib (cf. Modules.Tilde).
scoped instance fibreModule (L : X.Modules) (x : sp R ⟶ X) : Module R (Fibre L x) :=
  Module.compHom _ ((Scheme.ΓSpecIso (.of R)).inv ≫
    (sp R).presheaf.map (𝟙 ⊤).op).hom

/-- Section value. -/
def value {U : X.Opens} (s : Γ(L, U)) (x : sp R ⟶ X) (h : ⊤ ≤ x ⁻¹ᵁ U) : Fibre L x :=
  (pb x L).presheaf.map (homOfLE h).op (pull x s)

end OAI.NumberTheory.Vojta.FixedRank
