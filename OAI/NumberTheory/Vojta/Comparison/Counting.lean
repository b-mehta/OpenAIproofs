module

public import OAI.NumberTheory.Transcendence.Geo.Point.Residue
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.NumberTheory.NumberField.Basic
public import OAI.NumberTheory.Vojta.Statements
public import OAI.NumberTheory.Vojta.Geometry.Counting.Discriminant
import OAI.NumberTheory.Transcendence.Geo.An.Basic
import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import OAI.NumberTheory.Transcendence.Arith.Place.Infinity
import OAI.NumberTheory.Vojta.Geometry.LineBundle.Positivity
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs
import OAI.NumberTheory.Transcendence.Geo.Proj.Ample
import OAI.NumberTheory.Vojta.Geometry.Counting.ContactIndicator
public import OAI.NumberTheory.Vojta.Geometry.AlgebraicPoint.FieldOfDefinition

/-! # Passage for points and counting -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Comparison

open Geometry (AlgPoint ReductionModel)
open OAI.NumberTheory.Transcendence.Arith (FinPlace)

variable {k : Type} [Field k] {X : Scheme.{0}} {π : X ⟶ sp k}
variable {F : Type} [Field F] [Algebra k F]

def points : Pt π F ≃ AlgPoint π F where
  toFun x := ⟨⟨x.val⟩, x.property⟩
  invFun x := ⟨x.val.hom, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev schemePoint (x : Pt π F) := (points x).val

variable [NumberField k]

def field [IsProper π] (x : AlgPt π) : FieldOfDefinition x where
  F := (points x).field
  num := inferInstance
  finite := inferInstance
  desc := ⟨(points x).desc.hom, (points x).desc_over⟩
  extends_eq := congrArg Scheme.pt.hom (points x).map_desc
  minimal E y h := ((points x).defined_iff E).mp ⟨schemePoint y, Scheme.pt.ext h⟩

omit [NumberField k] in
lemma fieldOfDefinition_subsingleton (x : AlgPt π) : Subsingleton (FieldOfDefinition x) := by
  constructor
  rintro ⟨a, n, _, y, h, m⟩ ⟨b, n', _, y', h', m'⟩
  obtain rfl : a = b := le_antisymm (m _ _ h') (m' _ _ h)
  obtain rfl : y = y' := Subtype.ext (congrArg Scheme.pt.hom
    (Scheme.pt.map_field_injective a.val.toRingHom
      (Scheme.pt.ext (h.trans h'.symm)) : schemePoint y = schemePoint y'))
  rfl

end OAI.NumberTheory.Vojta.Comparison
