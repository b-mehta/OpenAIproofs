module

public import OAI.NumberTheory.EffectiveVojta.HomogeneousPresentation
public import OAI.NumberTheory.EffectiveVojta.HeightRecipes
public import Mathlib.Data.List.Forall2

section
-- merged from OAI.NumberTheory.EffectiveVojta.TruncatedCount

/-!
# Contact data

Definition packages the two options in Theorem A; see imported files
for their respective input promises.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.EffectiveVojta

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
  {π : X ⟶ Sp k} {D : Set X}

/-- Contact specification. -/
def Contact (π : X ⟶ Sp k) (D : Set X) :=
  ModelContact π D ⊕ HomogContact π D

namespace Contact

/-- Contact presentation, using the given primitive element α and patch p. -/
def Presented (t : Contact π D) (α : k) (p : Patch π) (C : ContactCode) : Prop :=
  Sum.elim (fun m => m.Presented α p C) (fun m => m.Presented α p C) t

variable {F : Type} [Field F] [NumberField F]

/-- Predicate including non-exclusion; the structure map for x
determines the embedding k → F used throughout. -/
def hit (t : Contact π D) (x : X.pt F) (w : FinPlace F) : Prop :=
  Sum.elim (fun m => m.hit x w) (fun m => m.hit x w) t

open scoped Classical in
/-- Truncated counting function, absolutely normalized.
Each place contributes at most once, with weight
log #κ(w) / [F:ℚ]. -/
def count (t : Contact π D) (x : X.pt F) : ℝ :=
  (∑ᶠ w : FinPlace F, if t.hit x w then Real.log w.asIdeal.absNorm else 0) /
    Module.finrank ℚ F

end Contact

end OAI.NumberTheory.EffectiveVojta
end
end

end

/-!
# The finite input, its geometric semantics, and behavior required of the output

See `OAI.NumberTheory.EffectiveVojta.Statements` for the two uniform solver specifications.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta

namespace OAI.NumberTheory.EffectiveVojta

/-- The payload for one affine patch, in order:
log-canonical height, big-bundle height, truncated count. -/
abbrev Packet := HeightCode × HeightCode × ContactCode

/-- Input:
* number field code (`Coeff`, giving the minimal polynomial of a chosen primitive
  element; all field coefficients in the input/output use that element);
* list: for each patch, its equations and payload;
* degree bound and tolerance. -/
abbrev Input := (Coeff × List (EqPatch × Packet)) × (ℕ × RatCode)

/-- Output describing the exceptional set. Patch index (zero-based) and polynomial
on the patch. Include in the exception everything off the patch. -/
abbrev Cut := ℕ × Poly

/-- The mathematical problem represented by the input. `X` is the variety,
`f : Y ⟶ X` the projective modification, `D` the divisor. Use one or more
affine patches of `X` in the isomorphism locus, of which at least one is nonempty.
(In the purely projective case take `f` the identity and for example any finite
affine open cover of `X`.) -/
structure Problem where
  K : Type
  [field : Field K]
  [nf : NumberField K]
  X : Scheme.{0}
  π : X ⟶ sp K
  proper : IsProper π
  smooth : Smooth π
  integral : IsIntegral X

  D : X.IdealSheafData
  nc : HasNormalCrossings D
  err : X.Modules
  line : IsLine err
  big : Big π err

  Y : Scheme.{0}
  f : Y ⟶ X
  integralY : IsIntegral Y
  projective : OAI.NumberTheory.Vojta.Projective (f ≫ π)

  patches : List (Patch π)
  iso_over : ∀ p ∈ patches, IsIso (f ∣_ p.U)
  nonempty : ∃ p ∈ patches, (p.U : Set X).Nonempty

  hKD : Presentation (pb f (FixedRank.logCanonicalBundle π D))
  hA : Presentation (pb f err)
  contact : Contact π D.support

  b : ℕ
  ε : ℚ
  degree_pos : 1 ≤ b
  eps_pos : 0 < ε

attribute [instance] Problem.field Problem.nf

/-- That `u` codes `P` using primitive element `α`. The `Forall₂` is listwise:
equal lengths, and the relation at every index. -/
def Problem.Encoded (P : Problem) (α : P.K) (u : Input) : Prop :=
  u.1.1.Represents α ∧
  u.2.1 = P.b ∧
  u.2.2.val = P.ε ∧
  List.Forall₂ (fun patch (item : EqPatch × Packet) =>
    item.1.Encodes α patch ∧
    P.hKD.Realizes P.f patch α item.2.1 ∧
    P.hA.Realizes P.f patch α item.2.2.1 ∧
    P.contact.Presented α patch item.2.2.2) P.patches u.1.2

/-- The exceptional set: complement of a patch plus a single equation there. -/
def Problem.exception (P : Problem) (α : P.K) (patch : Patch P.π) (p : Poly) : Set P.X :=
  (patch.outside α p : Set P.X)ᶜ

attribute [local instance] FieldOfDefinition.num

/-- Correctness on all eligible points. Sections evaluated at the lift of
`x`; count and discriminant using the actual field of the point. -/
def Problem.Correct (P : Problem) (Z : Set P.X) (C : ℤ) : Prop :=
  ∀ (x : AlgPt P.π), supp x.val ∉ Z → supp x.val ∉ P.D.support →
  ∀ (F : FieldOfDefinition x), Module.finrank P.K F.F ≤ P.b →
    (∃! y : P.Y.pt (AlgebraicClosure P.K), y.hom ≫ P.f = x.val) ∧
    ∀ y : P.Y.pt (AlgebraicClosure P.K), y.hom ≫ P.f = x.val →
      P.hKD.height y ≤
        P.contact.count ⟨F.desc.val⟩ + normalizedLogDiscriminant F.F + (P.ε : ℝ) * P.hA.height y + C

/-- The cut is valid (patch index resolves, exceptional set is proper closed)
and correct with the given integer. -/
def Problem.Solved (P : Problem) (α : P.K) (e : Cut) (C : ℤ) : Prop :=
  ∃ p : Patch P.π, P.patches[e.1]? = some p ∧
    let Z := P.exception α p e.2
    IsClosed Z ∧ Z ≠ Set.univ ∧ P.Correct Z C

end OAI.NumberTheory.EffectiveVojta
