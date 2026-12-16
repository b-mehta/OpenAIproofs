module

public import Mathlib.Algebra.Module.Submodule.Invariant
public import Mathlib.FieldTheory.IntermediateField.Basic
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix
public import OAI.NumberTheory.Transcendence.Groups.Affine.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix
open Function (Injective Surjective)

/-- A framed comparison system. The Betti realization is `n → ℚ`, the de Rham realization
`n → K`, and their complexifications identified by `P`. Also, one has extra operators
`T i` on the complex Betti realization. -/
@[ext]
structure RSys (K : IntermediateField ℚ ℂ) (I : Type*) (n : Type)
    [DecidableEq n] [Fintype n] where
  /-- Comparison (Betti to de Rham). -/
  P : GL n ℂ
  /-- Operators. -/
  T : I → GL n ℂ

namespace RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable (X : RSys K I n) (Y : RSys K I m)

/-! ## Morphisms, subobjects, subquotients -/

/-- Transport a matrix between the two Betti realizations to the de Rham side. -/
def dR (f : Matrix m n ℂ) : Matrix m n ℂ :=
  Y.P.val * f * (X.P⁻¹).val

/-- Morphism from X to Y (written on the complex Betti side).
Rational, rational over K on the de Rham side, and intertwining the operators.
We use the field automorphism test for rationality; see the `Groups.Affine` files. -/
structure IsHom (f : Matrix m n ℂ) : Prop where
  rat : IsRationalPoint ℚ f
  rat_dR : IsRationalPoint K (X.dR Y f)
  comm (i : I) : f * (X.T i).val = (Y.T i).val * f

/-- X is a subquotient of Y: a quotient of some subobject of Y.
Use e.g. `⟨.of idx, Z, i, p, ...⟩` to insert a witness. -/
def Subquotient : Prop :=
  ∃ (u : FI) (Z : RSys K I u) (i : Matrix m u ℂ) (p : Matrix n u ℂ),
    Z.IsHom Y i ∧ Injective i.mulVec ∧ Z.IsHom X p ∧ Surjective p.mulVec

/-! ## Tensor operations -/

variable (K I) in
/-- Unit system. -/
@[simps]
def unit : RSys K I Unit where
  P := 1
  T _ := 1

/-- Direct sum. -/
@[simps]
def sum : RSys K I (n ⊕ m) where
  P := glSum (X.P, Y.P)
  T i := glSum (X.T i, Y.T i)

/-- Tensor product. -/
@[simps]
def tens : RSys K I (n × m) where
  P := glTens (X.P, Y.P)
  T i := glTens (X.T i, Y.T i)

/-- Dual. -/
@[simps]
def dual : RSys K I n where
  P := glDual X.P
  T i := glDual (X.T i)

/-! ## Other operations -/

/-- Reindex coordinates. -/
@[simps]
def reindex (e : n ≃ m) : RSys K I m where
  P := glReindex e X.P
  T i := glReindex e (X.T i)

/-- Change base field and indices. Typically used with K ≤ L. -/
@[simps]
def restrict (L : IntermediateField ℚ ℂ) {J : Type*} (r : J → I) : RSys L J n where
  P := X.P
  T j := X.T (r j)

/-! ## Predicates on systems -/

variable (K I) in
/-- Predicates on systems. -/
abbrev Pred :=
  ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a], RSys K I a → Prop

/-- Closed under tensor constructions and subquotients. -/
structure Pred.TensorClosed (p : Pred K I) : Prop where
  unit : p (unit K I)
  sum ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ : p A → p B → p (A.sum B)
  tens ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ : p A → p B → p (A.tens B)
  dual ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄ : p A → p A.dual
  subquotient ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ : p B → A.Subquotient B → p A

/-- Closure of a class of systems under tensor constructions and subquotients. -/
inductive Pred.Generate (p : Pred K I) : Pred K I where
  | of ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄ : p A → p.Generate A
  | unit : p.Generate (unit K I)
  | sum ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ :
    p.Generate A → p.Generate B → p.Generate (A.sum B)
  | tens ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ :
    p.Generate A → p.Generate B → p.Generate (A.tens B)
  | dual ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄ :
    p.Generate A → p.Generate A.dual
  | subquotient ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ :
    p.Generate B → A.Subquotient B → p.Generate A

namespace Pred

variable {X Y}

lemma tensorClosed_generate (p : Pred K I) : p.Generate.TensorClosed where
  unit := .unit
  sum := .sum
  tens := .tens
  dual := .dual
  subquotient := .subquotient

variable {p q : Pred K I}

lemma generate_le (h : p ≤ q) (hq : q.TensorClosed) : p.Generate ≤ q := by
  intro a _ _ X hX
  induction hX with
  | of hX => exact h _ _ _ _ hX
  | unit => exact hq.unit
  | sum _ _ ih jh => exact hq.sum ih jh
  | tens _ _ ih jh => exact hq.tens ih jh
  | dual _ ih => exact hq.dual ih
  | subquotient _ hsub ih => exact hq.subquotient ih hsub

end Pred

/-! ## Groups, torsors -/

/-- The comparison jump at σ (especially, for σ fixing K). -/
def jump (σ : GalC) : GL n ℂ :=
  X.P⁻¹ * twist σ X.P

/-- Index type for generators. -/
abbrev Gen (K : IntermediateField ℚ ℂ) (I : Type*) :=
  I ⊕ {σ : GalC // Fixes σ K}

/-- Common-indexed family of generators (for the rational Zariski closure). -/
def gen : Gen K I → GL n ℂ :=
  Sum.elim X.T (fun σ => X.jump σ.val)

end RSys

end OAI.NumberTheory.Transcendence.Groups
