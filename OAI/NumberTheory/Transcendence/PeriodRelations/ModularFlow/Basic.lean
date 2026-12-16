module

public import OAI.NumberTheory.Transcendence.Tensor.Price
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Tactic.DeriveFintype
public import OAI.NumberTheory.Transcendence.Arith.Adelic.Defs
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs

/-!
# Modular inequality

Statement, paper 7 prop:T-modular. Also modulo two consequence and eq:T-width.
All angles (with fixed tie-break). Ports can be numbered in
any order. Arclength integral uses the usual angle parametrization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow

open Tensor MeasureTheory
open scoped Classical RealInnerProductSpace

/-- Angle variable in one turn. Use `/2` on the integral for half arclength. -/
def turn : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))

def dir (t : ℝ) : Plane := !₂[Real.cos t, Real.sin t]

structure Block where
  k : ℕ
  m : ℕ
  M : Matrix (Fin k) (Fin m) ℤ
  rank : LinearIndependent ℚ fun i => (fun j => (M i j : ℚ))
  minors (cols : Fin k ↪o Fin m) :
    let d := (M.submatrix id cols).det
    d ≠ 0 → d = 1 ∨ d = -1
  site : Fin m → Plane
  tie : Equiv.Perm (Fin m)
  D : Type
  [group : AddCommGroup D]
  [finite : Fintype D]

attribute [instance] Block.group Block.finite

namespace Block

variable (B : Block)

def word (s : Fin B.m → B.D) : Prop :=
  ∃ p : Fin B.k → B.D, ∀ i, s i = ∑ r, B.M r i • p r

def col (i : Fin B.m) : Fin B.k → ℚ := fun r => B.M r i

def earlier (g : Plane) (j i : Fin B.m) : Prop :=
  ⟪B.site i, g⟫ < ⟪B.site j, g⟫ ∨ (⟪B.site i, g⟫ = ⟪B.site j, g⟫ ∧ B.tie j < B.tie i)

def pivot (g : Plane) (i : Fin B.m) : Prop :=
  B.col i ∉ Submodule.span ℚ (B.col '' {j | B.earlier g j i})

end Block

structure Tile where
  n : ℕ
  block : Fin n → Block

namespace Tile

variable (T : Tile)

abbrev Port := Σ b : Fin T.n, Fin (T.block b).m
abbrev D (i : T.Port) := (T.block i.1).D
abbrev X := ∀ i : T.Port, T.D i

def site (i : T.Port) := (T.block i.1).site i.2
def pivot (g : Plane) (i : T.Port) := (T.block i.1).pivot g i.2

def word (x : T.X) : Prop := ∀ b, (T.block b).word (fun i => x ⟨b, i⟩)

def Y (x : T.X) : ℂ := if T.word x then 1 else 0

def layout : Layout Plane T.X := Layout.pi (fun i => Layout.atom (T.site i) _)

def weight (g : Plane) : ℝ :=
  ∑ i, if T.pivot g i then bits (T.D i) * ⟪T.site i, g⟫ else 0

def w : ℝ := (∫ t, T.weight (dir t) ∂turn) / 2

end Tile

end OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow
