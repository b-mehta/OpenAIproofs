module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Matrix.Block
public import Mathlib.Algebra.Star.Pi

/-! # Blocks of a coordinate space

An API for the direct sum of a tuple of cohomology spaces (in
coordinates). We often want to talk about unions of blocks, cut
spaces, actions and operators, referring to the same global coordinate
space throughout.

The two types are ι (coordinate indices) and I (component/block
indices). See `Blocks.sigma` for the sigma-type case.

* `scale c` for the action by tuples
* `cut b` and `atBlock i` for projection, `Supported b` predicate
* `join` for choosing the i-th part from the i-th vector
* `Aligned` predicate of block diagonal matrices
* `weave` for the block diagonal matrix from a tuple of matrices
-/

@[expose] public section
noncomputable section

open Matrix Classical

namespace OAI.NumberTheory.Transcendence.Arcs

variable {ι I R : Type*}

@[ext] structure Blocks (ι I : Type*) where
  part : ι → I

namespace Blocks
variable (S : Blocks ι I)

def Aligned [Zero R] (A : Matrix ι ι R) : Prop :=
  ∀ j k, S.part j ≠ S.part k → A j k = 0

variable [CommRing R]

def scale : (I → R) →ₐ[R] Module.End R (ι → R) where
  toFun c := {
    toFun x j := c (S.part j) * x j
    map_add' _ _ := funext fun _ => mul_add ..
    map_smul' _ _ := funext fun _ => mul_left_comm .. }
  map_zero' := LinearMap.ext fun _ => funext fun _ => zero_mul _
  map_one' := LinearMap.ext fun _ => funext fun _ => one_mul _
  map_add' _ _ := LinearMap.ext fun _ => funext fun _ => add_mul ..
  map_mul' _ _ := LinearMap.ext fun _ => funext fun _ => mul_assoc ..
  commutes' r := LinearMap.ext fun x => funext fun j => by
    change algebraMap R (I → R) r (S.part j) * x j = r * x j
    simp

def cut (b : Set I) : Module.End R (ι → R) :=
  S.scale (b.indicator 1)

/-- Singleton cut. -/
abbrev atBlock (i : I) : Module.End R (ι → R) :=
  S.cut {i}

end Blocks
end OAI.NumberTheory.Transcendence.Arcs
