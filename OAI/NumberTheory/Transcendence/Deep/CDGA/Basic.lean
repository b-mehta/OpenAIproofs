module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Ring.Int.Parity

/-!
# Weak graded-commutative (differential) rings

`GA` bundles a ring of "total" elements together with homogeneous
subgroups indexed by ℤ. We have strict graded commutativity (odd
elements square to zero). The grading is weak in that those subgroups
need neither span the ring nor be independent. This allows e.g. products,
germs and quotients without finiteness hypotheses. In particular, when
making cochain complexes we must take the actual indicated homogeneous
pieces, not the larger total ring! Calculations (e.g., building maps) can
stay mostly in the total ring, avoiding degree casts.

`CDGA` adds a differential of degree +1 on this same total ring.

Maps `GA.Hom`, `CDGA.Hom` work across universes. Write `φ.f` for the ring
map. `GA.deg0` is a central subring; write `φ.f0` for its induced map.

`A.Piece i` is the homogeneous piece (a typed wrapper with value `x.val`
and proof `x.property` of membership in `A.deg i`; reduces typeclass and
proof-term costs compared to the plain subtype). `A.deg0` means `A.Piece 0`.
`A.incl i` and `A.incl0` are bundled inclusions. `A.pieceEquiv` identifies
the wrapper with the usual mathlib submodule.

Implementation tip: for a concrete construction `def foo : GA` (or CDGA)
where users need to interchange `foo.carrier` with a concrete type, consider
`@[implicit_reducible] def` (as on `CDGA.only` below) for better interop.
This lets `rw` and typeclass resolution unfold it at implicit args/unification,
without the `simp` discrimination issues and performance risk of `abbrev`
(which can let `simp` reduce away just some occurrences of projections).
Prefer one form (concrete type vs GA carrier) consistently in a proof where
possible; e.g. extra instances indexed on the concrete type may not synthesize
on the carrier.

The separate file using `Cx` gives the actual complex of abelian groups.
-/

@[expose] public section

universe u

namespace OAI.NumberTheory.Transcendence

/-- A ring with designated homogeneous subgroups, strictly graded-commutative.
Not required to equal the direct sum! -/
structure GA where
  /-- The total ring. -/
  carrier : Type u
  [instRing : Ring carrier]
  /-- Elements of each degree. -/
  deg : ℤ → AddSubgroup carrier
  /-- Parity involution. -/
  sign : carrier →+* carrier
  sign_sign (x) : sign (sign x) = x
  one_mem : 1 ∈ deg 0
  mul_mem {i j x y} : x ∈ deg i → y ∈ deg j → x * y ∈ deg (i + j)
  sign_even {i x} : Even i → x ∈ deg i → sign x = x
  sign_odd {i x} : Odd i → x ∈ deg i → sign x = -x
  comm_even {i x} : Even i → x ∈ deg i → ∀ y, x * y = y * x
  comm_odd {i x} : Odd i → x ∈ deg i → ∀ y, x * y = sign y * x
  mul_self_odd {i x} : Odd i → x ∈ deg i → x * x = 0

namespace GA

attribute [instance] instRing
instance : CoeSort GA (Type _) := ⟨carrier⟩

/-- A map preserving degrees and signs. -/
structure Hom (A B : GA) where
  f : A →+* B
  map_mem {i x} : x ∈ A.deg i → f x ∈ B.deg i
  map_sign (x : A) : f (A.sign x) = B.sign (f x)

attribute [simp] sign_sign one_mem Hom.map_sign

section
variable (A : GA) {i j : ℤ} {x y : A}

lemma sign_mem (h : x ∈ A.deg i) : A.sign x ∈ A.deg i := by
  rcases Int.even_or_odd i with hi | hi
  · rw [A.sign_even hi h]
    exact h
  · rw [A.sign_odd hi h]
    exact neg_mem h

lemma sign_deg_zero (h : x ∈ A.deg 0) : A.sign x = x :=
  A.sign_even Even.zero h

lemma sign_deg_one (h : x ∈ A.deg 1) : A.sign x = -x :=
  A.sign_odd odd_one h

lemma comm_deg_zero (h : x ∈ A.deg 0) (y : A) : x * y = y * x :=
  A.comm_even Even.zero h y

lemma comm_deg_one (h : x ∈ A.deg 1) (y : A) : x * y = A.sign y * x :=
  A.comm_odd odd_one h y

lemma mul_mem_of_add_eq {k} (e : i + j = k) (h : x ∈ A.deg i) (h' : y ∈ A.deg j) :
    x * y ∈ A.deg k :=
  e ▸ A.mul_mem h h'

/-- The commutative subring of degree zero elements. -/
def deg0Subring : Subring A where
  __ := A.deg 0
  one_mem' := A.one_mem
  mul_mem' := A.mul_mem

/-- Typed elements of a given degree. Isomorphic to the subtype
`↥(A.deg i)`; use this wrapper for better instance synthesis. -/
structure Piece (i : ℤ) where
  val : A
  property : val ∈ A.deg i

/-- The commutative ring of elements of degree zero. -/
abbrev deg0 := A.Piece 0

instance : CoeOut (A.Piece i) A := ⟨Piece.val⟩
attribute [coe] Piece.val
attribute [simp] Piece.property

namespace Piece

variable {A}

@[ext] lemma ext {x y : A.Piece i} (h : (x : A) = y) : x = y := by
  cases x; cases y; cases h; rfl

lemma val_injective : Function.Injective (val : A.Piece i → _) :=
  fun _ _ => ext

instance : Zero (A.Piece i) := ⟨⟨0, zero_mem _⟩⟩
instance : Add (A.Piece i) := ⟨fun x y => ⟨_, add_mem x.property y.property⟩⟩
instance : Neg (A.Piece i) := ⟨fun x => ⟨_, neg_mem x.property⟩⟩
instance : Sub (A.Piece i) := ⟨fun x y => ⟨_, sub_mem x.property y.property⟩⟩
instance : SMul ℕ (A.Piece i) := ⟨fun n x => ⟨_, nsmul_mem x.property n⟩⟩
instance : SMul ℤ (A.Piece i) := ⟨fun n x => ⟨_, zsmul_mem x.property n⟩⟩

instance : AddCommGroup (A.Piece i) :=
  val_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : One A.deg0 := ⟨⟨_, A.one_mem⟩⟩
instance : Mul A.deg0 := ⟨fun x y => ⟨_, A.mul_mem x.property y.property⟩⟩
instance : Pow A.deg0 ℕ := ⟨fun x n => ⟨_, A.deg0Subring.pow_mem x.property n⟩⟩
instance : NatCast A.deg0 := ⟨fun n => ⟨_, natCast_mem A.deg0Subring n⟩⟩
instance : IntCast A.deg0 := ⟨fun n => ⟨_, intCast_mem A.deg0Subring n⟩⟩

instance : CommRing A.deg0 where
  toRing := val_injective.ring _ rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
  mul_comm x y := ext (A.comm_deg_zero x.property y)

@[simp, norm_cast] lemma val_zero : ((0 : A.Piece i) : A) = 0 := rfl

@[simp, norm_cast] lemma val_add (x y : A.Piece i) :
    val (x + y) = (x : A) + y := rfl

@[simp, norm_cast] lemma val_one : ((1 : A.deg0) : A) = 1 := rfl

@[simp, norm_cast] lemma val_mul (x y : A.deg0) : val (x * y) = (x : A) * y := rfl

end Piece

@[simp] lemma sign_deg0 (x : A.deg0) : A.sign x = x :=
  A.sign_deg_zero x.property

lemma comm_deg0 (x : A.deg0) (y : A) : x * y = y * x :=
  A.comm_deg_zero x.property y

/-- Inclusion of a piece. -/
def incl (i : ℤ) : A.Piece i →+ A where
  toFun := Piece.val
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Inclusion of the degree-zero piece. -/
def incl0 : A.deg0 →+* A where
  __ := A.incl 0
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma Piece.val_sum {ι} (s : Finset ι) (f : ι → A.Piece i) :
    ((∑ k ∈ s, f k : A.Piece i) : A) = ∑ k ∈ s, (f k : A) :=
  map_sum (A.incl i) f s

-- Do not index the instance search by the carrier projection, which
-- can reduce away for concrete constructions. deg0 already controls it.
instance : Algebra A.deg0 (no_index A.carrier) :=
  A.incl0.toAlgebra' A.comm_deg0

lemma deg0_smul (r : A.deg0) (x : A) : r • x = (r : A) * x := rfl

lemma deg0_smul_mem (r : A.deg0) (h : x ∈ A.deg i) : r • x ∈ A.deg i :=
  A.mul_mem_of_add_eq (zero_add i) r.property h

instance : SMul A.deg0 (A.Piece i) :=
  ⟨fun r x => ⟨_, A.deg0_smul_mem r x.property⟩⟩

instance : Module A.deg0 (A.Piece i) :=
  Function.Injective.module _ (A.incl i) Piece.val_injective (fun _ _ => rfl)

@[simp, norm_cast] lemma Piece.val_smul (r : A.deg0) (x : A.Piece i) :
    Piece.val (r • x) = r • (x : A) := rfl

/-- Factor an additive map through a degree piece. -/
def toPiece {G : Type*} [AddZeroClass G] (i : ℤ) (f : G →+ A)
    (h : ∀ z, f z ∈ A.deg i) : G →+ A.Piece i where
  toFun z := ⟨f z, h z⟩
  map_zero' := Piece.ext (map_zero f)
  map_add' x y := Piece.ext (map_add f x y)

/-- Factor a ring map through degree zero. -/
def toDeg0 {R : Type*} [NonAssocSemiring R] (f : R →+* A)
    (h : ∀ z, f z ∈ A.deg 0) : R →+* A.deg0 where
  __ := A.toPiece 0 f.toAddMonoidHom h
  map_one' := Piece.ext (map_one f)
  map_mul' x y := Piece.ext (map_mul f x y)

end

namespace Hom

variable {A B C D : GA}

lemma f_injective : Function.Injective (f : Hom A B → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

@[ext] lemma ext {φ ψ : Hom A B} (h : ∀ x, φ.f x = ψ.f x) : φ = ψ :=
  f_injective (RingHom.ext h)

/-- Restriction to each degree. -/
def component (φ : Hom A B) (i : ℤ) : A.Piece i →+ B.Piece i :=
  B.toPiece i (φ.f.toAddMonoidHom.comp (A.incl i))
    (fun x => φ.map_mem x.property)

def id (A : GA) : Hom A A where
  f := .id _
  map_mem h := h
  map_sign _ := rfl

def comp (ψ : Hom B C) (φ : Hom A B) : Hom A C where
  f := ψ.f.comp φ.f
  map_mem h := ψ.map_mem (φ.map_mem h)
  map_sign _ := by simp

@[simp] lemma id_f : (id A).f = .id _ := rfl

@[simp] lemma comp_f (ψ : Hom B C) (φ : Hom A B) :
    (ψ.comp φ).f = ψ.f.comp φ.f := rfl

end Hom

/-- The derivation rules for an additive map d expected to define
a differential, before checking d² = 0. -/
structure IsD (A : GA) (d : A →+ A) : Prop where
  d_mem {i x} : x ∈ A.deg i → d x ∈ A.deg (i + 1)
  d_mul (x y : A) : d (x * y) = d x * y + A.sign x * d y
  d_sign (x : A) : d (A.sign x) = - A.sign (d x)

namespace IsD

variable {A : GA} {d : A →+ A}

lemma d_d_mul (h : A.IsD d) (x y : A) :
    d (d (x * y)) = d (d x) * y + x * d (d y) := by
  rw [h.d_mul, map_add, h.d_mul, h.d_mul, h.d_sign, A.sign_sign,
    neg_mul, add_assoc, add_neg_cancel_left]

end IsD
end GA

/-- Weakly graded, strictly graded-commutative differential ring. -/
structure CDGA extends GA where
  d : carrier →+ carrier
  d_mem {i x} : x ∈ deg i → d x ∈ deg (i + 1)
  d_mul (x y) : d (x * y) = d x * y + sign x * d y
  d_sign (x) : d (sign x) = - sign (d x)
  d_d (x) : d (d x) = 0

instance : CoeSort CDGA (Type _) := ⟨fun A => A.carrier⟩
instance : Coe CDGA GA := ⟨CDGA.toGA⟩

/-- Equip with differential from checked derivation rules and d² = 0. -/
abbrev GA.IsD.cdga {A : GA} {d : A →+ A} (h : A.IsD d) (h' : ∀ x, d (d x) = 0) :
    CDGA where
  toGA := A
  d := d
  d_d := h'
  __ := h

namespace CDGA

/-- Morphism of differential graded rings. -/
structure Hom (A B : CDGA) extends toGA : GA.Hom A B where
  map_d (x) : f (A.d x) = B.d (f x)

attribute [simp] d_sign d_d Hom.map_d

namespace Hom
variable {A B C D : CDGA}

lemma toGA_injective : Function.Injective (toGA : Hom A B → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

@[ext] lemma ext {φ ψ : Hom A B} (h : ∀ x, φ.f x = ψ.f x) : φ = ψ :=
  toGA_injective (GA.Hom.ext h)

lemma congr_f {φ ψ : Hom A B} (h : φ = ψ) (x : A) : φ.f x = ψ.f x := h ▸ rfl

def id (A : CDGA) : Hom A A where
  toGA := .id _
  map_d _ := rfl

def comp (ψ : Hom B C) (φ : Hom A B) : Hom A C where
  toGA := ψ.toGA.comp φ.toGA
  map_d _ := by simp

end Hom

end CDGA

end OAI.NumberTheory.Transcendence
