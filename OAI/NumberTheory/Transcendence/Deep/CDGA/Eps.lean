module

public import OAI.NumberTheory.Transcendence.Deep.CDGA.Basic
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Algebra.Ring.TransferInstance

/-!
# Adjoining one exterior variable

For odd k, `A.Eps hk` is A[ε] with ε of degree k. Use
`Eps.pair A hk a b` for a + ε b (variable on the **left**) and
`Eps.re`, `Eps.im` for the projections.

This uses `TrivSqZeroExt` with the sign-twisted left module structure.
We give its graded universal property.

In particular for k = -1, sections of the projection A[ε] → A encode
candidate differentials d on A (degree +1, signs and Leibniz, not
necessarily square zero; cf. `GA.IsD`). This is useful for constructing d
on presented algebras; d² = 0 can then be checked on generators since
it's a derivation.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.GA

/-! First we construct the graded ring; `EpsRaw` and declarations
in its namespace are implementation details. -/

-- Distinct wrapper to avoid instance confusion with the untwisted extension.
structure EpsRaw (A : GA) where
  first : A
  second : A

namespace EpsRaw
variable {A : GA}

def equivTSZE (A : GA) : EpsRaw A ≃ TrivSqZeroExt A A where
  toFun x := (x.first, x.second)
  invFun x := ⟨x.fst, x.snd⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Ring (EpsRaw A) :=
  @Equiv.ring _ _ (equivTSZE A)
    (@TrivSqZeroExt.ring A A _ _ (Module.compHom A A.sign) _
      (@SMulCommClass.mk _ _ _ (Module.compHom A A.sign).toSMul _
        (fun a b c => (mul_assoc (A.sign a) c b.unop).symm)))

lemma ext {x y : EpsRaw A} (h : first x = first y) (h' : second x = second y) :
    x = y := by cases x; cases y; cases h; cases h'; rfl

def flip (A : GA) : EpsRaw A →+* EpsRaw A where
  toFun x := ⟨A.sign x.first, -A.sign x.second⟩
  map_zero' := ext (map_zero A.sign) (show -A.sign 0 = 0 by simp)
  map_one' := ext (map_one A.sign) (show -A.sign 0 = 0 by simp)
  map_add' x y := ext (map_add A.sign x.first y.first)
    (show -A.sign (x.second + y.second) = -A.sign x.second + -A.sign y.second by
      rw [map_add, neg_add])
  map_mul' x y := ext (map_mul A.sign x.first y.first)
    (show -A.sign (A.sign x.first * y.second + x.second * y.first) =
      A.sign (A.sign x.first) * -A.sign y.second + -A.sign x.second * A.sign y.first by
      rw [map_add, neg_add, map_mul, map_mul, mul_neg, neg_mul])

def grade (A : GA) (k i : ℤ) : AddSubgroup (EpsRaw A) where
  carrier := {x | x.first ∈ A.deg i ∧ x.second ∈ A.deg (i - k)}
  zero_mem' := ⟨zero_mem _, zero_mem _⟩
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
  neg_mem' hx := ⟨neg_mem hx.1, neg_mem hx.2⟩

lemma even_comm {k i : ℤ} (hk : Odd k) (hi : Even i)
    {x : EpsRaw A} (hx : x ∈ grade A k i) (y : EpsRaw A) : x * y = y * x := by
  apply ext
  · exact A.comm_even hi hx.1 y.first
  · change A.sign x.first * y.second + x.second * y.first =
      A.sign y.first * x.second + y.second * x.first
    rw [A.sign_even hi hx.1, A.comm_even hi hx.1,
      A.comm_odd (hi.sub_odd hk) hx.2, add_comm]

lemma odd_comm {k i : ℤ} (hk : Odd k) (hi : Odd i)
    {x : EpsRaw A} (hx : x ∈ grade A k i) (y : EpsRaw A) :
    x * y = flip A y * x := by
  apply ext
  · exact A.comm_odd hi hx.1 y.first
  · change A.sign x.first * y.second + x.second * y.first =
      A.sign (A.sign y.first) * x.second + -A.sign y.second * x.first
    rw [A.sign_odd hi hx.1, neg_mul, A.comm_odd hi hx.1,
      A.comm_even (hi.sub_odd hk) hx.2, A.sign_sign, neg_mul, add_comm]

end EpsRaw

/-- Adjoin exterior ε of odd degree k. -/
def Eps (A : GA) {k : ℤ} (hk : Odd k) : GA where
  carrier := EpsRaw A
  sign := EpsRaw.flip A
  deg := EpsRaw.grade A k
  sign_sign x := EpsRaw.ext (A.sign_sign x.first)
    (show -A.sign (-A.sign x.second) = x.second by simp)
  one_mem := ⟨A.one_mem, zero_mem _⟩
  mul_mem {i j _ _} hx hy :=
    ⟨A.mul_mem hx.1 hy.1,
      add_mem
        (A.mul_mem_of_add_eq (by omega : i + (j - k) = i + j - k) (A.sign_mem hx.1) hy.2)
        (A.mul_mem_of_add_eq (by omega : i - k + j = i + j - k) hx.2 hy.1)⟩
  sign_even {_ x} hi hx := EpsRaw.ext (A.sign_even hi hx.1)
    (show -A.sign x.second = x.second by rw [A.sign_odd (hi.sub_odd hk) hx.2, neg_neg])
  sign_odd {_ x} hi hx := EpsRaw.ext (A.sign_odd hi hx.1)
    (show -A.sign x.second = -x.second by rw [A.sign_even (hi.sub_odd hk) hx.2])
  comm_even hi hx := EpsRaw.even_comm hk hi hx
  comm_odd hi hx := EpsRaw.odd_comm hk hi hx
  mul_self_odd {_ x} hi hx := EpsRaw.ext (A.mul_self_odd hi hx.1)
    (show A.sign x.first * x.second + x.second * x.first = 0 by
      rw [A.sign_odd hi hx.1, A.comm_even (hi.sub_odd hk) hx.2, neg_mul, neg_add_cancel])

namespace Eps

variable {A B C : GA} {k : ℤ} {hk : Odd k}

/-- Constant part. -/
def re (x : A.Eps hk) : A := EpsRaw.first x

/-- Coefficient of ε (variable on the **left**). -/
def im (x : A.Eps hk) : A := EpsRaw.second x

/-- `pair A hk a b` = a + ε b. -/
def pair (A : GA) (hk : Odd k) (a b : A) : A.Eps hk := ⟨a, b⟩

@[ext] lemma ext {x y : A.Eps hk} (h : re x = re y) (h' : im x = im y) : x = y :=
  EpsRaw.ext h h'

lemma mem_deg (x : A.Eps hk) (i) :
    x ∈ (A.Eps hk).deg i ↔ re x ∈ A.deg i ∧ im x ∈ A.deg (i - k) := Iff.rfl

@[simp] lemma re_pair (a b : A) : re (pair A hk a b) = a := rfl
@[simp] lemma im_pair (a b : A) : im (pair A hk a b) = b := rfl

@[simp] lemma re_zero : re (0 : A.Eps hk) = 0 := rfl
@[simp] lemma im_zero : im (0 : A.Eps hk) = 0 := rfl

@[simp] lemma re_one : re (1 : A.Eps hk) = 1 := rfl
@[simp] lemma im_one : im (1 : A.Eps hk) = 0 := rfl

@[simp] lemma re_add (x y : A.Eps hk) : re (x + y) = re x + re y := rfl
@[simp] lemma im_add (x y : A.Eps hk) : im (x + y) = im x + im y := rfl

@[simp] lemma re_mul (x y : A.Eps hk) : re (x * y) = re x * re y := rfl
@[simp] lemma im_mul (x y : A.Eps hk) : im (x * y) = A.sign (re x) * im y + im x * re y := rfl

@[simp] lemma re_sign (x : A.Eps hk) : re ((A.Eps hk).sign x) = A.sign (re x) := rfl
@[simp] lemma im_sign (x : A.Eps hk) : im ((A.Eps hk).sign x) = -A.sign (im x) := rfl

/-- Bundled constant projection. -/
def proj (A : GA) (hk : Odd k) : Hom (A.Eps hk) A where
  f := {
    toFun := re
    map_zero' := re_zero
    map_one' := re_one
    map_add' := re_add
    map_mul' := re_mul
  }
  map_mem h := h.1
  map_sign := re_sign

def imAdd (A : GA) (hk : Odd k) : A.Eps hk →+ A where
  toFun := im
  map_zero' := im_zero
  map_add' := im_add

@[simp] lemma re_sum {ι} (s : Finset ι) (f : ι → A.Eps hk) :
    re (∑ i ∈ s, f i) = ∑ i ∈ s, re (f i) := map_sum (proj A hk).f _ _

@[simp] lemma im_sum {ι} (s : Finset ι) (f : ι → A.Eps hk) :
    im (∑ i ∈ s, f i) = ∑ i ∈ s, im (f i) := map_sum (imAdd A hk) _ _

section

/-- Build an additive map into A[ε]. -/
def pairAdd (A : GA) (hk : Odd k) {G : Type*} [AddZeroClass G]
    (f g : G →+ A) : G →+ A.Eps hk where
  toFun x := pair A hk (f x) (g x)
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

/-- Build a ring map into A[ε] from an ordinary ring map and a
"derivation" satisfying the sign-twisted Leibniz rule. -/
def pairRing (A : GA) (hk : Odd k) {R : Type*} [NonAssocSemiring R]
    (f : R →+* A) (δ : R →+ A)
    (hmul : ∀ x y, δ (x * y) = δ x * f y + A.sign (f x) * δ y) :
    R →+* A.Eps hk where
  __ := pairAdd A hk f.toAddMonoidHom δ
  map_one' := ext (map_one f) (show δ 1 = 0 by simpa using hmul 1 1)
  map_mul' x y := ext (map_mul f x y) ((hmul x y).trans (add_comm _ _))

/-- Build a graded map into B[ε]. -/
def pairHom (hk : Odd k) (φ : Hom A B) (δ : A →+ B)
    (hmul : ∀ x y, δ (x * y) = δ x * φ.f y + B.sign (φ.f x) * δ y)
    (hmem : ∀ ⦃i x⦄, x ∈ A.deg i → δ x ∈ B.deg (i - k))
    (hsign : ∀ x, δ (A.sign x) = -B.sign (δ x)) :
    Hom A (B.Eps hk) where
  f := pairRing B hk φ.f δ hmul
  map_mem h := ⟨φ.map_mem h, hmem h⟩
  map_sign x := ext (φ.map_sign x) (hsign x)

end

/-- Constant inclusion. -/
def inc (A : GA) (hk : Odd k) : Hom A (A.Eps hk) :=
  pairHom hk (.id _) 0 (by simp) (by simp) (by simp)

@[simp] lemma re_inc (x : A) : re ((inc A hk).f x) = x := rfl

@[simp] lemma im_inc (x : A) : im ((inc A hk).f x) = 0 := rfl

end Eps

/-! ## Constructing differentials -/

/-- Jet extension (ε has degree −1). -/
abbrev jet (A : GA) : GA := A.Eps odd_neg_one

section
open Eps
variable {A : GA}

/-- Additive map encoded by a map to the jet extension. -/
def Hom.jetD (θ : Hom A A.jet) : A →+ A :=
  (imAdd A odd_neg_one).comp θ.f.toAddMonoidHom

lemma Hom.jetD_apply (θ : Hom A A.jet) (x) : θ.jetD x = im (θ.f x) := rfl

/-- If θ is a section, this map satisfies the derivation rules. -/
lemma Hom.jetD_isD (θ : Hom A A.jet) (h : ∀ x, re (θ.f x) = x) :
    A.IsD θ.jetD where
  d_mem {i x} hx := by simpa [jetD_apply] using ((mem_deg _ i).mp (θ.map_mem hx)).2
  d_mul x y := by simp [jetD_apply, h, add_comm]
  d_sign x := by simp [jetD_apply]

end

/-! ## Prolonging ordinary derivations

To extend d on a de Rham algebra one wants a graded ring map into the jet
extension taking functions r to r + ε δr and generators like δr or dlog u
to themselves. We verify here that such an assignment respects Leibniz, log
and chain-rule relations.
-/

structure Jet (R : Type*) [CommRing R] (A : GA) where
  base : R →+* A.deg0
  δ : R →+ A.Piece 1
  δ_mul (x y : R) : δ (x * y) = base x • δ y + base y • δ x

namespace Jet

open Eps
variable {A : GA} {R : Type*} [CommRing R] (J : Jet R A)

@[simp] lemma δ_one : J.δ 1 = 0 := by simpa using J.δ_mul 1 1

/-- Jet-shift the functions. -/
def push : R →+* A.jet.deg0 where
  toFun x := ⟨pair A odd_neg_one (J.base x) (J.δ x),
    (mem_deg _ 0).mpr ⟨(J.base x).property, (J.δ x).property⟩⟩
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext
    · simp
    · simp [J.δ_mul, A.deg0_smul]
      rw [A.comm_deg0 (J.base y)]

@[simp] lemma re_push (x) : re (J.push x : A.jet) = J.base x := rfl

@[simp] lemma im_push (x) : im (J.push x : A.jet) = J.δ x := rfl

/-- Include degree-one forms (as constants in ε). -/
def up (A : GA) : A.Piece 1 →+ A.jet.Piece 1 :=
  (inc A odd_neg_one).component 1

@[simp] lemma coe_up (z : A.Piece 1) : (up A z : A.jet) = (inc A odd_neg_one).f z := rfl

lemma skew (x y : A.Piece 1) : (x : A) * y = -((y : A) * x) := by
  rw [A.comm_deg_one x.property, A.sign_deg_one y.property, neg_mul]

lemma push_mul (x y : R) :
    up A (J.δ (x * y)) = J.push x • up A (J.δ y) + J.push y • up A (J.δ x) := by
  ext
  · simp [J.δ_mul, GA.deg0_smul]
  · simp [GA.deg0_smul]
    rw [skew, neg_add_cancel]

/-- For relations like δ(α(u)) = α(u) dlog(u). -/
lemma push_log {x : R} {z : A.Piece 1} (h : J.δ x = J.base x • z) :
    up A (J.δ x) = J.push x • up A z := by
  ext
  · simp [h, GA.deg0_smul]
  · simp [h, GA.deg0_smul, mul_assoc, A.mul_self_odd odd_one z.property]

lemma push_chain {ι : Type*} [Fintype ι] {u : R} {x du : ι → R}
    (hu : J.δ u = ∑ i, J.base (du i) • J.δ (x i))
    (h : ι → ι → R) (hs : ∀ i j, h i j = h j i)
    (hd : ∀ i, J.δ (du i) = ∑ j, J.base (h i j) • J.δ (x j)) :
    up A (J.δ u) = ∑ i, J.push (du i) • up A (J.δ (x i)) := by
  ext
  · simp [hu, GA.deg0_smul]
  · simp [GA.deg0_smul, hd, Finset.sum_mul, mul_assoc]
    symm
    rw [← Finset.sum_product _ _ (fun p =>
      (J.base (h p.1 p.2) : A) * ((J.δ (x p.2) : A) * J.δ (x p.1)))]
    apply Finset.sum_ninvolution Prod.swap
    · rintro ⟨i, j⟩
      simp only [Prod.swap_prod_mk]
      rw [hs i j, skew, mul_neg, neg_add_cancel]
    · rintro ⟨i, j⟩ hn e
      have hij : j = i := congrArg Prod.fst e
      subst j
      apply hn
      simp [A.mul_self_odd odd_one (J.δ (x i)).property]
    · simp
    · exact Prod.swap_swap

end Jet

end OAI.NumberTheory.Transcendence.GA
