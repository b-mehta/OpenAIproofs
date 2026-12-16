module

public import OAI.NumberTheory.Transcendence.Deep.CDGA.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation

/-!
# Exterior algebra as a weak graded ring

Strict graded commutativity; GA universal property;
comparison with exterior powers as individual pieces.
See `GA.Exterior` and its namespace.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.GA

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

namespace Exterior

/-- ℤ-indexed homogeneous subgroup. -/
def part : ℤ → AddSubgroup (ExteriorAlgebra R M)
  | .ofNat n => (⋀[R]^n M).toAddSubgroup
  | .negSucc _ => ⊥

open CliffordAlgebra

variable {R M} {i : ℤ} {x : ExteriorAlgebra R M}

lemma parity (hx : x ∈ part R M i) : x ∈ evenOdd 0 i := by
  cases i with
  | ofNat n =>
    exact Submodule.mem_iSup_of_mem ⟨n, by simp⟩ hx
  | negSucc n =>
    obtain rfl : x = 0 := hx
    exact zero_mem _

lemma parity_even (h : Even i) (hx : x ∈ part R M i) : x ∈ evenOdd 0 0 := by
  have e : (i : ZMod 2) = 0 := by
    obtain ⟨k, rfl⟩ := h
    rw [← two_mul, Int.cast_mul, Int.cast_ofNat, show (2 : ZMod 2) = 0 from rfl, zero_mul]
  exact e ▸ parity hx

lemma parity_odd (h : Odd i) (hx : x ∈ part R M i) : x ∈ evenOdd 0 1 := by
  have e : (i : ZMod 2) = 1 := by
    obtain ⟨k, rfl⟩ := h
    rw [Int.cast_add, Int.cast_mul, Int.cast_ofNat, show (2 : ZMod 2) = 0 from rfl,
      zero_mul, zero_add, Int.cast_one]
  exact e ▸ parity hx

lemma comm_ι (m : M) (y : ExteriorAlgebra R M) : y * ι 0 m = ι 0 m * involute y := by
  induction y using ExteriorAlgebra.induction
  case algebraMap => rw [AlgHom.commutes, Algebra.commutes]
  case ι =>
    rw [involute_ι, mul_neg, eq_neg_iff_add_eq_zero]
    exact ExteriorAlgebra.ι_add_mul_swap _ _
  case mul ih ih' => rw [mul_assoc, ih', ← mul_assoc, ih, mul_assoc, map_mul]
  case add ih ih' => rw [add_mul, ih, ih', map_add, mul_add]

lemma comm_of_even (h : involute x = x) (y : ExteriorAlgebra R M) : x * y = y * x := by
  induction y using ExteriorAlgebra.induction with
  | algebraMap => rw [Algebra.commutes]
  | ι => rw [comm_ι, h]
  | mul _ _ ih ih' => rw [← mul_assoc, ih, mul_assoc, ih', mul_assoc]
  | add _ _ ih ih' => rw [mul_add, ih, ih', add_mul]

lemma comm_of_odd (h : involute x = -x) (y : ExteriorAlgebra R M) :
    x * y = involute y * x := by
  induction y using ExteriorAlgebra.induction with
  | algebraMap => rw [AlgHom.commutes, Algebra.commutes]
  | ι => rw [comm_ι, h, involute_ι, mul_neg, neg_mul]
  | mul _ _ ih ih' => rw [← mul_assoc, ih, mul_assoc, ih', map_mul, mul_assoc]
  | add _ _ ih ih' => rw [mul_add, ih, ih', map_add, add_mul]

lemma sq_odd (h : x ∈ evenOdd 0 1) : x * x = 0 := by
  induction x, h using odd_induction with
  | ι => exact ExteriorAlgebra.ι_sq_zero _
  | add x y hx hy ih kh =>
    rw [add_mul, mul_add, mul_add, ih, kh, zero_add, add_zero,
      comm_of_odd (involute_eq_of_mem_odd hx), involute_eq_of_mem_odd hy,
      neg_mul, neg_add_cancel]
  | ι_mul_ι_mul m m' x _ ih =>
    have H := involute_eq_of_mem_even (ι_mul_ι_mem_evenOdd_zero (R := R) 0 m m')
    rw [mul_assoc, ← mul_assoc x, ← comm_of_even H x, mul_assoc _ x, ih, mul_zero, mul_zero]

lemma part_mul {j : ℤ} {y : ExteriorAlgebra R M}
    (hx : x ∈ part R M i) (hy : y ∈ part R M j) : x * y ∈ part R M (i + j) := by
  cases i with
  | negSucc =>
    obtain rfl : x = 0 := hx
    rw [zero_mul]
    exact zero_mem _
  | ofNat n =>
    cases j with
    | negSucc =>
      obtain rfl : y = 0 := hy
      rw [mul_zero]
      exact zero_mem _
    | ofNat m =>
      exact SetLike.mul_mem_graded (A := fun k => ⋀[R]^k M) (i := n) (j := m) hx hy

end Exterior

open CliffordAlgebra Exterior in
/-- Exterior algebra with designation of its pieces as the exterior powers. -/
@[implicit_reducible] def Exterior : GA where
  carrier := ExteriorAlgebra R M
  deg := part R M
  sign := involute.toRingHom
  sign_sign := involute_involute
  one_mem := SetLike.one_mem_graded (fun k => ⋀[R]^k M)
  mul_mem := part_mul
  sign_even h hx := involute_eq_of_mem_even (parity_even h hx)
  sign_odd h hx := involute_eq_of_mem_odd (parity_odd h hx)
  comm_even h hx := comm_of_even (involute_eq_of_mem_even (parity_even h hx))
  comm_odd h hx := comm_of_odd (involute_eq_of_mem_odd (parity_odd h hx))
  mul_self_odd h hx := sq_odd (parity_odd h hx)

namespace Exterior

instance : Algebra R (Exterior R M) :=
  inferInstanceAs (Algebra R (ExteriorAlgebra R M))

variable {M} in
/-- Inclusion of generators. -/
def ι : M →ₗ[R] Exterior R M :=
  ExteriorAlgebra.ι R

variable {R M}

lemma mem_deg {n : ℕ} {x : Exterior R M} :
    x ∈ (Exterior R M).deg n ↔ x ∈ ⋀[R]^n M := Iff.rfl

lemma mem_deg_zero {x : Exterior R M} :
    x ∈ (Exterior R M).deg 0 ↔ ∃ r, algebraMap R _ r = x := by
  refine (mem_deg (n := 0)).trans ?_
  rw [ExteriorAlgebra.exteriorPower, pow_zero]
  exact Submodule.mem_one

lemma mem_deg_one {x : Exterior R M} :
    x ∈ (Exterior R M).deg 1 ↔ ∃ m, ι R m = x := by
  refine (mem_deg (n := 1)).trans ?_
  rw [ExteriorAlgebra.exteriorPower, pow_one]
  rfl

variable (M) in
@[simp] lemma algebraMap_mem (r : R) :
    algebraMap R _ r ∈ (Exterior R M).deg 0 := mem_deg_zero.mpr ⟨_, rfl⟩

variable (R) in
@[simp] lemma ι_mem (m : M) :
    ι R m ∈ (Exterior R M).deg 1 := mem_deg_one.mpr ⟨_, rfl⟩

@[simp] lemma sign_algebraMap (r : R) :
    (Exterior R M).sign (algebraMap R _ r) = algebraMap R _ r :=
  (Exterior R M).sign_deg_zero (algebraMap_mem M r)

@[simp] lemma sign_ι (m : M) : (Exterior R M).sign (ι R m) = -ι R m :=
  (Exterior R M).sign_deg_one (ι_mem R m)

@[elab_as_elim] lemma induction {p : Exterior R M → Prop} (x : Exterior R M)
    (algebraMap : ∀ r, p (algebraMap R _ r))
    (ι : ∀ m, p (ι R m))
    (mul : ∀ x y, p x → p y → p (x * y))
    (add : ∀ x y, p x → p y → p (x + y)) : p x :=
  ExteriorAlgebra.induction algebraMap ι mul add x

lemma ι_mul_mem (m : M) {i : ℤ} {x : Exterior R M} (hx : x ∈ (Exterior R M).deg i) :
    ι R m * x ∈ (Exterior R M).deg (i + 1) :=
  (Exterior R M).mul_mem_of_add_eq (add_comm 1 i) (ι_mem R m) hx

@[elab_as_elim] lemma deg_induction
    {p : ∀ (i : ℤ) (x : Exterior R M), x ∈ (Exterior R M).deg i → Prop}
    {i x} (hx : x ∈ (Exterior R M).deg i)
    (zero : ∀ i, p i 0 (zero_mem _))
    (algebraMap : ∀ r, p 0 _ (algebraMap_mem M r))
    (ι_mul : ∀ m i x hx, p i x hx → p _ _ (ι_mul_mem m hx))
    (add : ∀ i x y hx hy, p i x hx → p i y hy → p i _ (add_mem hx hy)) :
    p i x hx := by
  cases i with
  | negSucc =>
    obtain rfl : x = 0 := hx
    exact zero _
  | ofNat n =>
    refine Submodule.pow_induction_on_left' _
      (C := fun n => p n) algebraMap (fun x y n => add n x y) ?_ hx
    rintro _ ⟨m, rfl⟩ k y hy ih
    exact ι_mul m k y hy ih

variable (R M)

/-- Degree zero equivalence. -/
def base : R ≃+* (Exterior R M).deg0 where
  __ := (Exterior R M).toDeg0 (algebraMap R _) (algebraMap_mem M)
  invFun x := ExteriorAlgebra.algebraMapInv x.val
  left_inv := ExteriorAlgebra.algebraMap_leftInverse M
  right_inv := by
    rintro ⟨x, hx⟩
    obtain ⟨r, rfl⟩ := mem_deg_zero.mp hx
    exact Piece.ext (congrArg (algebraMap R _) (ExteriorAlgebra.algebraMap_leftInverse M r))

variable {R M} {i : ℤ}

@[simp] lemma base_smul (r : R) (x : Exterior R M) : base R M r • x = r • x :=
  (Algebra.smul_def r x).symm

lemma smul_mem (r : R) {x : Exterior R M} (hx : x ∈ (Exterior R M).deg i) :
    r • x ∈ (Exterior R M).deg i := by
  rw [← base_smul]
  exact (Exterior R M).deg0_smul_mem _ hx

instance : SMul R ((Exterior R M).Piece i) :=
  ⟨fun r x => ⟨_, smul_mem r x.property⟩⟩

instance : Module R ((Exterior R M).Piece i) :=
  Function.Injective.module _ ((Exterior R M).incl i) Piece.val_injective (fun _ _ => rfl)

@[simp] lemma base_smul_piece (r : R) (x : (Exterior R M).Piece i) :
    base R M r • x = r • x := Piece.ext (base_smul r x.val)

variable (R M)

/-- Generators are the degree-one piece. -/
def gen : M ≃ₗ[R] (Exterior R M).Piece 1 where
  toFun m := ⟨_, ι_mem R m⟩
  map_add' _ _ := Piece.ext (map_add (ι R) ..)
  map_smul' _ _ := Piece.ext (map_smul (ι R) ..)
  invFun x := ExteriorAlgebra.ιInv x.val
  left_inv := ExteriorAlgebra.ι_leftInverse
  right_inv := by
    rintro ⟨x, hx⟩
    obtain ⟨m, rfl⟩ := mem_deg_one.mp hx
    exact Piece.ext (congrArg (ι R) (ExteriorAlgebra.ι_leftInverse m))

lemma ι_injective : Function.Injective (ι R : M → _) :=
  ExteriorAlgebra.ι_leftInverse.injective

/-- Semilinear version of the degree-one identification. -/
def genSL : M →ₛₗ[(base R M).toRingHom] (Exterior R M).Piece 1 where
  toFun := gen R M
  map_add' := map_add _
  map_smul' r x := (map_smul (gen R M) r x).trans (base_smul_piece _ _).symm

/-! ## Universal property -/

variable {R M} {A : GA}

def ofRingHom (φ : Exterior R M →+* A)
    (h : ∀ r, φ (algebraMap R _ r) ∈ A.deg 0)
    (h' : ∀ m, φ (ι R m) ∈ A.deg 1) : Hom (Exterior R M) A where
  f := φ
  map_mem hx := by
    induction hx using deg_induction with
    | zero => simp
    | algebraMap => exact h _
    | add _ _ _ _ _ ih ih' => rw [map_add]; exact add_mem ih ih'
    | ι_mul _ _ _ _ ih =>
      rw [map_mul]
      exact A.mul_mem_of_add_eq (add_comm 1 _) (h' _) ih
  map_sign x := by
    induction x using induction with
    | algebraMap => rw [sign_algebraMap, A.sign_deg_zero (h _)]
    | ι => rw [sign_ι, A.sign_deg_one (h' _), map_neg]
    | add _ _ ih ih' => simp only [map_add, ih, ih']
    | mul _ _ ih ih' => simp only [map_mul, ih, ih']

section Lift

variable (f : R →+* A.deg0) (g : M →ₛₗ[f] A.Piece 1)

lemma exists_lift : ∃ φ : Hom (Exterior R M) A,
    (∀ r, φ.f (algebraMap R _ r) = f r) ∧ (∀ m, φ.f (ι R m) = g m) := by
  let : Algebra R A := (A.incl0.comp f).toAlgebra' (fun r => A.comm_deg0 (f r))
  let l : M →ₗ[R] A := {
    toFun := fun m => (g m).val
    map_add' := fun x y => congrArg Piece.val (map_add g x y)
    map_smul' := fun r m => congrArg Piece.val (g.map_smulₛₗ r m) }
  have sq : ∀ m, l m * l m = 0 := fun m => A.mul_self_odd odd_one (g m).property
  let φ := ExteriorAlgebra.lift R ⟨l, sq⟩
  have h r : φ (algebraMap R _ r) = f r := φ.commutes r
  have k m : φ (ι R m) = g m := ExteriorAlgebra.lift_ι_apply R l sq m
  refine ⟨ofRingHom φ.toRingHom ?_ ?_, h, k⟩
  · intro r; exact (h r).symm ▸ (f r).property
  · intro m; exact (k m).symm ▸ (g m).property

/-- Extend generator images uniquely to a graded-algebra morphism. -/
def lift : Hom (Exterior R M) A := (exists_lift f g).choose

@[simp] lemma lift_algebraMap (r : R) :
    (lift f g).f (algebraMap R _ r) = f r := (exists_lift f g).choose_spec.1 r

@[simp] lemma lift_ι (m : M) :
    (lift f g).f (ι R m) = g m := (exists_lift f g).choose_spec.2 m

end Lift

/-! ## Functoriality -/

variable {S N T P : Type*}
  [CommRing S] [AddCommGroup N] [Module S N] {f : R →+* S}
  [CommRing T] [AddCommGroup P] [Module T P] {f' : S →+* T}

section
local instance triple : RingHomCompTriple f (base S N).toRingHom
    ((base S N).toRingHom.comp f) := ⟨rfl⟩

def map (g : M →ₛₗ[f] N) : Hom (Exterior R M) (Exterior S N) :=
  lift ((base S N).toRingHom.comp f) ((genSL S N).comp g)

@[simp] lemma map_algebraMap (g : M →ₛₗ[f] N) (r : R) :
    (map g).f (algebraMap R _ r) = algebraMap S _ (f r) :=
  lift_algebraMap ((base S N).toRingHom.comp f) ((genSL S N).comp g) r

@[simp] lemma map_ι (g : M →ₛₗ[f] N) (m : M) :
    (map g).f (ι R m) = ι S (g m) :=
  lift_ι ((base S N).toRingHom.comp f) ((genSL S N).comp g) m

end

end Exterior
end OAI.NumberTheory.Transcendence.GA
