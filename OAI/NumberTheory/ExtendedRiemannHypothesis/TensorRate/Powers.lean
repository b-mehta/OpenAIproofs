module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Blocks
public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Labels
public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Mask

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Spectrum

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.DirectSum

/-!
# Direct sum law and the tensor semiring

The set of all restrictions to a test layout sends direct sums to
Minkowski sums. It detects equality in the semiring. With multiplexing
(`Separation`), we'll implement the direct sums this way.

Compare OAI/LinearAlgebra/SpectralBooks (`TensorSemiring`,
`SiteTensor` etc.); we don't import that development.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor Schanuel TensorPrice
open scoped Pointwise

variable {K S J X Y : Type} [Field K]

namespace TensorClass

instance : LE (TensorClass K S) where
  le := Quotient.lift₂ (fun a b : Obj K S => b.Res a)
    (fun _ _ _ _ h g => propext ⟨fun f => g.2.trans (f.trans h.1),fun f => g.1.trans (f.trans h.2)⟩)

lemma tensorClass_le {x y : Obj K S} : tensorClass x ≤ tensorClass y ↔ y.Res x := Iff.rfl

instance : PartialOrder (TensorClass K S) where
  le_refl x := by
    obtain ⟨x,rfl⟩ := tensorClass_onto x
    exact tensorClass_le.mpr (.refl _)
  le_trans x y z := by
    obtain ⟨x,rfl⟩ := tensorClass_onto x
    obtain ⟨y,rfl⟩ := tensorClass_onto y
    obtain ⟨z,rfl⟩ := tensorClass_onto z
    simp only [tensorClass_le]
    exact fun f g => g.trans f
  le_antisymm x y := by
    obtain ⟨x,rfl⟩ := tensorClass_onto x
    obtain ⟨y,rfl⟩ := tensorClass_onto y
    exact fun f g => tensorClass_eq.mpr ⟨tensorClass_le.mp g,tensorClass_le.mp f⟩

scoped instance : Zero (TensorClass K S) := ⟨tensorClass 0⟩
scoped instance : One (TensorClass K S) := ⟨tensorClass 1⟩
scoped instance : Mul (TensorClass K S) where
  mul := Quotient.lift₂ (fun a b : Obj K S => tensorClass (a*b))
    (fun _ _ _ _ f g => tensorClass_eq.mpr ⟨f.1.mul g.1,f.2.mul g.2⟩)

lemma tensorClass_zero : tensorClass 0 = (0 : TensorClass K S) := rfl
lemma tensorClass_one : tensorClass 1 = (1 : TensorClass K S) := rfl
lemma tensorClass_mul (x y : Obj K S) : tensorClass (x*y) = tensorClass x * tensorClass y := rfl

scoped instance : CommMonoidWithZero (TensorClass K S) where
  mul_assoc x y z := by
    obtain ⟨x,rfl⟩ := tensorClass_onto x
    obtain ⟨y,rfl⟩ := tensorClass_onto y
    obtain ⟨z,rfl⟩ := tensorClass_onto z
    exact congrArg tensorClass (mul_assoc x y z)
  mul_comm x y := by
    obtain ⟨x,rfl⟩ := tensorClass_onto x
    obtain ⟨y,rfl⟩ := tensorClass_onto y
    exact congrArg tensorClass (mul_comm x y)
  one_mul x := by obtain ⟨x,rfl⟩ := tensorClass_onto x; exact congrArg tensorClass (one_mul x)
  mul_one x := by obtain ⟨x,rfl⟩ := tensorClass_onto x; exact congrArg tensorClass (mul_one x)
  zero_mul x := by obtain ⟨x,rfl⟩ := tensorClass_onto x; exact congrArg tensorClass (zero_mul x)
  mul_zero x := by obtain ⟨x,rfl⟩ := tensorClass_onto x; exact congrArg tensorClass (mul_zero x)

def mapTensorClass : Obj K S →*₀ TensorClass K S where
  toFun := tensorClass
  map_zero' := tensorClass_zero
  map_one' := tensorClass_one
  map_mul' := tensorClass_mul

lemma tensorClass_pow (x : Obj K S) (n : ℕ) : tensorClass (x^n) = tensorClass x ^ n :=
  map_pow mapTensorClass x n

lemma tensorClass_eq_zero {x : Obj K S} : tensorClass x = 0 ↔ x = 0 :=
  ⟨fun e => by
    by_contra hx
    exact ((tensorClass_eq.mp (show tensorClass x = tensorClass 0 from e)).2.ne hx) rfl, fun e => e ▸ rfl⟩

lemma nonneg (x : TensorClass K S) : 0 ≤ x := by
  obtain ⟨x,rfl⟩ := tensorClass_onto x
  exact tensorClass_le.mpr (.zero _)

/-- All restrictions to layout M. -/
def down [Finite Y] (M : Layout S Y) (x : TensorClass K S) : Set (Y → K) :=
  {u | tensorClass (Raw.of M u).obj ≤ x}

lemma le_iff_down {x y : TensorClass K S} :
    x ≤ y ↔ ∀ {Y : Type} [Finite Y] (M : Layout S Y), down M x ⊆ down M y := by
  constructor
  · intro h _ _ M u hu
    exact le_trans (show tensorClass (Raw.of M u).obj ≤ x from hu) h
  · intro h
    obtain ⟨x,rfl⟩ := tensorClass_onto x
    obtain ⟨r,rfl⟩ := x.exists_rep
    exact h r.lay (show r.val ∈ down r.lay (tensorClass r.obj) from le_refl (tensorClass r.obj))

lemma ext_down {x y : TensorClass K S} (h : ∀ {Y : Type} [Finite Y] (M : Layout S Y),
    down M x = down M y) : x = y :=
  le_antisymm (le_iff_down.mpr fun M => (h M).subset) (le_iff_down.mpr fun M => (h M).symm.subset)

lemma down_zero [Finite Y] (M : Layout S Y) : down M 0 = (0 : Set (Y → K)) := by
  ext u
  change tensorClass (Raw.of M u).obj ≤ 0 ↔ u = 0
  have z (x : TensorClass K S) : x ≤ 0 ↔ x = 0 := ⟨fun h => le_antisymm h (nonneg _),le_of_eq⟩
  rw [z,tensorClass_eq_zero,Raw.obj_zero]

variable [Finite S] [Nonempty S]

lemma down_reads [Fintype J] [Finite X] (L : Layout S X)
    (t : J → X → K) (h : ∀ s, Reads L t s) [Finite Y] (M : Layout S Y) :
    down M (tensorClass (Raw.of L (∑ j, t j)).obj) =
      ∑ j, down M (tensorClass (Raw.of L (t j)).obj) := by
  ext u
  rw [Set.mem_fintype_sum]
  simp only [down, Set.mem_ofPred_eq, tensorClass_le, Obj.res_obj, exists_prop]
  exact reads_res t h _

lemma exists_add (x y : TensorClass K S) :
    ∃ z, ∀ {Y : Type} [Finite Y] (M : Layout S Y), down M z = down M x + down M y := by
  obtain ⟨X,_,L,t,h,ht⟩ := (readingRules K S).exists_rep (cond · x y)
  exact ⟨tensorClass (Raw.of L (∑ j, t j)).obj, fun M => by
    rw [down_reads L t h M,Fintype.sum_bool,ht,ht]; rfl⟩

scoped instance : Add (TensorClass K S) := ⟨fun x y => (exists_add x y).choose⟩

lemma down_add [Finite Y] (M : Layout S Y) (x y : TensorClass K S) :
    down M (x+y) = down M x + down M y := (exists_add x y).choose_spec _

scoped instance : AddCommMonoid (TensorClass K S) where
  add_assoc _ _ _ := ext_down fun _ => by simp [down_add, add_assoc]
  add_comm _ _ := ext_down fun _ => by simp [down_add, add_comm]
  add_zero _ := ext_down fun _ => by simp [down_add, down_zero]
  zero_add _ := ext_down fun _ => by simp [down_add, down_zero]
  nsmul := nsmulRec

scoped instance : IsOrderedAddMonoid (TensorClass K S) where
  add_le_add_left x y h z := le_iff_down.mpr fun M => by
    rw [down_add,down_add]
    exact Set.add_subset_add (le_iff_down.mp h M) Set.Subset.rfl

lemma down_sum [Finite Y] (M : Layout S Y) [Fintype J] (f : J → TensorClass K S) :
    down M (∑ j, f j) = ∑ j, down M (f j) :=
  map_sum (⟨⟨down M,down_zero M⟩,down_add M⟩ : TensorClass K S →+ _) ..

lemma direct [Fintype J] [Finite X] (L : Layout S X)
    (t : J → X → K) (h : ∀ s, Reads L t s) :
    tensorClass (Raw.of L (∑ j, t j)).obj = ∑ j, tensorClass (Raw.of L (t j)).obj :=
  ext_down fun _ => by rw [down_sum, down_reads L t h]

private lemma distribute (x : TensorClass K S) [Fintype J] (f : J → TensorClass K S) :
    x * (∑ j, f j) = ∑ j, x * f j := by
  obtain ⟨x,rfl⟩ := tensorClass_onto x
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨X,_,L,t,h,ht⟩ := (readingRules K S).exists_rep f
  simp only [← ht, ← tensorClass_mul]
  rw [← direct L t h,← tensorClass_mul]
  change tensorClass (Raw.of (r.lay.prod L) (tmul r.val (∑ j, t j))).obj =
    ∑ j, tensorClass (Raw.of (r.lay.prod L) (tmul r.val (t j))).obj
  rw [show tmul r.val (∑ j, t j) = ∑ j, tmul r.val (t j) by funext; simp [Finset.mul_sum]]
  apply direct
  intro s i j x y hx hy e
  exact h s i j x.2 y.2 (right_ne_zero_of_mul hx) (right_ne_zero_of_mul hy) e.2

lemma distrib (x y z : TensorClass K S) :
    x * (y+z) = x*y + x*z := by
  simpa using distribute x (cond · y z)

scoped instance : CommSemiring (TensorClass K S) where
  left_distrib := distrib
  right_distrib x y z := by rw [mul_comm, distrib, mul_comm z x, mul_comm z y]

end TensorClass

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end

end

/-!
# Spectral points and the semiring
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor Schanuel TensorPrice

variable {K S I X : Type} [Field K]

/-- Expanding shared labels in coordinates. -/
lemma shared_expansion (I X : Type) [Finite I] [Nonempty I] [Fintype X] [DecidableEq (I → X)] :
    shared I X K = ∑ x, (fun y => if y = (fun _ => x) then 1 else 0) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite (I → X)
  funext y
  simpa using Layout.sum_shared_mul (fun z => if y = z then (1 : K) else 0)

namespace TensorClass

lemma pure_iff [Finite X] (L : Layout S X) (t : X → K) :
    L.Pure t ↔ tensorClass (Raw.of L t).obj ≤ 1 := by
  rw [← tensorClass_one, tensorClass_le,← Raw.one_obj]
  exact ⟨Obj.Res.pure (r := Raw.of L t) one_ne_zero, fun h =>
    Layout.Pure.res (Layout.pure_const _ _) (Obj.res_obj.mp h)⟩

lemma one_le {x : Obj K S} (h : x ≠ 0) : 1 ≤ tensorClass x :=
  tensorClass_le.mpr (.one h)

lemma pure_tensorClass [Finite X] (L : Layout S X) (t : X → K) (ht : L.Pure t) (hne : t ≠ 0) :
    tensorClass (Raw.of L t).obj = 1 :=
  le_antisymm ((pure_iff ..).mp ht) (one_le (Raw.obj_ne.mpr hne))

variable [Finite S] [Nonempty S]

/-- Shared on all sites = direct sum of units.
Compare Tensor/Flat/Profile's block price. -/
lemma diag (K S X : Type) [Field K] [Finite S] [Nonempty S] [Fintype X] :
    tensorClass (Raw.label K id X).obj = (Fintype.card X : TensorClass K S) := by
  classical
  let t (x : X) (y : S → X) : K := if y = fun _ => x then 1 else 0
  have hr (s : S) : Reads (cart _) t s := by
    intro i j x y hx hy e
    simp [t] at hx hy
    subst x; subst y
    exact e s rfl
  have ht (x) : tensorClass (Raw.of (cart _) (t x)).obj = (1 : TensorClass K S) := by
    apply pure_tensorClass
    · exact Layout.pure_eq (Layout.local_id _) (Layout.local_const _ _ _)
    · intro e
      simpa [t] using congrFun e (fun _ => x)
  change tensorClass (Raw.of (cart _) (shared S X K)).obj = _
  rw [show shared S X K = ∑ x, t x from shared_expansion ..,direct _ _ hr]
  simp [ht]

lemma diag_fin (n : ℕ) :
    tensorClass (Raw.label K id (Fin n)).obj = (n : TensorClass K S) := by
  rw [diag,Fintype.card_fin]

theorem ops : TensorClassOps K S where
  zero := tensorClass_zero
  one := tensorClass_one
  mul := tensorClass_mul
  direct := direct
  diag X _ := diag K S X
  copies x n := by rw [tensorClass_mul,diag_fin,nsmul_eq_mul]

end TensorClass

open scoped NNReal

theorem point_iff [Finite S] [Nonempty S] [CommSemiring (TensorClass K S)] (ops : TensorClassOps K S)
    (f : Obj K S → ℝ) :
    IsPoint f ↔ ∃ g : TensorClass K S →+* ℝ≥0,
      (∀ x, f x = g (tensorClass x)) ∧
      ∀ x y : Obj K S, x.Res y → g (tensorClass y) ≤ g (tensorClass x) := by
  refine ⟨fun hf => ?_, fun ⟨g, hg, hres⟩ => by
    constructor <;> simp +contextual [hg, ops.zero, ops.one, ops.mul, ops.direct, hres]⟩
  refine ⟨{ toFun := Quotient.lift (fun x => (⟨f x, hf.nonneg x⟩ : ℝ≥0))
              fun x y h => Subtype.ext ((hf.res h.2).antisymm (hf.res h.1))
            map_one' := ops.one ▸ Subtype.ext hf.one
            map_zero' := ops.zero ▸ Subtype.ext hf.zero
            map_mul' a b := Quotient.inductionOn₂ a b fun x y =>
              ops.mul x y ▸ Subtype.ext (hf.mul x y)
            map_add' a b := ?_ }, fun _ => rfl, fun _ _ e => hf.res e⟩
  obtain ⟨X, _, L, t, hr, ht⟩ := (readingRules K S).exists_rep (cond · a b)
  obtain ⟨rfl, rfl⟩ : _ = a ∧ _ = b := ⟨ht true, ht false⟩
  rw [← (ops.direct L t hr).trans (Fintype.sum_bool _)]
  exact Subtype.ext ((hf.direct L t hr).trans (Fintype.sum_bool _))

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end

end

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Rank

/-!
# Bounding by rank

Uses `Raw.format` of the tensor price shared-label calculus.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor Schanuel TensorPrice

variable {K S J X : Type} [Field K]

open TensorClass

namespace Point

variable (φ : Point K S)

lemma res {x y} (h : x.Res y) : φ y ≤ φ x := φ.2.res h

def toMonoid : Obj K S →*₀ ℝ where
  toFun := φ
  map_mul' := φ.2.mul
  map_zero' := φ.2.zero
  map_one' := φ.2.one

lemma mul (x y) : φ (x*y) = φ x * φ y := φ.2.mul x y

lemma pow (x) (n : ℕ) : φ (x^n) = φ x ^ n := map_pow φ.toMonoid x n

lemma nonneg (x) : 0 ≤ φ x := φ.2.nonneg x

lemma one_le {x} (h : x ≠ 0) : 1 ≤ φ x := by rw [← φ.2.one]; exact φ.res (.one h)

lemma pos {x} (h : x ≠ 0) : 0 < φ x := lt_of_lt_of_le zero_lt_one (φ.one_le h)

variable [Finite S] [Nonempty S]

lemma exists_value : ∃ f : TensorClass K S →+* ℝ, (∀ x, f (tensorClass x) = φ x) := by
  obtain ⟨g,h,_⟩ := (point_iff TensorClass.ops _).mp φ.2
  exact ⟨NNReal.toRealHom.comp g, fun x => (h x).symm⟩

def value : TensorClass K S →+* ℝ := φ.exists_value.choose

lemma value_tensorClass (x) : φ.value (tensorClass x) = φ x := φ.exists_value.choose_spec _

lemma monotone : Monotone φ.value := by
  intro x y
  obtain ⟨x,rfl⟩ := tensorClass_onto x
  obtain ⟨y,rfl⟩ := tensorClass_onto y
  rw [value_tensorClass,value_tensorClass,tensorClass_le]
  exact φ.res

lemma diag (X : Type) [Fintype X] :
    φ (Raw.label K id X).obj = Fintype.card X := by
  rw [← value_tensorClass,TensorClass.diag,map_natCast]

lemma bit : φ (coin K S) = 2 := by
  rw [coin, φ.diag]; norm_num

end Point

variable [Finite S] [Nonempty S]

lemma tensorClass_le_sum [Finite X] (L : Layout S X) (t : X → K) [Fintype J] (x : J → TensorClass K S) :
    tensorClass (Raw.of L t).obj ≤ ∑ j, x j ↔
      ∃ u : J → X → K, t = ∑ j, u j ∧ ∀ j, tensorClass (Raw.of L (u j)).obj ≤ x j := by
  open scoped Pointwise in
    change t ∈ down L (∑ j, x j) ↔ _
  rw [down_sum, Set.mem_fintype_sum]
  exact exists_congr fun u => by rw [exists_prop, and_comm, eq_comm]; rfl

lemma tensorClass_le_card {x : TensorClass K S} (m n : ℕ) (h : m ≤ n) (hx : x ≤ m) : x ≤ n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.cast_add]
  exact le_trans hx (le_add_of_nonneg_right (TensorClass.nonneg _))

lemma exists_nat_bound (x : TensorClass K S) : ∃ n : ℕ, x ≤ n := by
  obtain ⟨x,rfl⟩ := tensorClass_onto x
  obtain ⟨r,rfl⟩ := x.exists_rep
  by_cases z : r.obj = 0
  · exact ⟨0, by rw [z, tensorClass_zero,Nat.cast_zero]⟩
  let := Fintype.ofFinite r.X
  have : Nonempty r.X := (Raw.exists_ne z).nonempty
  refine ⟨Fintype.card r.X, ?_⟩
  rw [← diag,tensorClass_le]
  exact r.format id (by simp)

lemma rank_iff (x : Obj K S) (n : ℕ) : tensorRank x ≤ n ↔ tensorClass x ≤ n := by
  simp only [tensorRank,← tensorClass_le,diag_fin]
  have ne : {n : ℕ | tensorClass x ≤ n}.Nonempty := exists_nat_bound (tensorClass x)
  exact ⟨fun h => tensorClass_le_card _ _ h (Nat.sInf_mem ne), fun h => Nat.sInf_le h⟩

lemma Point.le_rank (φ : Point K S) (x) : φ x ≤ tensorRank x := by
  simpa only [Point.value_tensorClass,map_natCast] using φ.monotone ((rank_iff x _).mp le_rfl)

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end

end

/-!
# Unbounded precision receipts

Away from number fields, the transaction argument gives
ordinary asymptotic comparison; indeed can descend this through
any field extension.

We keep the unbounded precision all the way through
TensorPrice/Mask's descent argument. Adapted from that file.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

open TensorClass Filter
open scoped Pointwise

variable {K F S : Type} [Field K] [Field F]

lemma res_scalar {X : Type} [Finite X] (L : Layout S X) (t : X → K) (c : K) :
    (Raw.of L t).obj.Res (Raw.of L (c • t)).obj := by
  apply Obj.res_obj.mpr
  change L.Res t L (c • t)
  rw [show c • t = t * (fun _ => c) by funext; simp [mul_comm]]
  exact Layout.res_mul _ (L.pure_const _)

namespace PowerComparison

-- Also compare duality argument in Tensor/Dual/Symmetric
lemma span {X I : Type} [Fintype X] [Fintype I] (w : I → X → K) (t : X → K)
    (h : ∀ f : X → K, (∀ i, ∑ x, f x * w i x = 0) → ∑ x, f x * t x = 0) :
    ∃ c : I → K, ∑ i, c i • w i = t := by
  apply (Submodule.mem_span_range_iff_exists_fun K).mp
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ..).mp
  intro φ hφ
  have e (u : X → K) : φ u = ∑ x, φ (Pi.single x 1) * u x := by
    conv_lhs => rw [show u = ∑ x, u x • Pi.single x 1 by ext; simp [Pi.single_apply]]
    simp [mul_comm]
  rw [e]
  refine h _ (fun i => ?_)
  rw [← e]
  exact (Submodule.mem_dualAnnihilator φ).mp hφ _ (Submodule.subset_span (Set.mem_range_self i))

variable [Finite S] [Nonempty S] (σ : K →+* F) (nf : ¬ NumberField F)
include nf

lemma ticket {B : Set (Obj F S)}
    {c b : ℝ} {x y : Obj K S}
    (t : DualBound B c b (Obj.base σ x))
    (g : B ⊆ Obj.base σ '' {z | y.Res z}) :
    ∃ m : ℕ, (m : ℝ) ≤ 2 ^ b ∧ tensorClass x ≤ m * tensorClass y := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  obtain ⟨W,n,m,h⟩ := t _ r.lay (fun i => σ (r.val i)) rfl
  have lift (w : W) : ∃ u : r.X → K, y.Res (Raw.of r.lay u).obj ∧ ∀ i, σ (u i) = w.val i := by
    obtain ⟨z,hz,e⟩ := g (m _ w.2)
    obtain ⟨u,rfl,k⟩ := Raw.unbase σ _ _ z e.symm
    exact ⟨_,hz,k⟩
  choose u hu e using lift
  obtain ⟨d,hd⟩ := span u r.val (by
    intro f k
    apply σ.injective
    rw [map_zero,map_sum]
    simp_rw [map_mul]
    refine h (fun i => σ (f i)) (fun _ g => (nf g).elim) (fun w hw => ?_)
    simpa [map_sum,e] using congrArg σ (k ⟨w,hw⟩))
  refine ⟨W.card,n,?_⟩
  have hx : tensorClass r.obj ≤ ∑ _w : W, tensorClass y :=
    (tensorClass_le_sum r.lay r.val _).mpr ⟨_,hd.symm,fun w =>
      tensorClass_le.mpr ((hu w).trans (res_scalar _ _ _))⟩
  simpa [nsmul_eq_mul] using hx

lemma powers {x y : Obj K S} (hy : y ≠ 0)
    (h : AsymptoticOrder {Obj.base σ x} {Obj.base σ y})
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, (m : ℝ) ≤ (2 ^ ε) ^ n ∧ (tensorClass x)^n ≤ m * (tensorClass y)^n := by
  rw [← show (Obj.base σ) '' {y} = _ from Set.image_singleton] at h
  obtain ⟨D,_,g,t⟩ := (h.buy (Set.mem_singleton _)).mask
    ((Live.singleton hy).base σ) (receives_base σ) 1 one_pos ε he
  filter_upwards [t] with n tn
  rw [one_mul,zero_add,← map_pow] at tn
  rw [← tensorClass_pow,← tensorClass_pow,← Real.rpow_mul_natCast (by positivity)]
  apply ticket σ nf tn
  refine (words_base σ g _).trans (Set.image_mono ?_)
  intro z hz
  obtain ⟨w,hw,hz⟩ := goods_of_word hz
  rw [Set.singleton_pow,Set.mem_singleton_iff] at hw
  exact hw ▸ hz

lemma compare (φ : Point K S) {x y : Obj K S} (hy : y ≠ 0)
    (h : AsymptoticOrder {Obj.base σ x} {Obj.base σ y}) :
    φ x ≤ φ y := by
  have le (ε : ℝ) (he : 0 < ε) : φ x ≤ 2 ^ ε * φ y := by
    obtain ⟨n,hn,m,hm,g⟩ := ((eventually_gt_atTop 0).and (powers σ nf hy h ε he)).exists
    apply le_of_pow_le_pow_left₀ hn.ne' (mul_nonneg (by positivity) (φ.nonneg _))
    rw [mul_pow]
    have k := φ.monotone g
    rw [map_pow,map_mul,map_natCast,map_pow,Point.value_tensorClass,Point.value_tensorClass] at k
    exact k.trans (mul_le_mul_of_nonneg_right hm (pow_nonneg (φ.nonneg _) _))
  have cont : Continuous (fun ε : ℝ => (2:ℝ) ^ ε * φ y) := by fun_prop (disch := norm_num)
  simpa using ge_of_tendsto (cont.tendsto' (0:ℝ) _ rfl |>.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))) (eventually_nhdsWithin_of_forall le)

end PowerComparison

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
