module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Momentum
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Topology.Compactness.Compact

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Raw

/-!
# Passing from a spectral ring to a virtual spectral algebra

For the transfer argument, we'll obtain spectra initially on a ring. Their zero kernel
(the ideal of elements with empty last spectrum) need not be trivial. This file isolates
the quotient step. We'll apply it once, directly on a ring of suitable *sequences* of signals;
thus we don't have to form an explicit quotient at each ultraproduct index.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer

open Set
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {R k L B : Type} [CommRing R] [Field k] {π : R →+* k} {m : ℕ}

/-- Common spectral structure in the compactness argument, both before and after passage to
the limit. -/
structure Spectra (π : R →+* k) (L : Type) (m : ℕ) (B : Type) [CommRing B] where
  label : (L → R) →+* B
  spec : ℕ → B → Set Momentum
  spec_bot (x : B) : spec 0 x = ∅
  spec_mono {i j : ℕ} (h : i ≤ j) {x : B} : spec i x ⊆ spec j x
  spec_subset_last (i : ℕ) {x : B} : spec i x ⊆ spec m x
  spec_one_subset : spec m 1 ⊆ {0}
  spec_add (i : ℕ) (x y : B) : spec i (x + y) ⊆ spec i x ∪ spec i y
  spec_scalar (i : ℕ) (c : R) (x : B) : spec i (label (fun _ => c) * x) ⊆ spec i x
  spec_kernel {f : L → R} (h : π ∘ f = 0) : spec m (label f) = ∅

namespace Spectra

variable [CommRing B] (s : Spectra π L m B)

lemma spec_zero (i : ℕ) : s.spec i 0 = ∅ := by
  apply subset_empty_iff.mp
  rw [← map_zero s.label]
  exact (s.spec_subset_last i).trans (s.spec_kernel (by ext; simp)).subset

lemma spec_neg (i : ℕ) (x : B) : s.spec i (-x) = s.spec i x := by
  have h (x : B) : s.spec i (-x) ⊆ s.spec i x := by
    have hy : (fun _ : L => (-1 : R)) = -(1 : L → R) := rfl
    simpa only [hy, map_neg, map_one, neg_mul, one_mul] using s.spec_scalar i (-1) x
  exact (h x).antisymm (by simpa only [neg_neg] using h (-x))

lemma spec_sub (i : ℕ) (x y : B) : s.spec i (x - y) ⊆ s.spec i x ∪ s.spec i y := by
  simpa only [sub_eq_add_neg, s.spec_neg] using s.spec_add i x (-y)

lemma spec_sum {ι : Type} (i : ℕ) (t : Finset ι) (f : ι → B)
    {P : Momentum} (h : P ∈ s.spec i (∑ j ∈ t, f j)) : ∃ j ∈ t, P ∈ s.spec i (f j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [s.spec_zero] at h
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha] at h
    rcases s.spec_add _ _ _ h with h | h
    · exact ⟨a, Finset.mem_insert_self .., h⟩
    · obtain ⟨j, hj, h⟩ := ih h
      exact ⟨j, Finset.mem_insert_of_mem hj, h⟩

/-- Spectra in disjoint sets: summing cannot cause cancellation. -/
lemma subset_sum_of_disjoint {x y : B}
    (h : Disjoint (s.spec m x) (s.spec m y)) (j : ℕ) :
    s.spec j x ⊆ s.spec j (x + y) := by
  intro P hx
  have hs := s.spec_sub j (x + y) y
  rw [add_sub_cancel_right] at hs
  exact (hs hx).resolve_right fun hy =>
    Set.disjoint_left.mp h (s.spec_subset_last _ hx) (s.spec_subset_last _ hy)

/-- The product axiom of r:axioms (failure direction). -/
def Product : Prop :=
  ∀ (i : ℕ) (x y : B) (P : Momentum), P ∈ s.spec i (x * y) →
    ∃ (X Y : Momentum) (a b : ℕ),
      X.SumsTo Y P ∧ X ∈ s.spec (a + 1) x ∧ Y ∈ s.spec (b + 1) y ∧
      a < i ∧ b < i ∧ (X ≠ 0 ∨ Y ≠ 0 → a + b < i)

/-- Components across a cut. We require an additive, scalar-closed relation giving a splitting
of each ring element; we will get actual linear operators after quotienting. -/
structure Split (u : Plane) (b : ℝ) where
  rel : B → B → Prop
  add {x y x' y' : B} : rel x y → rel x' y' → rel (x + x') (y + y')
  scalar (c : R) {x y : B} :
    rel x y → rel (s.label (fun _ => c) * x) (s.label (fun _ => c) * y)
  total (x : B) : ∃ y z, rel y z ∧ y + z = x
  fst (i : ℕ) {x y : B} : rel x y →
    s.spec i x ⊆ s.spec i (x + y) ∩ {P | P.coord u ≤ b}
  snd (i : ℕ) {x y : B} : rel x y →
    s.spec i y ⊆ s.spec i (x + y) ∩ {P | (b : EReal) ≤ P.coord u}

variable {s} {u : Plane} {b : ℝ}

lemma Split.sub (d : s.Split u b) {x y x' y' : B}
    (h : d.rel x y) (h' : d.rel x' y') : d.rel (x - x') (y - y') := by
  have he : (fun _ : L => (-1 : R)) = -(1 : L → R) := rfl
  simpa only [sub_eq_add_neg, he, map_neg, map_one, neg_mul, one_mul]
    using! d.add h (d.scalar (-1) h')

def Split.reverse (d : s.Split (-u) (-b)) : s.Split u b where
  rel x y := d.rel y x
  add h h' := d.add h h'
  scalar c _ _ h := d.scalar c h
  total x := by
    obtain ⟨y, z, h, e⟩ := d.total x
    exact ⟨z, y, h, (add_comm z y).trans e⟩
  fst i x y h := by
    rw [add_comm]
    simpa [Momentum.coord_neg] using! d.snd i h
  snd i x y h := by
    rw [add_comm]
    simpa [Momentum.coord_neg] using! d.fst i h

/-! ### Passing to the quotient

The product rule ensures we have a null ideal. We then get a label map from
`L → k` on the quotient, endowing it with a `k`-algebra structure. Spectra descend
using the addition rule. Any splitting descends too: the total additive relation
becomes single-valued on the quotient because a null input has null components
(by the subset hypotheses); the relation thus supplies linear maps. For most of
the argument we just assume a ring surjection with the given kernel.
-/

def nullIdeal (h : s.Product) : Ideal B where
  carrier := {x | s.spec m x = ∅}
  add_mem' {a b} ha hb := by
    refine subset_empty_iff.mp ((s.spec_add m a b).trans ?_)
    change s.spec m a = ∅ at ha
    change s.spec m b = ∅ at hb
    rw [ha, hb, union_empty]
  zero_mem' := s.spec_zero _
  smul_mem' c x hx := by
    apply subset_empty_iff.mp
    intro P hP
    obtain ⟨_, _, _, _, _, _, hy, _⟩ := h m c x P hP
    exact ((show s.spec m x = ∅ from hx).subset (s.spec_subset_last _ hy)).elim

variable {Q : Type} [CommRing Q] {q : B →+* Q}
  (surj : Function.Surjective q) (kernel : ∀ x, q x = 0 ↔ s.spec m x = ∅)

include kernel in
private lemma quotient_label (hπ : Function.Surjective π) :
    ∃ φ : (L → k) →+* Q, ∀ f, φ (π ∘ f) = q (s.label f) := by
  let r : (L → R) →+* (L → k) := RingHom.pi fun i => π.comp (Pi.evalRingHom _ i)
  have hr : Function.Surjective r := by
    intro f
    choose g hg using fun i => hπ (f i)
    exact ⟨g, funext hg⟩
  have hk : RingHom.ker r ≤ RingHom.ker (q.comp s.label) := by
    intro f hf
    rw [RingHom.mem_ker] at hf ⊢
    exact (kernel _).mpr (s.spec_kernel hf)
  exact ⟨r.liftOfSurjective hr ⟨_, hk⟩, r.liftOfSurjective_comp_apply hr ⟨_, hk⟩⟩

include surj kernel

private lemma quotient_spec :
    ∃ F : ℕ → Q → Set Momentum, ∀ i x, F i (q x) = s.spec i x := by
  have sub i x y (h : q x = q y) : s.spec i x ⊆ s.spec i y := by
    have h0 := subset_empty_iff.mp ((s.spec_subset_last i).trans
      ((kernel (x - y)).mp (by simp [h])).subset)
    simpa only [h0, sub_add_cancel, empty_union] using s.spec_add i (x - y) y
  obtain ⟨r, hr⟩ := surj.hasRightInverse
  exact ⟨fun i x => s.spec i (r x), fun i x =>
    (sub i _ _ (hr _)).antisymm (sub i _ _ (hr _).symm)⟩

omit surj in
private lemma split_unique (d : s.Split u b) {x y x' y' : B}
    (a : d.rel x y) (a' : d.rel x' y') (h : q (x + y) = q (x' + y')) :
    q x = q x' ∧ q y = q y' := by
  have he : s.spec m ((x - x') + (y - y')) = ∅ :=
    (kernel _).mp (by rw [sub_add_sub_comm, map_sub, h, sub_self])
  have hr := d.sub a a'
  rw [← sub_eq_zero, ← map_sub, kernel, ← sub_eq_zero (a := q y), ← map_sub, kernel]
  exact ⟨subset_empty_iff.mp (fun _ hx => he.subset (d.fst _ hr hx).1),
    subset_empty_iff.mp (fun _ hx => he.subset (d.snd _ hr hx).1)⟩

private lemma quotient_split (hπ : Function.Surjective π) (d : s.Split u b)
    [Algebra k Q] (action : ∀ c x, q (s.label (fun _ => c) * x) = π c • q x)
    {F : ℕ → Q → Set Momentum} (spec : ∀ i x, F i (q x) = s.spec i x) :
    ∃ L R : Q →ₗ[k] Q,
      (∀ x, L x + R x = x) ∧
      (∀ i x, F i (L x) ⊆ F i x ∩ {P | P.coord u ≤ b}) ∧
      (∀ i x, F i (R x) ⊆ F i x ∩ {P | (b : EReal) ≤ P.coord u}) := by
  have aux (z : Q) : ∃ x y, d.rel x y ∧ q (x + y) = z := by
    obtain ⟨t, rfl⟩ := surj z
    obtain ⟨x, y, a, rfl⟩ := d.total t
    exact ⟨x, y, a, rfl⟩
  choose x y hxy hadd using aux
  have add z z' : q (x (z + z')) = q (x z) + q (x z') ∧ q (y (z + z')) = q (y z) + q (y z') := by
    rw [← map_add, ← map_add]
    apply split_unique kernel d (hxy _) (d.add (hxy z) (hxy z'))
    rw [hadd, add_add_add_comm, map_add, hadd, hadd]
  have smul (c : k) z : q (x (c • z)) = c • q (x z) ∧ q (y (c • z)) = c • q (y z) := by
    obtain ⟨a, rfl⟩ := hπ c
    rw [← action, ← action]
    apply split_unique kernel d (hxy _) (d.scalar a (hxy z))
    rw [hadd, ← mul_add, action, hadd]
  refine ⟨{ toFun := fun z => q (x z)
            map_add' := fun z z' => (add z z').1
            map_smul' := fun c z => (smul c z).1 },
          { toFun := fun z => q (y z)
            map_add' := fun z z' => (add z z').2
            map_smul' := fun c z => (smul c z).2 }, ?_, ?_, ?_⟩
  · exact fun z => (map_add q _ _).symm.trans (hadd z)
  · intro i z
    simpa only [← spec, hadd] using! d.fst i (hxy z)
  · intro i z
    simpa only [← spec, hadd] using! d.snd i (hxy z)

private lemma descent (hπ : Function.Surjective π)
    (closed : ∀ i x, IsClosed (s.spec i x)) (prod : s.Product)
    (split : ∀ u b, Nonempty (s.Split u b)) :
    ∃ (A : SpectralAlgebra k m) (φ : (L → k) →ₐ[k] A),
      ∀ i f, A.spec i (φ (π ∘ f)) = s.spec i (s.label f) := by
  obtain ⟨φ, hφ⟩ := quotient_label kernel hπ
  obtain ⟨F, hF⟩ := quotient_spec surj kernel
  let : Algebra k Q := (φ.comp (Pi.constRingHom L k)).toAlgebra
  let ψ : (L → k) →ₐ[k] Q := { φ with commutes' := fun _ => rfl }
  have action (c : R) (x : B) : q (s.label (fun _ => c) * x) = π c • q x := by
    rw [map_mul, ← hφ, Algebra.smul_def]
    rfl
  refine ⟨{ carrier := Q
            spec := F
            isClosed_spec := ?_
            spec_bot := ?_
            spec_mono := ?_
            spec_subset_last := ?_
            spec_last_eq_empty := ?_
            spec_one_subset := ?_
            spec_add := ?_
            spec_smul_subset := ?_
            product := ?_
            split := fun u b => quotient_split surj kernel hπ (split u b).some action hF },
          ψ, fun i f => (congrArg (F i) (hφ f)).trans (hF _ _)⟩
  · intro i x
    obtain ⟨y, rfl⟩ := surj x
    simpa only [hF] using closed i y
  · intro x
    obtain ⟨y, rfl⟩ := surj x
    rw [hF, s.spec_bot]
  · intro i j h x
    obtain ⟨y, rfl⟩ := surj x
    rw [hF, hF]
    exact s.spec_mono h
  · intro i x
    obtain ⟨y, rfl⟩ := surj x
    rw [hF, hF]
    exact s.spec_subset_last _
  · intro x
    obtain ⟨y, rfl⟩ := surj x
    rw [hF, kernel]
  · rw [← map_one q, hF]
    exact s.spec_one_subset
  · intro i x y
    obtain ⟨_, rfl⟩ := surj x
    obtain ⟨_, rfl⟩ := surj y
    rw [← map_add, hF, hF, hF]
    exact s.spec_add ..
  · intro i c x
    obtain ⟨_, rfl⟩ := hπ c
    obtain ⟨_, rfl⟩ := surj x
    rw [← action, hF, hF]
    exact s.spec_scalar ..
  · intro i x y P
    obtain ⟨a, rfl⟩ := surj x
    obtain ⟨b, rfl⟩ := surj y
    simpa only [← map_mul, hF] using prod i a b P

omit surj kernel

/-- Descend to the quotient by the ideal of empty last spectrum. Label spectra pass through
the construction unchanged. -/
theorem descend (hπ : Function.Surjective π)
    (closed : ∀ i x, IsClosed (s.spec i x)) (prod : s.Product)
    (split : ∀ u b, 0 ≤ b → Nonempty (s.Split u b)) :
    ∃ (A : SpectralAlgebra k m) (φ : (L → k) →ₐ[k] A),
      ∀ i f, A.spec i (φ (π ∘ f)) = s.spec i (s.label f) := by
  refine descent (q := Ideal.Quotient.mk (nullIdeal prod)) Ideal.Quotient.mk_surjective
    (fun _ => Ideal.Quotient.eq_zero_iff_mem) hπ closed prod ?_
  intro u b
  rcases le_total 0 b with hb | hb
  · exact split u b hb
  · exact (split (-u) (-b) (neg_nonneg.mpr hb)).map Split.reverse

end Spectra

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
end

end

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Ulim

/-!
# Ultralimits of sets via ultralimits of witnesses
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
open Filter Topology Set

variable {I X : Type} [TopologicalSpace X]

/-- Ultrafilter limit of sets. Equivalently, every neighborhood of `x` meets almost all
of the sets. We formulate it as: given any large set of indices and neighborhood,
some index therein works. -/
def ulim (U : Ultrafilter I) (S : I → Set X) : Set X :=
  {x | ∃ᶠ p in (U : Filter I) ×ˢ 𝓝 x, p.2 ∈ S p.1}

namespace ulim

variable {U : Ultrafilter I} {S : I → Set X} {x : X}

lemma isClosed (U : Ultrafilter I) (S : I → Set X) : IsClosed (ulim U S) := by
  refine isClosed_iff_frequently.mpr ?_
  intro x hx h
  obtain ⟨D, hD, V, hV, h⟩ := mem_prod_iff.mp h
  obtain ⟨y, hy, hyV⟩ := (hx.and_eventually (eventually_eventually_nhds.mpr hV)).exists
  exact hy (mem_prod_iff.mpr ⟨D, hD, V, hyV, h⟩)

lemma of_witness {J : Type} {V : Filter J} [NeBot V] {i : J → I} {y : J → X}
    (hi : Tendsto i V U) (hy : Tendsto y V (𝓝 x))
    (h : ∀ᶠ j in V, y j ∈ S (i j)) : x ∈ ulim U S := by
  intro bad
  exact h.frequently ((hi.prodMk hy).eventually bad)

/-- To reason about a specified point of the limiting set, one may refine the index
so it becomes the limit of a net of witnesses. -/
lemma witness (hx : x ∈ ulim U S) :
    ∃ (J : Type) (V : Ultrafilter J) (i : J → I) (y : J → X),
      Tendsto i V U ∧ Tendsto y V (𝓝 x) ∧ ∀ᶠ j in V, y j ∈ S (i j) := by
  have := frequently_iff_neBot.mp hx
  obtain ⟨h₁, h₂⟩ := le_inf_iff.mp (@Ultrafilter.of_le _ _ this)
  exact ⟨_, _, _, _, tendsto_fst.mono_left h₁, tendsto_snd.mono_left h₁,
    le_principal_iff.mp h₂⟩

lemma mono {T : I → Set X} (h : ∀ᶠ i in U, S i ⊆ T i) :
    ulim U S ⊆ ulim U T := by
  intro x hx
  obtain ⟨J, V, i, y, hi, hy, he⟩ := witness hx
  exact of_witness hi hy ((hi.eventually h).mp (he.mono fun _ hmem hsub => hsub hmem))

lemma union (U : Ultrafilter I) (S T : I → Set X) :
    ulim U (fun i => S i ∪ T i) = ulim U S ∪ ulim U T :=
  Set.ext fun _ => frequently_or_distrib

lemma subset_closed {C : Set X} (hc : IsClosed C) (h : ∀ᶠ i in U, S i ⊆ C) :
    ulim U S ⊆ C := by
  intro x hx
  obtain ⟨J, V, i, y, hi, hy, he⟩ := witness hx
  apply hc.mem_of_tendsto hy
  filter_upwards [hi.eventually h, he] with j hj hj' using hj hj'

lemma empty (h : ∀ᶠ i in U, S i = ∅) : ulim U S = ∅ :=
  subset_empty_iff.mp (subset_closed isClosed_empty (h.mono fun _ hi => hi.subset))

end ulim

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
end

end

/-!
# Compactness argument for transfer from virtual spectral algebras

If the requested tag in Theorem r:interface can't be certified, after *any* inexpensive
program there is a failure. We will realize finite stages of an algebra by such programs,
then obtain a genuine virtual spectral algebra with a failing tag as their limit.

This file proves the passage to the limit. It is independent of programs, prices and tags
on Bose systems. It's a variant of §"A limiting algebra of counterexamples" in which
we develop finite pools of elements stage by stage, rather than working with term syntax.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer

open Set Filter Topology
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {R k L : Type} [CommRing R] [Field k] {π : R →+* k} {m : ℕ}

/-- Which failure to arrange, subject to which closed constraints. -/
structure Problem (R L : Type) where
  D : Set Momentum
  closed : IsClosed D
  z : L → R
  n : ℕ
  /-- Constraint on `Q` in the spectrum (at given label and tag), as a function of the
  momentum `P` of the failure. -/
  constraint : (L → R) → ℕ → Momentum → Momentum → Prop
  closed_constraint (f : L → R) (i : ℕ) :
    IsClosed {p : Momentum × Momentum | constraint f i p.1 p.2}

/-- A cut with positive threshold. -/
structure Cut where
  u : Plane
  b : ℝ
  pos : 0 < b

/-- Neither point is strictly right of a cut for which the other is strictly left. -/
def Close (C : Finset Cut) (X Y : Momentum) : Prop :=
  ∀ c ∈ C, (X.coord c.u ≤ c.b ∧ Y.coord c.u ≤ c.b) ∨
    (c.b ≤ X.coord c.u ∧ c.b ≤ Y.coord c.u)

/-- A stage of the compactness argument.

For each specified arrangement of cuts, we want spectra and an increasing sequence of
"pools" of elements, eventually containing any given labels. Below a given depth, each pool
must support the following operations:

* Sum, negation, product, giving elements in the next pool.
* For each cut, splitting with spectra confined to the open sides, giving elements in the
  next pool.

We also require the product axiom to hold approximately on these pools.
-/
structure Stage (π : R →+* k) (m : ℕ) (p : Problem R L)
    (d : ℕ) (C : Finset Cut) (F : Finset (L → R)) where
  B : Type
  [ring : CommRing B]
  s : Spectra π L m B
  P : Momentum
  mem : P ∈ p.D
  fail : P ∈ s.spec p.n (s.label p.z)
  respects (f : L → R) (i : ℕ) (Q : Momentum) (h : Q ∈ s.spec i (s.label f)) :
    p.constraint f i P Q
  pool : ℕ → Set B
  mono : Monotone pool
  base (f : L → R) (h : f ∈ F) : s.label f ∈ pool 0
  operations (j : ℕ) (h : j < d) (x : B) (hx : x ∈ pool j) (y : B) (hy : y ∈ pool j) :
    -x ∈ pool (j + 1) ∧ x + y ∈ pool (j + 1) ∧ x * y ∈ pool (j + 1)
  split (j : ℕ) (h : j < d) (x : B) (hx : x ∈ pool j) (c : Cut) (hc : c ∈ C) :
    ∃ y ∈ pool (j + 1), ∃ z ∈ pool (j + 1),
      y + z = x ∧ s.spec m y ⊆ {X | X.coord c.u < c.b} ∧
      s.spec m z ⊆ {X | c.b < X.coord c.u}
  product (j : ℕ) (h : j < d) (x : B) (hx : x ∈ pool j) (y : B) (hy : y ∈ pool j)
      (i : ℕ) (P : Momentum) (hp : P ∈ s.spec i (x * y)) :
    ∃ (X Y X' Y' : Momentum) (a b : ℕ),
      Close C X X' ∧ Close C Y Y' ∧ X'.SumsTo Y' P ∧
      X ∈ s.spec (a + 1) x ∧ Y ∈ s.spec (b + 1) y ∧
      a < i ∧ b < i ∧ (a + b < i ∨ (Close C X 0 ∧ Close C Y 0))

attribute [instance] Stage.ring

/-- A net of stages, growing to cover all finite requirements. -/
structure Net (π : R →+* k) (m : ℕ) (p : Problem R L) where
  I : Type
  U : Ultrafilter I
  d : I → ℕ
  C : I → Finset Cut
  F : I → Finset (L → R)
  large (j : ℕ) : ∀ᶠ i in U, j < d i
  cut (u : Plane) (b : ℝ) (hb : 0 ≤ b) : ∃ c : I → Cut,
    Tendsto (fun i => (c i).b) U (𝓝 b) ∧
    (∀ i, (c i).u = u) ∧ ∀ᶠ i in U, c i ∈ C i
  labels (f : L → R) : ∀ᶠ i in U, f ∈ F i
  st (i : I) : Stage π m p (d i) (C i) (F i)

variable {p : Problem R L}

/-- Increase the thresholds by a positive infinitesimal (so that no finite stage
needs a cut through zero). -/
private lemma exists_net
    (h : ∀ d C F, C.Nonempty → Nonempty (Stage π m p d C F)) : Nonempty (Net π m p) := by
  classical
  let A := Plane × {b : ℝ // 0 ≤ b}
  let I := ℕ × Finset A × Finset (L → R)
  let cut (i : I) (a : A) : Cut :=
    ⟨a.1, a.2 + 1 / (i.1 + 1 : ℝ), add_pos_of_nonneg_of_pos a.2.2 (by positivity)⟩
  let dummy : Cut := ⟨0, 1, one_pos⟩
  let U : Ultrafilter I := Ultrafilter.of atTop
  have big (i : I) : ∀ᶠ j in U, i ≤ j := Ultrafilter.of_le _ (eventually_ge_atTop i)
  have td : Tendsto (fun i : I => i.1) U atTop :=
    tendsto_atTop.2 fun n => (big (n, ∅, ∅)).mono fun _ hi => hi.1
  refine ⟨⟨I, U, Prod.fst, fun i => insert dummy (i.2.1.image (cut i)), fun i => i.2.2,
    fun j => td.eventually (eventually_gt_atTop _), ?_, ?_,
    fun _ => (h _ _ _ (Finset.insert_nonempty ..)).some⟩⟩
  · intro u b hb
    let a : A := (u, ⟨b, hb⟩)
    refine ⟨fun i => cut i a, ?_, fun _ => rfl, ?_⟩
    · simpa only [add_zero] using!
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp td).const_add b
    · filter_upwards [big (0, {a}, ∅)] with i hi
      exact Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (hi.2.1 (Finset.mem_singleton_self a)))
  · intro f
    filter_upwards [big (0, ∅, {f})] with i hi
    exact hi.2.2 (Finset.mem_singleton_self f)

namespace Net

variable (N : Net π m p)

/-- Representative sequences of bounded complexity. -/
def Bounded (x : ∀ i, (N.st i).B) : Prop :=
  ∃ j, ∀ᶠ i in N.U, x i ∈ (N.st i).pool j

lemma bounded_label (f : L → R) : N.Bounded (fun i => (N.st i).s.label f) :=
  ⟨0, (N.labels f).mono fun i hi => (N.st i).base f hi⟩

lemma both {x y : ∀ i, (N.st i).B} (hx : N.Bounded x) (hy : N.Bounded y) :
    ∃ j, ∀ᶠ i in N.U, j < N.d i ∧
      x i ∈ (N.st i).pool j ∧ y i ∈ (N.st i).pool j := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨max a b, ?_⟩
  filter_upwards [ha, hb, N.large (max a b)] with i hx hy hd
  exact ⟨hd, (N.st i).mono (le_max_left ..) hx, (N.st i).mono (le_max_right ..) hy⟩

/-- Boundedness is stable under ring operations by design of the pools. -/
def ring : Subring (∀ i, (N.st i).B) where
  carrier := {x | N.Bounded x}
  zero_mem' := by simpa using! N.bounded_label 0
  one_mem' := by simpa using! N.bounded_label 1
  neg_mem' hx := by
    obtain ⟨j, h⟩ := N.both hx hx
    exact ⟨_, h.mono fun i hi => ((N.st i).operations j hi.1 _ hi.2.1 _ hi.2.2).1⟩
  add_mem' hx hy := by
    obtain ⟨j, h⟩ := N.both hx hy
    exact ⟨_, h.mono fun i hi => ((N.st i).operations j hi.1 _ hi.2.1 _ hi.2.2).2.1⟩
  mul_mem' hx hy := by
    obtain ⟨j, h⟩ := N.both hx hy
    exact ⟨_, h.mono fun i hi => ((N.st i).operations j hi.1 _ hi.2.1 _ hi.2.2).2.2⟩

def spectra : Spectra π L m N.ring where
  label := (RingHom.pi (fun i => (N.st i).s.label)).codRestrict _ N.bounded_label
  spec j x := ulim N.U (fun i => (N.st i).s.spec j (x.val i))
  spec_bot x := ulim.empty (.of_forall fun i => (N.st i).s.spec_bot _)
  spec_mono h x := ulim.mono (.of_forall fun i => (N.st i).s.spec_mono h)
  spec_subset_last j x := ulim.mono (.of_forall fun i => (N.st i).s.spec_subset_last _)
  spec_one_subset := ulim.subset_closed isClosed_singleton
    (.of_forall fun i => (N.st i).s.spec_one_subset)
  spec_add j x y := by
    rw [← ulim.union]
    exact ulim.mono (.of_forall fun i => (N.st i).s.spec_add j (x.val i) (y.val i))
  spec_scalar j c x := ulim.mono (.of_forall fun i => (N.st i).s.spec_scalar j c (x.val i))
  spec_kernel h := ulim.empty (.of_forall fun i => (N.st i).s.spec_kernel h)

/-! ### Obtaining spectral splittings -/

/-- Strict separation of spectra at almost all finite stages. -/
private def Sides (c : N.I → Cut) (x y : N.ring) : Prop :=
  ∀ᶠ i in N.U, (N.st i).s.spec m (x.val i) ⊆ {X | X.coord (c i).u < (c i).b} ∧
    (N.st i).s.spec m (y.val i) ⊆ {X | (c i).b < X.coord (c i).u}

/-- Find splittings of sequence elements from the stage splittings; the summands can be
taken with bounded complexity. -/
private lemma sides_total (c : N.I → Cut) (hc : ∀ᶠ i in N.U, c i ∈ N.C i)
    (x : N.ring) : ∃ y z, N.Sides c y z ∧ y + z = x := by
  classical
  obtain ⟨j, h⟩ := N.both x.property x.property
  have loc (i : N.I) (hi : c i ∈ N.C i ∧ j < N.d i ∧ x.val i ∈ (N.st i).pool j) :
      ∃ y ∈ (N.st i).pool (j + 1),
        (N.st i).s.spec m y ⊆ {X | X.coord (c i).u < (c i).b} ∧
        (N.st i).s.spec m (x.val i - y) ⊆ {X | (c i).b < X.coord (c i).u} := by
    obtain ⟨y, hy, z, _, e, hL, hR⟩ := (N.st i).split _ hi.2.1 _ hi.2.2 _ hi.1
    rw [← e]
    exact ⟨y, hy, hL, by simpa only [add_sub_cancel_left]⟩
  choose! y hy using loc
  have hyb : N.Bounded y := by
    refine ⟨j + 1, ?_⟩
    filter_upwards [hc, h] with i hci hi using (hy i ⟨hci, hi.1, hi.2.1⟩).1
  refine ⟨⟨y, hyb⟩, x - ⟨y, hyb⟩, ?_, add_sub_cancel ..⟩
  filter_upwards [hc, h] with i hci hi using (hy i ⟨hci, hi.1, hi.2.1⟩).2

private lemma sides_disjoint {c : N.I → Cut} {x y : N.ring} (h : N.Sides c x y) :
    ∀ᶠ i in N.U, Disjoint ((N.st i).s.spec m (x.val i)) ((N.st i).s.spec m (y.val i)) := by
  filter_upwards [h] with i hi
  exact Set.disjoint_left.mpr fun P hx hy =>
    lt_asymm (show P.coord _ < (c i).b from hi.1 hx) (hi.2 hy)

lemma witness {P : Momentum} {x : N.ring} {j : ℕ} (hp : P ∈ N.spectra.spec j x) :
    ∃ (J : Type) (V : Ultrafilter J) (f : J → N.I) (X : J → Momentum),
      Tendsto f V N.U ∧ Tendsto X V (𝓝 P) ∧
      ∀ᶠ t in V, X t ∈ (N.st (f t)).s.spec j (x.val (f t)) :=
  ulim.witness (S := fun i => (N.st i).s.spec j (x.val i)) hp

lemma split (u : Plane) (b : ℝ) (hb : 0 ≤ b) :
    Nonempty (N.spectra.Split u b) := by
  obtain ⟨c, hb, hu, hc⟩ := N.cut u b hb
  have tb := EReal.tendsto_coe.mpr hb
  refine ⟨{ rel := N.Sides c
            total := N.sides_total c hc
            add := ?_
            scalar := ?_
            fst := ?_
            snd := ?_ }⟩
  · intro x y x' y' h h'
    filter_upwards [h, h'] with i hi hi'
    exact ⟨((N.st i).s.spec_add _ _ _).trans (union_subset hi.1 hi'.1),
      ((N.st i).s.spec_add _ _ _).trans (union_subset hi.2 hi'.2)⟩
  · intro a x y h
    filter_upwards [h] with i hi
    exact ⟨((N.st i).s.spec_scalar _ a _).trans hi.1,
      ((N.st i).s.spec_scalar _ a _).trans hi.2⟩
  · intro j x y h
    refine subset_inter ?_ ?_
    · exact ulim.mono ((N.sides_disjoint h).mono fun i hd => (N.st i).s.subset_sum_of_disjoint hd j)
    · intro P hp
      obtain ⟨J, V, f, X, hf, hx, hmem⟩ := N.witness (N.spectra.spec_subset_last _ hp)
      apply le_of_tendsto_of_tendsto
        (((Momentum.continuous_coord u).tendsto _).comp hx) (tb.comp hf)
      filter_upwards [hmem, hf.eventually h] with t ht hi
      change (X t).coord u ≤ _
      rw [← hu (f t)]
      exact le_of_lt (hi.1 ht)
  · intro j x y h
    rw [add_comm]
    refine subset_inter ?_ ?_
    · exact ulim.mono ((N.sides_disjoint h).mono fun i hd =>
        (N.st i).s.subset_sum_of_disjoint hd.symm j)
    · intro P hp
      obtain ⟨J, V, f, Y, hf, hy, hmem⟩ := N.witness (N.spectra.spec_subset_last _ hp)
      apply le_of_tendsto_of_tendsto (tb.comp hf)
        (((Momentum.continuous_coord u).tendsto _).comp hy)
      filter_upwards [hmem, hf.eventually h] with t ht hi
      change _ ≤ (Y t).coord u
      rw [← hu (f t)]
      exact le_of_lt (hi.2 ht)

/-! ### Obtaining the product rule -/

variable {J : Type} {V : Ultrafilter J} {f : J → N.I}

/-- Cut cells shrink in the limit. -/
lemma eq_of_close {x y : J → Momentum} {X Y : Momentum} (hf : Tendsto f V N.U)
    (tx : Tendsto x V (𝓝 X)) (ty : Tendsto y V (𝓝 Y))
    (h : ∀ᶠ t in V, Close (N.C (f t)) (x t) (y t)) : X = Y := by
  by_contra hne
  obtain ⟨u, b, hb, hsep⟩ := Momentum.exists_separating_cut hne
  obtain ⟨c, hb, hu, hc⟩ := N.cut u b hb
  have sx := ((Momentum.continuous_coord u).tendsto _).comp tx
  have sy := ((Momentum.continuous_coord u).tendsto _).comp ty
  have sb := (EReal.tendsto_coe.mpr hb).comp hf
  rcases hsep with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · obtain ⟨t, ht, hc, hx, hy⟩ := (h.and ((hf.eventually hc).and ((sx.eventually_lt sb hl).and
      (sb.eventually_lt sy hr)))).exists
    specialize ht _ hc
    rw [hu] at ht
    exact ht.elim (fun he => hy.not_ge he.2) (fun he => hx.not_ge he.1)
  · obtain ⟨t, ht, hc, hy, hx⟩ := (h.and ((hf.eventually hc).and ((sy.eventually_lt sb hl).and
      (sb.eventually_lt sx hr)))).exists
    specialize ht _ hc
    rw [hu] at ht
    exact ht.elim (fun he => hx.not_ge he.1) (fun he => hy.not_ge he.2)

private lemma choose_tag {i : ℕ} {q : J → ℕ → Prop} (h : ∀ᶠ t in V, ∃ a < i, q t a) :
    ∃ a < i, ∀ᶠ t in V, q t a := by
  refine (Ultrafilter.finite_biUnion_mem_iff (s := fun a => {t | q t a})
    (Set.finite_Iio i)).mp ?_
  refine Filter.mem_of_superset h ?_
  intro t ht
  obtain ⟨a, ha, h⟩ := ht
  exact mem_iUnion₂_of_mem (show a ∈ Set.Iio i from ha) h

private lemma limit (V : Ultrafilter J) (x : J → Momentum) :
    ∃ X, Tendsto x V (𝓝 X) :=
  ⟨_, (V.map x).le_nhds_lim⟩

/-- Pass the approximate product axiom to an exact one. -/
lemma product : N.spectra.Product := by
  intro i x y P hp
  obtain ⟨J, V, f, R, hf, tR, hr⟩ := N.witness hp
  obtain ⟨j, hj⟩ := N.both x.property y.property
  have he : ∀ᶠ t in V, ∃ a < i, ∃ b < i,
      ∃ X Y X' Y' : Momentum,
        X ∈ (N.st (f t)).s.spec (a + 1) (x.val (f t)) ∧
        Y ∈ (N.st (f t)).s.spec (b + 1) (y.val (f t)) ∧
        Close (N.C (f t)) X X' ∧ Close (N.C (f t)) Y Y' ∧
        X'.SumsTo Y' (R t) ∧
        (a + b < i ∨ (Close (N.C (f t)) X 0 ∧ Close (N.C (f t)) Y 0)) := by
    filter_upwards [hr, hf.eventually hj] with t ht hj
    obtain ⟨X, Y, X', Y', a, b, hc, hd, hs, hx, hy, ha, hb, hab⟩ :=
      (N.st _).product _ hj.1 _ hj.2.1 _ hj.2.2 _ _ ht
    exact ⟨a, ha, b, hb, X, Y, X', Y', hx, hy, hc, hd, hs, hab⟩
  obtain ⟨a, ha, he⟩ := choose_tag he
  obtain ⟨b, hb, he⟩ := choose_tag he
  obtain ⟨u, he⟩ := he.choice
  obtain ⟨v, he⟩ := he.choice
  obtain ⟨u', he⟩ := he.choice
  obtain ⟨v', he⟩ := he.choice
  simp only [eventually_and] at he
  obtain ⟨hu, hv, hc, hd, hs, hab⟩ := he
  obtain ⟨X, tx⟩ := limit V u
  obtain ⟨Y, ty⟩ := limit V v
  obtain ⟨X', tx'⟩ := limit V u'
  obtain ⟨Y', ty'⟩ := limit V v'
  obtain rfl := N.eq_of_close hf tx tx' hc
  obtain rfl := N.eq_of_close hf ty ty' hd
  refine ⟨X, Y, a, b, Momentum.isClosed_sumsTo.mem_of_tendsto
    (tx'.prodMk_nhds (ty'.prodMk_nhds tR)) hs, ?_, ?_, ha, hb, ?_⟩
  · exact ulim.of_witness (S := fun i => (N.st i).s.spec (a + 1) (x.val i)) hf tx hu
  · exact ulim.of_witness (S := fun i => (N.st i).s.spec (b + 1) (y.val i)) hf ty hv
  · rcases Ultrafilter.eventually_or.mp hab with h | h
    · exact fun _ => h.exists.choose_spec
    · intro hn
      obtain ⟨hc, hd⟩ := eventually_and.mp h
      obtain rfl := N.eq_of_close hf tx tendsto_const_nhds hc
      obtain rfl := N.eq_of_close hf ty tendsto_const_nhds hd
      simp at hn

end Net

/-- If finite pools can be constructed at arbitrarily large finite depth for arbitrary
finite sets of cuts and labels, we obtain an actual virtual spectral algebra over the
residue field witnessing the failure, with all initial spectral constraints. -/
theorem compactness
    (hπ : Function.Surjective π)
    (h : ∀ d C F, C.Nonempty → Nonempty (Stage π m p d C F)) :
    ∃ (A : SpectralAlgebra k m) (φ : (L → k) →ₐ[k] A), ∃ P ∈ p.D,
      P ∈ A.spec p.n (φ (π ∘ p.z)) ∧
      ∀ f i Q, Q ∈ A.spec i (φ (π ∘ f)) → p.constraint f i P Q := by
  obtain ⟨N⟩ := exists_net h
  obtain ⟨A, φ, hφ⟩ := Spectra.descend hπ
    (fun j x => ulim.isClosed N.U (fun i => (N.st i).s.spec j (x.val i))) N.product N.split
  obtain ⟨P, tp⟩ := Net.limit N.U (fun i => (N.st i).P)
  refine ⟨A, φ, P, p.closed.mem_of_tendsto tp (.of_forall fun i => (N.st i).mem), ?_, ?_⟩
  · rw [hφ]
    change P ∈ ulim N.U (fun i => (N.st i).s.spec p.n ((N.st i).s.label p.z))
    apply ulim.of_witness tendsto_id tp
    exact .of_forall fun i => (N.st i).fail
  · intro f j Q
    rw [hφ]
    intro hq
    obtain ⟨J, V, i, y, hi, ty, hy⟩ := N.witness hq
    exact (p.closed_constraint f j).mem_of_tendsto ((tp.comp hi).prodMk_nhds ty)
      (hy.mono fun _ h => (N.st _).respects _ _ _ h)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
