module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Expansion
import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Defs
public import OAI.NumberTheory.Transcendence.Tensor.Layout
public import OAI.NumberTheory.Transcendence.Tensor.Layout.Basic
public import OAI.NumberTheory.Transcendence.Tensor.Price
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Normed.Field.Instances
public import Mathlib.Analysis.Normed.Field.WithAbs
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Topology.Algebra.Group.Units
public import OAI.NumberTheory.Beal.Cone.Sector
public import OAI.NumberTheory.Beal.Cone.PriceModel
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Pure
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Push
public import OAI.NumberTheory.Beal.Cone.Leg

section
-- merged from OAI.NumberTheory.Beal.Cone.Family

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

/-- A family of placed tensors, indexed by assignments `X`,
sharing a single layout. -/
structure Fam (K X : Type) where
  idx : Type
  [finite : Finite idx]
  lay : Layout Plane idx
  coeff : X → idx → K

attribute [instance] Fam.finite

namespace Fam
variable {K K' X Y I : Type}

/-- Pull back in assignments. -/
abbrev comap (t : Fam K X) (f : Y → X) : Fam K Y :=
  ⟨t.idx, t.lay, fun y => t.coeff (f y)⟩

/-- Change sites. -/
abbrev map (t : Fam K X) (f : Plane → Plane) : Fam K X :=
  ⟨t.idx, t.lay.map f, t.coeff⟩

/-- Change coefficients. -/
abbrev mapCoeff (t : Fam K X) (f : K → K') : Fam K' X :=
  ⟨t.idx, t.lay, fun x i => f (t.coeff x i)⟩

abbrev unit (K X : Type) [One K] : Fam K X :=
  ⟨Unit, .subsingle .., fun _ _ => 1⟩

/-- Place a list of observations, indexed by `I`, at a single site. -/
abbrev atom [Finite I] (a : Plane) (f : I → X → K) : Fam K X :=
  ⟨I, .atom a I, fun x i => f i x⟩

abbrev basis [Zero K] [One K] [Finite I] (D : Layout Plane I) (e : X → I) : Fam K X :=
  ⟨I, D, fun x i => if e x = i then 1 else 0⟩

/-- Place taps as specified by a view. -/
abbrev view (K : Type) [Zero K] [One K] [Finite X] (V : View Plane X) : Fam K X :=
  basis V.layout V.encode

/-- Juxtapose two families, sharing assignments. -/
abbrev tmul [Mul K] (t u : Fam K X) : Fam K X :=
  ⟨_, t.lay.prod u.lay, fun x p => t.coeff x p.1 * u.coeff x p.2⟩

abbrev tpi [Fintype I] [CommMonoid K] (t : I → Fam K X) : Fam K X :=
  ⟨_, Layout.pi (fun i => (t i).lay), fun x p => ∏ i, (t i).coeff x (p i)⟩

/-- The total, intended for finite `X`. -/
def total [AddCommMonoid K] (t : Fam K X) : t.idx → K :=
  fun i => ∑ᶠ x, t.coeff x i

theorem total_apply [AddCommMonoid K] [Fintype X] (t : Fam K X) (i) :
    t.total i = ∑ x, t.coeff x i := finsum_eq_sum_of_fintype _

variable [CommRing K] {R : Subring K} {t u v : Fam K X}

/-- Simultaneous local simulation over `R`. -/
def Sim (R : Subring K) (t u : Fam K X) : Prop :=
  ∃ f : t.idx × u.idx → R, (t.lay.prod u.lay).Pure f ∧
    ∀ x j, u.coeff x j = ∑ᶠ i, t.coeff x i * f (i,j)

theorem sim_iff [Fintype t.idx] :
    t.Sim R u ↔ ∃ f : t.idx × u.idx → R, (t.lay.prod u.lay).Pure f ∧
      ∀ x j, u.coeff x j = ∑ i, t.coeff x i * f (i,j) := by
  simp only [Sim, finsum_eq_sum_of_fintype]

theorem Sim.trans (h : t.Sim R u) (k : u.Sim R v) : t.Sim R v := by
  let := Fintype.ofFinite t.idx
  let := Fintype.ofFinite u.idx
  rw [sim_iff] at h k ⊢
  obtain ⟨f, hf, e⟩ := h
  obtain ⟨g, hg, e'⟩ := k
  let a (p : (t.idx × v.idx) × u.idx) := (p.1.1, p.2)
  let b (p : (t.idx × v.idx) × u.idx) := (p.2, p.1.2)
  have ha : ((t.lay.prod v.lay).prod u.lay).Local (t.lay.prod u.lay) a :=
    fun _ _ _ h => ⟨h.1.1, h.2⟩
  have hb : ((t.lay.prod v.lay).prod u.lay).Local (u.lay.prod v.lay) b :=
    fun _ _ _ h => ⟨h.2, h.1.2⟩
  refine ⟨_, ((hf.pull ha).mul (hg.pull hb)).contract, ?_⟩
  intro x j
  simp only [e', e, a, b, Finset.sum_mul, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem sim_pull (e : u.idx → t.idx) (hl : u.lay.Local t.lay e)
    (hc : ∀ x j, u.coeff x j = t.coeff x (e j)) :
    t.Sim R u := by
  let := Fintype.ofFinite t.idx
  refine sim_iff.mpr ⟨_, Layout.pure_eq (t.lay.local_fst u.lay)
    (hl.comp (t.lay.local_snd u.lay)), fun x j => ?_⟩
  simp [hc, apply_ite (fun x : R => (x : K))]

@[refl] theorem sim_refl (t : Fam K X) : t.Sim R t :=
  sim_pull id (fun _ _ _ h => h) (fun _ _ => rfl)

theorem Sim.comap (h : t.Sim R u) (f : Y → X) : (t.comap f).Sim R (u.comap f) := by
  obtain ⟨k,hk,e⟩ := h
  exact ⟨k,hk,fun y => e (f y)⟩

theorem Sim.map (h : t.Sim R u) (f : Plane → Plane) : (t.map f).Sim R (u.map f) := by
  obtain ⟨k,hk,e⟩ := h
  have hk' := hk.map f
  rw [Layout.map_prod] at hk'
  exact ⟨k,hk',e⟩

theorem Sim.tmul {v w : Fam K X} (h : t.Sim R u) (k : v.Sim R w) :
    (t.tmul v).Sim R (u.tmul w) := by
  let := Fintype.ofFinite t.idx
  let := Fintype.ofFinite v.idx
  rw [sim_iff] at h k ⊢
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,d⟩ := k
  let D := (t.tmul v).lay.prod (u.tmul w).lay
  have hl : D.Local (t.lay.prod u.lay) (fun x => (x.1.1,x.2.1)) :=
    fun _ _ _ h => ⟨h.1.1,h.2.1⟩
  have hr : D.Local (v.lay.prod w.lay) (fun x => (x.1.2,x.2.2)) :=
    fun _ _ _ h => ⟨h.1.2,h.2.2⟩
  refine ⟨_, (hf.pull hl).mul (hg.pull hr), ?_⟩
  intro x j
  simp only [Fam.tmul, Fintype.sum_prod_type, e, d, Finset.sum_mul_sum, Subring.coe_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ =>
    mul_mul_mul_comm _ _ _ _

/-- The body is allowed to be dropped: can simulate the constant 1. -/
def Init (R : Subring K) (t : Fam K X) : Prop := t.Sim R (unit K X)

theorem init_unit : (unit K X).Init R := sim_refl _

theorem init_coord (i : t.idx) (h : ∀ x, t.coeff x i = 1) : t.Init R :=
  sim_pull (fun _ => i) (fun _ _ _ _ => t.lay.refl ..) (fun x _ => (h x).symm)

theorem Init.tmul (h : t.Init R) (k : u.Init R) : (t.tmul u).Init R :=
  (Sim.tmul h k).trans (init_coord ((),()) (fun _ => mul_one _))

theorem Init.comap (h : t.Init R) (f : Y → X) : (t.comap f).Init R :=
  Sim.comap h f

theorem Init.map (h : t.Init R) (f : Plane → Plane) : (t.map f).Init R :=
  (Sim.map h f).trans (init_coord () (fun _ => rfl))

/-- Local reindexing gives simulation both ways. -/
theorem sim_equiv (e : t.idx ≃ u.idx)
    (hl : ∀ a i j, t.lay.rel a i j ↔ u.lay.rel a (e i) (e j))
    (hc : ∀ x i, t.coeff x i = u.coeff x (e i)) :
    t.Sim R u ∧ u.Sim R t := by
  refine ⟨sim_pull e.symm ?_ ?_, sim_pull e (fun _ _ _ => (hl ..).mp) hc⟩
  · intro a i j
    rw [hl]
    simp
  · intro x i
    rw [hc, e.apply_symm_apply]

end Fam
end OAI.NumberTheory.Beal.Cone
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Cone.Body

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

/-- Bodies (finite families of placed tensors modulo mutual simulation).
We consider families that can be dropped by local integral maps, i.e.,
can produce constant one. -/
structure Body (L : PriceModel) (X : Type) where
  lower : Set (Fam L.K X)
  principal : ∃ t : Fam L.K X, lower = {s | t.Sim L.int s}
  init : Fam.unit _ _ ∈ lower

namespace Body
variable {L : PriceModel} {X Y Z : Type}
variable {b c d : Body L X} {t u : Fam L.K X}

/-- `b` is represented by `t`. -/
def Gen (b : Body L X) (t : Fam L.K X) := b.lower = {s | t.Sim L.int s}

def out (b : Body L X) : Fam L.K X := b.principal.choose

theorem out_gen (b : Body L X) : b.Gen b.out := b.principal.choose_spec

theorem lower_injective : Function.Injective (lower (L := L) (X := X)) := by
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h; cases h; rfl

instance : PartialOrder (Body L X) := PartialOrder.lift lower lower_injective

theorem Gen.mem (h : b.Gen t) : t ∈ b.lower := by rw [h]; exact Fam.sim_refl _

theorem Gen.sim (h : b.Gen t) (hu : u ∈ b.lower) : t.Sim L.int u := by
  rw [h] at hu
  exact hu

theorem Gen.init (h : b.Gen t) : t.Init L.int := h.sim b.init

theorem Gen.le_iff (h : b.Gen t) (k : c.Gen u) :
    b ≤ c ↔ u.Sim L.int t := by
  change b.lower ⊆ c.lower ↔ _
  refine ⟨fun hle => k.sim (hle h.mem), fun hs => ?_⟩
  rw [h,k]
  exact fun _ hv => hs.trans hv

theorem Gen.eq_iff (h : b.Gen t) (k : c.Gen u) :
    b = c ↔ t.Sim L.int u ∧ u.Sim L.int t := by
  rw [le_antisymm_iff, h.le_iff k, k.le_iff h, and_comm]

theorem Gen.unique (h : b.Gen t) (k : c.Gen t) : b = c :=
  lower_injective (Eq.trans h (Eq.symm k))

theorem Gen.change (h : b.Gen t) (hs : t.Sim L.int u) (hr : u.Sim L.int t) : b.Gen u := by
  rw [Gen,h]
  exact Set.ext fun _ => ⟨fun hv => hr.trans hv, fun hv => hs.trans hv⟩

theorem Gen.reindex (h : b.Gen t) (e : t.idx ≃ u.idx)
    (hl : ∀ a i j, t.lay.rel a i j ↔ u.lay.rel a (e i) (e j))
    (hc : ∀ x i, t.coeff x i = u.coeff x (e i)) : b.Gen u :=
  h.change (Fam.sim_equiv e hl hc).1 (Fam.sim_equiv e hl hc).2

def ofFam (L : PriceModel) (t : Fam L.K X) (h : t.Init L.int) : Body L X :=
  ⟨_, ⟨t,rfl⟩, h⟩

theorem ofFam_gen (h : t.Init L.int) : (ofFam L t h).Gen t := rfl

instance : Zero (Body L X) := ⟨ofFam L _ Fam.init_unit⟩

theorem zero_gen : (0 : Body L X).Gen (Fam.unit _ _) := rfl

@[simp] theorem nonneg (b : Body L X) : 0 ≤ b :=
  (zero_gen.le_iff b.out_gen).mpr b.out_gen.init

instance : Add (Body L X) :=
  ⟨fun b c => ofFam L _ (b.out_gen.init.tmul c.out_gen.init)⟩

theorem Gen.add (h : b.Gen t) (k : c.Gen u) : (b + c).Gen (t.tmul u) :=
  (show (b + c).Gen (b.out.tmul c.out) from rfl).change
    ((b.out_gen.sim h.mem).tmul (c.out_gen.sim k.mem))
    ((h.sim b.out_gen.mem).tmul (k.sim c.out_gen.mem))

instance : AddCommMonoid (Body L X) where
  zero_add b := by
    refine (zero_gen.add b.out_gen).eq_iff b.out_gen |>.mpr ?_
    apply Fam.sim_equiv (Equiv.uniqueProd _ _)
    · intro a i j; exact and_iff_right trivial
    · exact fun _ _ => one_mul _
  add_zero b := by
    refine (b.out_gen.add zero_gen).eq_iff b.out_gen |>.mpr ?_
    apply Fam.sim_equiv (Equiv.prodUnique _ _)
    · intro a i j; exact and_iff_left trivial
    · exact fun _ _ => mul_one _
  add_assoc b c d :=
    (((b.out_gen.add c.out_gen).add d.out_gen).eq_iff
      (b.out_gen.add (c.out_gen.add d.out_gen))).mpr <|
      Fam.sim_equiv (Equiv.prodAssoc ..) (fun _ _ _ => and_assoc) (fun _ _ => mul_assoc ..)
  add_comm b c :=
    ((b.out_gen.add c.out_gen).eq_iff (c.out_gen.add b.out_gen)).mpr <|
      Fam.sim_equiv (Equiv.prodComm ..) (fun _ _ _ => and_comm) (fun _ _ => mul_comm ..)
  nsmul := nsmulRec

instance : IsOrderedAddMonoid (Body L X) where
  add_le_add_left b c h d :=
    ((b.out_gen.add d.out_gen).le_iff (c.out_gen.add d.out_gen)).mpr
      (((b.out_gen.le_iff c.out_gen).mp h).tmul (Fam.sim_refl d.out))

theorem le_add (b c : Body L X) : b ≤ b + c := le_add_of_nonneg_right c.nonneg

/-- Pull back along an assignment map. -/
def comap (b : Body L X) (f : Y → X) : Body L Y := ofFam L _ (b.out_gen.init.comap f)

theorem Gen.comap (h : b.Gen t) (f : Y → X) : (b.comap f).Gen (t.comap f) :=
  (ofFam_gen _).change ((b.out_gen.sim h.mem).comap f) ((h.sim b.out_gen.mem).comap f)

theorem comap_mono (h : b ≤ c) (f : Y → X) : b.comap f ≤ c.comap f :=
  ((b.out_gen.comap f).le_iff (c.out_gen.comap f)).mpr
    (((b.out_gen.le_iff c.out_gen).mp h).comap f)

@[simp] theorem comap_zero (f : Y → X) : (0 : Body L X).comap f = 0 :=
  (zero_gen.comap f).unique zero_gen

@[simp] theorem comap_add (b c : Body L X) (f : Y → X) :
    (b+c).comap f = b.comap f + c.comap f :=
  ((b.out_gen.add c.out_gen).comap f).unique
    ((b.out_gen.comap f).add (c.out_gen.comap f))

@[simp] theorem comap_id (b : Body L X) : b.comap id = b :=
  (b.out_gen.comap id).unique b.out_gen

@[simp] theorem comap_comap (b : Body L X) (f : Y → X) (g : Z → Y) :
    (b.comap f).comap g = b.comap (f ∘ g) :=
  ((b.out_gen.comap f).comap g).unique (b.out_gen.comap (f ∘ g))

/-- Change sites. -/
def map (b : Body L X) (f : Plane → Plane) : Body L X := ofFam L _ (b.out_gen.init.map f)

theorem Gen.map (h : b.Gen t) (f : Plane → Plane) : (b.map f).Gen (t.map f) :=
  (ofFam_gen _).change ((b.out_gen.sim h.mem).map f) ((h.sim b.out_gen.mem).map f)

theorem map_mono (h : b ≤ c) (f : Plane → Plane) : b.map f ≤ c.map f :=
  ((b.out_gen.map f).le_iff (c.out_gen.map f)).mpr
    (((b.out_gen.le_iff c.out_gen).mp h).map f)

@[simp] theorem zero_map (f : Plane → Plane) : (0 : Body L X).map f = 0 := by
  apply ((zero_gen.map f).eq_iff zero_gen).mpr
  exact Fam.sim_equiv (Equiv.refl _) (fun _ _ _ => ⟨fun _ => trivial, fun _ _ _ => trivial⟩)
    (fun _ _ => rfl)

@[simp] theorem add_map (b c : Body L X) (f : Plane → Plane) :
    (b+c).map f = b.map f + c.map f := by
  apply ((b.out_gen.add c.out_gen).map f).unique
  dsimp only [Fam.map,Fam.tmul]
  rw [Layout.map_prod]
  exact (b.out_gen.map f).add (c.out_gen.map f)

@[simp] theorem map_id (b : Body L X) : b.map id = b := by
  apply (b.out_gen.map id).unique
  unfold Fam.map
  rw [Layout.map_id]
  exact b.out_gen

@[simp] theorem map_map (b : Body L X) (f g : Plane → Plane) :
    (b.map f).map g = b.map (g ∘ f) := by
  apply ((b.out_gen.map f).map g).unique
  dsimp only [Fam.map]
  rw [← Layout.map_comp]
  exact b.out_gen.map (g ∘ f)

@[simp] theorem comap_map (b : Body L X) (f : Plane → Plane) (g : Y → X) :
    (b.map f).comap g = (b.comap g).map f :=
  ((b.out_gen.map f).comap g).unique ((b.out_gen.comap g).map f)

/-- Translate sites. -/
def shift (b : Body L X) (a : Plane) : Body L X := b.map (· + a)

theorem shift_mono (h : b ≤ c) (a : Plane) : b.shift a ≤ c.shift a :=
  map_mono h _

@[simp] theorem shift_zero (b : Body L X) : b.shift 0 = b := by
  unfold shift
  rw [show (· + (0 : Plane)) = id from funext fun _ => add_zero _, map_id]

@[simp] theorem add_shift (b c : Body L X) (a : Plane) :
    (b+c).shift a = b.shift a + c.shift a :=
  add_map ..

@[simp] theorem comap_shift (b : Body L X) (a : Plane) (f : Y → X) :
    (b.shift a).comap f = (b.comap f).shift a :=
  comap_map ..

@[simp] theorem shift_shift (b : Body L X) (a a' : Plane) :
    (b.shift a).shift a' = b.shift (a+a') := by
  unfold shift
  rw [map_map, show (· + a') ∘ (· + a) = (· + (a+a')) from funext fun _ => add_assoc ..]

variable {I : Type*}

@[simp] theorem comap_sum (s : Finset I) (b : I → Body L X) (f : Y → X) :
    (∑ i ∈ s, b i).comap f = ∑ i ∈ s, (b i).comap f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, comap_add, ih]

@[simp] theorem sum_map (s : Finset I) (b : I → Body L X) (f : Plane → Plane) :
    (∑ i ∈ s, b i).map f = ∑ i ∈ s, (b i).map f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, add_map, ih]

end Body
end OAI.NumberTheory.Beal.Cone
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Cone.Tap

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {X Y I J : Type}

namespace Fam
variable {K : Type} [CommRing K] {R : Subring K}
variable [Finite I] {D : Layout Plane I} {e : X → I}

theorem sim_basis_kernel {t : Fam K X} {k : X × t.idx → R}
    (hk : ((D.view.comap e).prod t.lay.view).Pure k)
    (h : ∀ x j, t.coeff x j = k (x,j)) :
    (basis D e).Sim R t := by
  change ((D.prod t.lay).view.comap (Prod.map e id)).Pure k at hk
  obtain ⟨g,hg,he⟩ := hk.exists_extend
  let := Fintype.ofFinite I
  refine sim_iff.mpr ⟨g,hg, fun x j => ?_⟩
  rw [h, ← he]
  simp [basis]

theorem init_basis : (basis D e).Init R :=
  sim_basis_kernel (View.pure_const _ 1) (fun _ _ => rfl)

theorem sim_basis [Finite J] {D' : Layout Plane J} {g : X → J}
    (h : D'.view.comap g ≤ D.view.comap e) :
    (basis D e).Sim R (basis D' g) := by
  apply sim_basis_kernel (k := fun p => if g p.1 = p.2 then 1 else 0)
  · exact View.pure_eq D'.separates_view (fun _ _ _ k => h k.1) le_sup_right
  · intro x j
    dsimp only [basis]
    split <;> rfl

end Fam

namespace Body
variable (L : PriceModel) [Finite X]

/-- Taps according to an arbitrary view. -/
def view (V : View Plane X) : Body L X := ofFam L (Fam.view _ V) Fam.init_basis

def tap (a : Plane) (f : X → Y) : Body L X := view L (.copy a f)

def taps (S : Finset Plane) (f : X → Y) : Body L X := view L (.copies S f)

variable (V W : View Plane X)

theorem view_gen : (view L V).Gen (Fam.view _ V) := rfl

theorem view_mono {V W : View Plane X} (h : V ≤ W) : view L V ≤ view L W :=
  ((view_gen L _).le_iff (view_gen L _)).mpr
    (Fam.sim_basis (by rwa [View.comap_encode, View.comap_encode]))

/-- In any realization, `view` gives basis vectors. -/
theorem view_gen_basis [Finite I] (D : Layout Plane I) (e : X → I)
    (h : D.view.comap e = V) :
    (view L V).Gen (Fam.basis D e) :=
  (view_gen L V).change (Fam.sim_basis (by rw [View.comap_encode,h]))
    (Fam.sim_basis (by rw [View.comap_encode,h]))

@[simp] theorem view_bot : view L (⊥ : View Plane X) = 0 := by
  let D := Layout.subsingle Plane Unit
  have hg := view_gen_basis L (⊥ : View Plane X) D (fun _ => ()) (View.ext fun _ _ _ => Iff.rfl)
  apply (hg.eq_iff zero_gen).mpr
  refine Fam.sim_equiv (Equiv.refl _) (fun _ _ _ => Iff.rfl) ?_
  simp [Fam.basis]

theorem view_sup : view L (V ⊔ W) = view L V + view L W := by
  let D := V.layout.prod W.layout
  let e : X → V.Space × W.Space := fun x => (V.encode x, W.encode x)
  have h : D.view.comap e = V ⊔ W := by
    ext
    simp [D,e]
  apply ((view_gen_basis L _ D e h).eq_iff ((view_gen L V).add (view_gen L W))).mpr
  refine Fam.sim_equiv (Equiv.refl _) (fun _ _ _ => Iff.rfl) ?_
  rintro x ⟨i,j⟩
  by_cases hi : V.encode x = i <;> simp [Fam.tmul,Fam.view,Fam.basis,e,hi]
  split <;> simp_all

@[simp] theorem view_add_self : view L V + view L V = view L V := by
  rw [← view_sup,sup_idem]

theorem view_join {I : Type*} [Fintype I] (v : I → View Plane X) :
    view L (.join v) = ∑ i, view L (v i) := by
  rw [View.join_eq_sup]
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [Finset.sup_insert, view_sup, ih, Finset.sum_insert h]

@[simp] theorem comap_view [Finite Y] (f : Y → X) :
    (view L V).comap f = view L (V.comap f) :=
  ((view_gen L V).comap f).unique <|
    view_gen_basis L _ V.layout (V.encode ∘ f) (by ext; simp)

@[simp] theorem map_view (p : Plane → Plane) : (view L V).map p = view L (V.map p) :=
  ((view_gen L V).map p).unique <|
    view_gen_basis L _ (V.layout.map p) V.encode (by ext; simp)

variable {Z : Type} (a : Plane) (S T : Finset Plane) (f : X → Y)

@[simp] theorem tap_add_self : tap L a f + tap L a f = tap L a f := view_add_self ..
theorem tap_mono {f : X → Y} {g : X → Z} (h : ∀ x x', g x = g x' → f x = f x') :
    tap L a f ≤ tap L a g :=
  view_mono L (fun _ _ _ k ha => h _ _ (k ha))

theorem taps_mono {S T : Finset Plane} {f : X → Y} {g : X → Z} (hs : S ⊆ T)
    (h : ∀ x x', g x = g x' → f x = f x') :
    taps L S f ≤ taps L T g :=
  view_mono L (fun _ _ _ k ha => h _ _ (k (hs ha)))

theorem tap_pair (g : X → Z) :
    tap L a (fun x => (f x, g x)) = tap L a f + tap L a g := by
  unfold tap
  rw [← view_sup]
  exact congrArg _ (View.ext fun _ _ _ => by simp [imp_and])

@[simp] theorem tap_const (y : Y) : tap L a (fun _ : X => y) = 0 := by
  unfold tap; rw [← view_bot]
  exact congrArg _ (View.ext fun _ _ _ => by simp)

@[simp] theorem taps_empty : taps L ∅ f = 0 := by simp [taps]

@[simp] theorem taps_singleton : taps L {a} f = tap L a f := by simp [taps,tap]

theorem taps_union : taps L (S ∪ T) f = taps L S f + taps L T f := by
  simp only [taps,View.copies_union,view_sup]

theorem tap_le_taps {a : Plane} {S : Finset Plane} (ha : a ∈ S) : tap L a f ≤ taps L S f :=
  view_mono L (View.has_copies ha f).copy_le

@[simp] theorem comap_tap [Finite Z] (g : Z → X) :
    (tap L a f).comap g = tap L a (f ∘ g) := comap_view ..

@[simp] theorem comap_taps [Finite Z] (g : Z → X) :
    (taps L S f).comap g = taps L S (f ∘ g) := comap_view ..

@[simp] theorem map_tap (p : Plane → Plane) :
    (tap L a f).map p = tap L (p a) f := by simp only [tap,map_view,View.map_copy]

@[simp] theorem map_taps (p : Plane → Plane) :
    (taps L S f).map p = taps L (S.image p) f := by simp only [taps,map_view,View.map_copies]

@[simp] theorem shift_tap (p : Plane) : (tap L a f).shift p = tap L (a+p) f :=
  map_tap L _ _ (· + p)

@[simp] theorem shift_taps (p : Plane) :
    (taps L S f).shift p = taps L (S.image (· + p)) f := map_taps ..

end Body
end OAI.NumberTheory.Beal.Cone
end
end

end

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Leg
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {L : PriceModel} {X Y I J : Type}
variable {M N : Leg L X} {f : I → X → L.K} {g : J → X → L.K}

theorem Gen.sim [Finite I] [Finite J] (hf : M.Gen f) (a : Plane)
    (hg : ∀ j, g j ∈ M.space) : (Fam.atom a f).Sim L.int (Fam.atom a g) := by
  let := Fintype.ofFinite I
  rw [← hf] at hg
  choose k hk using fun j => (Submodule.mem_span_range_iff_exists_fun _).mp (hg j)
  refine Fam.sim_iff.mpr ⟨(fun p => k p.2 p.1), Layout.At.pure (s := a) ?_, ?_⟩
  · intro p q h; dsimp only; rw [h.1 rfl, h.2 rfl]
  · intro x j
    dsimp only [Fam.atom]
    rw [← hk,Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm (k j i : L.K) _

theorem Gen.init [Finite I] (hf : M.Gen f) (a : Plane) : (Fam.atom a f).Init L.int :=
  (hf.sim (g := fun _ : Unit => 1) a (fun _ => M.one)).trans
    (Fam.init_coord () (fun _ => rfl))

private theorem exists_body (M : Leg L X) (a : Plane) :
    ∃ b : Body L X, ∀ (I : Type) [Finite I] (f : I → X → L.K),
      M.Gen f → b.Gen (Fam.atom a f) := by
  obtain ⟨_,_,hg⟩ := M.exists_gen
  exact ⟨Body.ofFam L _ (hg.init a), fun _ _ _ hf =>
    (Body.ofFam_gen _).change (hg.sim a hf.mem) (hf.sim a hg.mem)⟩

/-- Place a leg at `a`. -/
def atSite (M : Leg L X) (a : Plane) : Body L X := (exists_body M a).choose

theorem Gen.atSite [Finite I] (hf : M.Gen f) (a : Plane) :
    (M.atSite a).Gen (Fam.atom a f) :=
  (exists_body M a).choose_spec _ _ hf

theorem atSite_mono (h : M ≤ N) (a : Plane) : M.atSite a ≤ N.atSite a := by
  obtain ⟨_,_,hf⟩ := M.exists_gen
  obtain ⟨_,_,hg⟩ := N.exists_gen
  exact ((hf.atSite a).le_iff (hg.atSite a)).mpr (hg.sim a (fun i => h (hf.mem i)))

@[simp] theorem atSite_zero (a : Plane) : (0 : Leg L X).atSite a = 0 :=
  ((gen_zero.atSite a).eq_iff Body.zero_gen).mpr <|
    Fam.sim_equiv (Equiv.refl _) (fun _ _ _ => ⟨fun _ => trivial, fun _ _ => rfl⟩)
      (fun _ _ => rfl)

@[simp] theorem atSite_add (M N : Leg L X) (a : Plane) :
    (M+N).atSite a = M.atSite a + N.atSite a := by
  obtain ⟨_,_,hf⟩ := M.exists_gen
  obtain ⟨_,_,hg⟩ := N.exists_gen
  refine (((hf.add hg).atSite a).eq_iff ((hf.atSite a).add (hg.atSite a))).mpr <|
    Fam.sim_equiv (Equiv.refl _) ?_ (fun _ _ => rfl)
  rintro _ ⟨i,j⟩ ⟨i',j'⟩
  simp [Fam.atom,Fam.tmul,imp_and]

@[simp] theorem comap_atSite (M : Leg L X) (a : Plane) (v : Y → X) :
    (M.atSite a).comap v = (M.comap v).atSite a := by
  obtain ⟨_,_,hf⟩ := M.exists_gen
  exact ((hf.atSite a).comap v).unique ((hf.comap v).atSite a)

@[simp] theorem map_atSite (M : Leg L X) (a : Plane) (p : Plane → Plane) :
    (M.atSite a).map p = M.atSite (p a) := by
  obtain ⟨_,_,hf⟩ := M.exists_gen
  apply ((hf.atSite a).map p).unique
  dsimp only [Fam.map,Fam.atom]
  rw [Layout.map_atom]
  exact hf.atSite (p a)

@[simp] theorem shift_atSite (M : Leg L X) (a p : Plane) :
    (M.atSite a).shift p = M.atSite (a+p) := map_atSite ..

@[simp] theorem tap_atSite [Finite X] (a : Plane) (v : X → Y) :
    (tap L v).atSite a = Body.tap L a v := by
  let D := Layout.atom a (Set.range v)
  let e := Set.rangeFactorization v
  have h : (Body.tap L a v).Gen (Fam.basis D e) :=
    Body.view_gen_basis _ _ _ _ (by ext; simp [D,e])
  refine ((gen_tap_range.atSite a).eq_iff h).mpr <|
    Fam.sim_equiv (Equiv.refl _) (fun _ _ _ => Iff.rfl) ?_
  simp [Fam.atom,Fam.basis,e,Subtype.ext_iff]

end OAI.NumberTheory.Beal.Cone.Leg
