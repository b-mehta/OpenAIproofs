module

public import OAI.NumberTheory.Transcendence.Curves.Paths.PathBasis
public import OAI.NumberTheory.Transcendence.Curves.PathTopology
import OAI.NumberTheory.Transcendence.Curves.Paths.TopRealize
public import OAI.NumberTheory.Transcendence.Curves.Paths.Covering
public import Mathlib.Topology.Homotopy.LocallyContractible
import Mathlib.Topology.LocalAtTarget
public import OAI.NumberTheory.Transcendence.Curves.Paths.BasisSpec
public import Mathlib.Analysis.Convex.Contractible
public import OAI.NumberTheory.Transcendence.Curves.Paths.Graph

section
-- merged from OAI.NumberTheory.Transcendence.Curves.Paths.Pieces

/-!
# Transport of bipartite patches

Topological lemmas for splitting patches after pullback, unramified
or with one critical value.
-/

@[expose] public section
noncomputable section
open Set Topology Filter Function
open scoped unitInterval

namespace OAI.NumberTheory.Transcendence.Curves.Bipartite

variable {X Y A B : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Set X}

namespace Parts

def single (ou : IsOpen U) (h : ContractibleSpace U) : Parts U Unit where
  part _ := U
  open_part _ := ou
  contractible _ := h
  unique _ _ := Subsingleton.elim ..
  union := Set.iUnion_const _

def reindex (P : Parts U A) (e : A ≃ B) : Parts U B where
  part j := P.part (e.symm j)
  open_part _ := P.open_part _
  contractible _ := P.contractible _
  unique h h' := e.symm.injective (P.unique h h')
  union := (e.symm.surjective.iUnion_comp P.part).trans P.union

def sigma {s : A → Set X} {β : A → Type} (P : ∀ i, Parts (s i) (β i))
    (u : ∀ {x i j}, x ∈ s i → x ∈ s j → i = j)
    (e : (⋃ i, s i) = U) : Parts U (Σ i, β i) where
  part a := (P a.1).part a.2
  open_part a := (P a.1).open_part a.2
  contractible a := (P a.1).contractible a.2
  unique := by
    rintro x ⟨i, a⟩ ⟨j, b⟩ hx hx'
    obtain rfl : i = j := u ((P i).sub _ hx) ((P j).sub _ hx')
    cases (P i).unique hx hx'
    rfl
  union := by rw [iUnion_sigma]; simp_rw [Parts.union]; exact e

def image (P : Parts U A) {f : X → Y} (h : IsOpenEmbedding f)
    {V : Set Y} (e : f '' U = V) : Parts V A where
  part i := f '' P.part i
  open_part i := h.isOpenMap _ (P.open_part i)
  contractible i :=
    have := P.contractible i
    (h.toIsEmbedding.homeomorphImage _).symm.contractibleSpace
  unique := by
    rintro x i j ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    cases h.injective e
    exact P.unique hz hw
  union := by rw [← image_iUnion, P.union, e]
def prod [ContractibleSpace X] [DiscreteTopology Y] : Parts (univ : Set (X × Y)) Y where
  part y := Prod.snd ⁻¹' {y}
  open_part _ := (isOpen_discrete _).preimage continuous_snd
  contractible y := Homeomorph.contractibleSpace (Y := X) {
    toFun p := p.val.1
    invFun x := ⟨(x, y), rfl⟩
    left_inv p := Subtype.ext (Prod.ext rfl p.property.symm)
    right_inv _ := rfl
    continuous_toFun := continuous_subtype_val.fst
    continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _
  }
  unique h h' := Eq.trans (Eq.symm h) h'
  union := eq_univ_of_forall fun p => mem_iUnion.mpr ⟨p.2, rfl⟩

lemma of_cover [LocallyPathConnectedSpace X] (ou : IsOpen U) (ct : ContractibleSpace U)
    {f : Y → X} (hc : Continuous f) (h : IsCoveringMapOn f U)
    {x} (hx : x ∈ U) :
    Nonempty (Parts (f ⁻¹' U) (Pfiber f x)) := by
  let x' : U := ⟨x, hx⟩
  have := ou.locallyPathConnectedSpace
  have c := h.isCoveringMap_restrictPreimage U
  have := (c x').discreteTopology_fiber
  obtain ⟨e, -⟩ := Covering.trivial_of_simplyConnected c x'
  let r : Pfiber (U.restrictPreimage f) x' ≃ Pfiber f x :=
    { toFun := fun y => ⟨y.val.val, congrArg Subtype.val y.property⟩
      invFun := fun y => ⟨⟨y.val, show f y.val ∈ U by rw [show f y.val = x from y.property]; exact hx⟩,
        Subtype.ext y.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  refine ⟨(prod.reindex r).image ((ou.preimage hc).isOpenEmbedding_subtypeVal.comp
    e.symm.isOpenEmbedding) ?_⟩
  rw [image_comp, image_univ, e.symm.surjective.range_eq, image_univ, Subtype.range_val]

lemma preimage [LocallyPathConnectedSpace X] [Finite A] (P : Parts U A)
    {f : Y → X} (hc : Continuous f) (h : IsCoveringMapOn f U)
    (hf : ∀ x ∈ U, Finite (Pfiber f x)) :
    ∃ B : Type, Finite B ∧ Nonempty (Parts (f ⁻¹' U) B) ∧
      ∀ d, (∀ x ∈ U, Nat.card (Pfiber f x) = d) → Nat.card B = Nat.card A * d := by
  choose x hx using fun a => (P.path a).nonempty
  let Q := fun a => Classical.choice (of_cover (P.open_part a) (P.contractible a) hc
    (h.mono (P.sub a)) (hx a))
  have : ∀ a, Finite (Pfiber f (x a)) := fun a => hf _ (P.sub a (hx a))
  refine ⟨Σ a, Pfiber f (x a), inferInstance,
    ⟨sigma Q (fun h₁ h₂ => P.unique h₁ h₂) (by rw [← preimage_iUnion, P.union])⟩,
    fun d hd => ?_⟩
  let := Fintype.ofFinite A
  rw [Nat.card_sigma]
  simp [hd _ (P.sub _ (hx _)), Nat.card_eq_fintype_card]

end Parts

/-- Contracting into a small piece. -/
lemma contractible_via (f : C(X, Y)) (g : C(Y, X)) [ContractibleSpace Y]
    (h : (ContinuousMap.id X).Homotopic (g.comp f)) : ContractibleSpace X := by
  rw [contractible_iff_id_nullhomotopic]
  obtain ⟨x, e⟩ := ((id_nullhomotopic Y).comp_left f).comp_right g
  exact ⟨x, h.trans e⟩

lemma Parts.of_basin (S : A → Set X)
    (ct : ∀ a, ContractibleSpace (S a))
    (uniq : ∀ {x a b}, x ∈ S a → x ∈ S b → a = b)
    (H : C(I × X, X)) (h0 : ∀ x, H (0, x) = x)
    (h1 : ∀ x, ∃ a, S a ∈ 𝓝 (H (1, x)))
    (stay : ∀ a, ∃ x ∈ S a, H (1, x) ∈ S a) :
    Nonempty (Parts (univ : Set X) A) := by
  choose k hk' using h1
  have hk x := mem_of_mem_nhds (hk' x)
  have endc : Continuous (fun x => H (1, x)) :=
    H.continuous.comp (continuous_const.prodMk continuous_id)
  have kl : IsLocallyConstant k := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [endc.continuousAt (hk' x)] with z hz
    exact uniq (hk z) hz
  let P a := {x | k x = a}
  refine ⟨⟨P, fun a => kl {a}, ?_, fun h h' => Eq.trans (Eq.symm h) h',
    eq_univ_of_forall (fun x => mem_iUnion.mpr ⟨k x, rfl⟩)⟩⟩
  intro a
  obtain ⟨x, hx, hx'⟩ := stay a
  have := ct a
  have spa : S a ⊆ P a := fun _ hy =>
    ((kl.comp_continuous (show Continuous (Subtype.val : S a → X) from continuous_subtype_val)).apply_eq_of_preconnectedSpace
      ⟨_, hy⟩ ⟨x, hx⟩).trans (uniq (hk x) hx')
  have hit (x : P a) : H (1, x) ∈ S a := by have h := hk x.val; rwa [show k x.val = a from x.property] at h
  have maps (p : I × P a) : H (p.1, p.2) ∈ P a := by
    have hc : Continuous (fun t => H (t, p.2)) :=
      H.continuous.comp (continuous_id.prodMk continuous_const)
    exact ((kl.comp_continuous hc).apply_eq_of_preconnectedSpace p.1 1).trans
      (spa (hit p.2))
  let f : C(P a, S a) := ⟨_, (endc.comp continuous_subtype_val).subtype_mk hit⟩
  refine contractible_via f ⟨inclusion spa, continuous_inclusion _⟩ ⟨⟨⟨_,
    (H.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk maps⟩,
      fun x => Subtype.ext (h0 x.val), fun x => rfl⟩⟩

/-- Homotopy lifting across a discriminant for homotopies
stationary near the discriminant. -/
lemma lift_stationary {f : X → Y} {s : Set Y} (hc : Continuous f)
    (hs : IsOpen s) (hf : IsCoveringMapOn f s)
    (h : C(I × X, Y)) (h0 : ∀ x, h (0, x) = f x)
    (hm : ∀ t x, f x ∈ s → h (t, x) ∈ s)
    (hid : ∀ x, f x ∉ s → ∀ᶠ z in 𝓝 x, ∀ t, h (t, z) = f z) :
    ∃ H : C(I × X, X), (∀ x, H (0, x) = x) ∧ (∀ t x, f (H (t, x)) = h (t, x)) ∧
      ∀ t x, f x ∉ s → H (t, x) = x := by
  classical
  have c := hf.isCoveringMap_restrictPreimage s
  let b : C(I × f ⁻¹' s, f ⁻¹' s) := c.liftHomotopy ⟨_, (h.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk
      (fun p => hm _ _ p.2.property)⟩ (.id _) (fun x => Subtype.ext (h0 x))
  have b0 x : b (0, x) = x := c.liftHomotopy_zero ..
  have bl t x : f (b (t, x)) = h (t, x.val) :=
    congrArg Subtype.val (congrFun (c.liftHomotopy_lifts _ (.id _) _) _)
  let H (p : I × X) := if hp : f p.2 ∈ s then (b (p.1, ⟨p.2, hp⟩)).val else p.2
  have cont : Continuous H := by
    refine continuous_iff_continuousAt.mpr fun ⟨t, x⟩ ↦ ?_
    by_cases hx : f x ∈ s
    · exact (IsOpenEmbedding.id.prodMap (hs.preimage hc).isOpenEmbedding_subtypeVal
        ).continuousAt_iff.mp ((continuous_subtype_val.comp b.continuous).continuousAt.congr
          (g := H ∘ Prod.map id Subtype.val) (x := (t, ⟨x, hx⟩))
            (.of_forall fun p ↦ by simp [H, Set.mem_preimage.mp p.2.2]))
    · refine continuous_snd.continuousAt.congr ?_
      filter_upwards [continuous_snd.continuousAt.eventually (hid x hx)] with p hp
      simpa [H] using fun (h' : f p.2 ∈ s) ↦ (congrArg Subtype.val ((c.const_of_comp
        (g := fun t => b (t, ⟨p.2, h'⟩)) (b.continuous.comp (continuous_id.prodMk continuous_const))
        (fun _ _ => Subtype.ext (by simp only [restrictPreimage_coe, bl, hp])) p.1 0).trans
          (b0 _))).symm
  refine ⟨⟨H, cont⟩, fun x ↦ by simp [H, b0], fun t x ↦ ?_, fun t x hx => dite_eq_right hx⟩
  by_cases hx : f x ∈ s
  · exact (congrArg f (dite_eq_left hx)).trans (bl t _)
  · exact (congrArg f (dite_eq_right hx)).trans ((hid x hx).self_of_nhds t).symm

/-- Can shrink into any neighborhood of a, through maps stationary
near a and preserving its complement. -/
def ShrinksTo (a : Y) : Prop :=
  ∀ W ∈ 𝓝 a, ∃ h : C(I × Y, Y),
    (∀ y, h (0, y) = y) ∧ (∀ y, h (1, y) ∈ W) ∧
    (∀ᶠ y in 𝓝 a, ∀ t, h (t, y) = y) ∧
    (∀ y, y ≠ a → ∀ t, h (t, y) ≠ a)

lemma Parts.of_ramified [StronglyLocallyContractibleSpace X] [T2Space X] [T1Space Y]
    {a : Y} (ha : ShrinksTo a) {f : X → Y} (hc : Continuous f) (hf : IsClosedMap f)
    (fin : (f ⁻¹' {a}).Finite) (cv : IsCoveringMapOn f ({a}ᶜ)) :
    Nonempty (Parts (univ : Set X) (Pfiber f a)) := by
  obtain ⟨U, op, disj⟩ := fin.t2_separation
  choose S s using fun x : Pfiber f a =>
    (contractible_basis x.val).mem_iff.mp ((op x).2.mem_nhds (op x).1)
  let K := ⋃ x, interior (S x)
  have w : (f '' Kᶜ)ᶜ ∈ 𝓝 a := by
    refine (hf _ (isOpen_iUnion (fun _ => isOpen_interior)).isClosed_compl).isOpen_compl.mem_nhds ?_
    rintro ⟨x, hx, h⟩
    exact hx (mem_iUnion.mpr ⟨⟨x, h⟩, mem_interior_iff_mem_nhds.mpr (s ⟨x, h⟩).1.1⟩)
  obtain ⟨h, h0, h1, hid, hm⟩ := ha _ w
  obtain ⟨H, H0, l, id⟩ := lift_stationary hc (isClosed_singleton.isOpen_compl) cv
    ⟨_, h.continuous.comp (continuous_fst.prodMk (hc.comp continuous_snd))⟩
    (fun x => h0 _) (fun t x hx => hm _ hx t)
    (fun x hx => hc.continuousAt.eventually
      ((show f x = a from not_not.mp hx).symm ▸ hid))
  refine of_basin S (fun _ => (s _).1.2) ?_ H H0 ?_ ?_
  · intro x b c hb hc
    refine Subtype.ext (by_contra fun ne =>
      Set.disjoint_left.mp (disj b.property c.property ne) ((s b).2 hb) ((s c).2 hc))
  · intro x
    have : H (1, x) ∈ K := by
      by_contra hn
      exact h1 (f x) ⟨_, hn, l 1 x⟩
    obtain ⟨z, hz⟩ := mem_iUnion.mp this
    exact ⟨z, mem_interior_iff_mem_nhds.mp hz⟩
  · intro z
    have hz := mem_of_mem_nhds (s z).1.1
    exact ⟨z, hz, by rw [id 1 z (not_not.mpr z.property)]; exact hz⟩

lemma shrinks_convex {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set V} (hs : Convex ℝ s) (a : s) : ShrinksTo a := by
  intro W hW
  obtain ⟨ε, he, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hW
  have d (x : s) : 0 < max ε (dist x a) := he.trans_le (le_max_left ..)
  let k (p : I × s) := 1 - p.1 * (1 - ε / max ε (dist p.2 a))
  have kp (p : I × s) : 0 < k p ∧ k p ≤ 1 := by
    constructor <;> nlinarith [p.1.2.1, p.1.2.2, (div_le_one (d p.2)).mpr (le_max_left ..),
      div_pos he (d p.2)]
  have kc : Continuous k := by fun_prop (disch := exact fun p ↦ (d p.2).ne')
  let h : C(I × s, s) := ⟨fun p ↦ ⟨AffineMap.lineMap a.1 p.2.1 (k p),
    hs.lineMap_mem a.2 p.2.2 ⟨(kp p).1.le, (kp p).2⟩⟩, by fun_prop⟩
  have dist_eq t y : dist (h (t, y)) a = k (t, y) * dist y a := by
    simp [h, Subtype.dist_eq, dist_lineMap_left, abs_of_pos (kp _).1, dist_comm]
  refine ⟨h, fun y ↦ Subtype.ext (by simp [h, k]), fun y ↦ sub ?_, ?_, fun y ne t ↦ ?_⟩
  · rw [Metric.mem_closedBall, dist_eq]
    simpa [k, div_mul_eq_mul_div, mul_div_assoc] using
      mul_le_of_le_one_right he.le (div_le_one_of_le₀ (le_max_right ε (dist y a)) (d y).le)
  · filter_upwards [Metric.closedBall_mem_nhds a he] with y hy t
    exact Subtype.ext (by simp [h, k, max_eq_left (Metric.mem_closedBall.mp hy), he.ne'])
  · rw [← dist_pos, dist_eq]
    exact mul_pos (kp _).1 (dist_pos.mpr ne)

lemma Parts.ramified_convex [StronglyLocallyContractibleSpace X] [T2Space X]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set V} (hs : Convex ℝ s) (op : IsOpen s) {a : V} (ha : a ∈ s)
    {f : X → V} (hc : Continuous f) (hf : IsClosedMap f)
    (fin : (f ⁻¹' {a}).Finite) (cv : IsCoveringMapOn f (s \ {a})) :
    ∃ B : Type, Finite B ∧ Nonempty (Parts (f ⁻¹' s) B) := by
  let x : s := ⟨a, ha⟩
  have hfin : ((s.restrictPreimage f) ⁻¹' {x}).Finite := by
    apply (fin.preimage Subtype.val_injective.injOn).subset
    intro y hy
    exact congrArg Subtype.val hy
  have := (op.preimage hc).stronglyLocallyContractibleSpace
  obtain ⟨P⟩ := of_ramified (shrinks_convex hs x)
    hc.restrictPreimage (hf.restrictPreimage s) hfin
    ((cv.restrictPreimage s).mono (fun y hy => ⟨y.property, fun h => hy (Subtype.ext h)⟩))
  exact ⟨_, hfin, ⟨P.image (op.preimage hc).isOpenEmbedding_subtypeVal (by rw [image_univ, Subtype.range_val])⟩⟩

end OAI.NumberTheory.Transcendence.Curves.Bipartite
end
end

end

/-!
# A slit partition of the punctured complex plane

Applied to finite étale covers of punctured lines and to finite projections of
smooth curves. The ramified variant uses whole vertical strips as the second
open of the bipartite splitting. Explicit positive generators in the base case.
-/

@[expose] public section
noncomputable section
open Function Set Topology

namespace OAI.NumberTheory.Transcendence.Curves.Bipartite

variable {α : Type}

/-- Multiplication by nonzero `c` yields coordinates in which the punctures are
`2d`-separated horizontally. -/
structure Cuts (p : α → ℂ) where
  c : ℂ
  c_ne : c ≠ 0
  d : ℝ
  pos : 0 < d
  sep : ∀ i j, i ≠ j → 2 * d ≤ dist (c*p i).re (c*p j).re

namespace Cuts

variable {p : α → ℂ}

lemma exists_cuts [Finite α] (h : Injective p) : Nonempty (Cuts p) := by
  let bad : α × α → ℝ := fun (i, j) => (p i - p j).re / (p i - p j).im
  obtain ⟨r, hr⟩ := (finite_range bad).exists_notMem
  let c : ℂ := ⟨1, r⟩
  have hc (i j : α) (ne : i ≠ j) : (c*p i).re ≠ (c*p j).re := by
    intro he
    have : (c*(p i - p j)).re = 0 := by rw [mul_sub, Complex.sub_re, he, sub_self]
    rw [Complex.mul_re, show c.re = 1 from rfl, show c.im = r from rfl, one_mul,
      sub_eq_zero] at this
    have hi : (p i - p j).im ≠ 0 := by
      intro e
      rw [e, mul_zero] at this
      exact ne (h (sub_eq_zero.mp (Complex.ext this e)))
    exact hr ⟨(i, j), (div_eq_iff hi).mpr this⟩
  have : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → 2*d ≤ dist (c*p i).re (c*p j).re := by
    simp only [Filter.eventually_all]
    intro i j ne
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (half_pos (dist_pos.mpr (hc i j ne))))] with d hd
    linarith
  obtain ⟨d, hd, se⟩ := (Filter.Eventually.and (show ∀ᶠ d : ℝ in 𝓝[>] 0, 0<d from self_mem_nhdsWithin) this).exists
  refine ⟨c, ?_, d, hd, se⟩
  exact fun e => one_ne_zero (show (1 : ℝ) = 0 from congrArg Complex.re e)

variable (C : Cuts p)

def X : ℂ →L[ℝ] ℝ := Complex.reCLM.comp (C.c • ContinuousLinearMap.id ℝ ℂ)
def Y : ℂ →L[ℝ] ℝ := Complex.imCLM.comp (C.c • ContinuousLinearMap.id ℝ ℂ)

def xy (x y : ℝ) : ℂ := (x + y * Complex.I) / C.c

@[simp] lemma X_xy (x y) : C.X (C.xy x y) = x := by
  change (C.c * (_ / C.c)).re = _
  simp [mul_div_cancel₀ _ C.c_ne]
@[simp] lemma Y_xy (x y) : C.Y (C.xy x y) = y := by
  change (C.c * (_ / C.c)).im = _
  simp [mul_div_cancel₀ _ C.c_ne]

@[fun_prop] lemma continuous_xy {Z : Type} [TopologicalSpace Z] {x y : Z → ℝ}
    (hx : Continuous x) (hy : Continuous y) : Continuous (fun z => C.xy (x z) (y z)) := by
  unfold xy
  fun_prop

lemma ext {z w} (hx : C.X z = C.X w) (hy : C.Y z = C.Y w) : z = w :=
  mul_left_cancel₀ C.c_ne (Complex.ext hx hy)

def slit : Set ℂ := {z | ∀ i, C.X z = C.X (p i) → C.Y z < C.Y (p i)}

lemma slit_sub : C.slit ⊆ (range p)ᶜ := by
  rintro _ hz ⟨i, rfl⟩
  exact lt_irrefl _ (hz i rfl)

lemma open_slit [Finite α] : IsOpen C.slit := by
  simp only [slit, imp_iff_not_or, ofPred_forall, ofPred_or]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_ne.preimage C.X.continuous).union (isOpen_gt' _ |>.preimage C.Y.continuous)

open unitInterval in
lemma slit_vert [Finite α] {S : Set ℝ} [ContractibleSpace S] :
    ContractibleSpace ↥(C.slit ∩ (C.X ⁻¹' S)) := by
  obtain ⟨m, hm⟩ := (finite_range fun i => C.Y (p i)).bddBelow
  obtain ⟨y, hy⟩ := exists_lt m
  have hy' (i) : y < C.Y (p i) := hy.trans_le (hm ⟨i, rfl⟩)
  let D := C.slit ∩ C.X ⁻¹' S
  let f : C(D, S) := ⟨fun z => ⟨_, z.property.2⟩, by fun_prop⟩
  let g : C(S, D) := ⟨fun x => ⟨C.xy x y, fun i _ => by simpa using hy' i,
    show C.X _ ∈ S by rw [X_xy]; exact x.property⟩, by fun_prop⟩
  let h : I × D → ℂ := fun q =>
    C.xy (C.X q.2) ((1-q.1.val) • C.Y q.2 + q.1.val • y)
  have hm' (q) : h q ∈ D := by
    constructor
    · intro i e
      simp only [h, X_xy] at e
      simp only [h, Y_xy]
      rw [← mem_Iio]
      exact convex_Iio _ (mem_Iio.mpr (q.2.property.1 i e)) (mem_Iio.mpr (hy' i)) (sub_nonneg.mpr q.1.2.2) q.1.2.1 (by ring)
    · simpa [h] using q.2.property.2
  refine contractible_via f g ⟨⟨⟨_, Continuous.subtype_mk (by unfold h; fun_prop) hm'⟩, ?_, ?_⟩⟩
  · intro z
    apply Subtype.ext
    apply C.ext <;> simp [h]
  · intro z
    apply Subtype.ext
    simp [h, g, f]

def slitParts [Finite α] : Parts C.slit Unit :=
  Parts.single C.open_slit (by
    have := (convex_univ (𝕜:=ℝ)).contractibleSpace (univ_nonempty (α:=ℝ))
    have h := C.slit_vert (S:=univ)
    rwa [preimage_univ, inter_univ] at h)

def strip (i : α) := C.X ⁻¹' Metric.ball (C.X (p i)) C.d

lemma convex_strip (i) : Convex ℝ (C.strip i) :=
  (convex_ball ..).linear_preimage C.X.toLinearMap

lemma open_strip (i) : IsOpen (C.strip i) := Metric.isOpen_ball.preimage C.X.continuous

lemma mem_strip {z i} (hx : C.X z = C.X (p i)) : z ∈ C.strip i := by
  rw [strip, mem_preimage, hx]
  exact Metric.mem_ball_self C.pos

lemma strip_unique {z i j} (hi : z ∈ C.strip i) (hj : z ∈ C.strip j) : i = j := by
  by_contra ne
  have he : 2*C.d ≤ dist (C.X (p i)) (C.X (p j)) := C.sep i j ne
  rw [strip, mem_preimage, Metric.mem_ball] at hi hj
  rw [dist_comm] at hi
  linarith [dist_triangle (C.X (p i)) (C.X z) (C.X (p j))]

lemma strip_sub (i) : C.strip i \ {p i} ⊆ (range p)ᶜ := by
  rintro _ ⟨h, n⟩ ⟨j, rfl⟩
  cases C.strip_unique h (C.mem_strip rfl)
  exact n rfl

lemma strip_slit {z i} (hi : z ∈ C.strip i)
    (h : C.X z = C.X (p i) → C.Y z < C.Y (p i)) : z ∈ C.slit := by
  intro j hx
  cases C.strip_unique hi (C.mem_strip hx)
  exact h hx

lemma slit_or_strip (z) : z ∈ C.slit ∨ z ∈ ⋃ i, C.strip i :=
  or_iff_not_imp_right.mpr fun h i hx => (h (mem_iUnion.mpr ⟨i, C.mem_strip hx⟩)).elim

def stripParts [Finite α] : Parts (C.slit ∩ ⋃ i, C.strip i) α where
  part i := C.slit ∩ C.strip i
  open_part i := C.open_slit.inter (C.open_strip i)
  contractible i := by
    have := (convex_ball (C.X (p i)) C.d).contractibleSpace ⟨_, Metric.mem_ball_self C.pos⟩
    exact C.slit_vert
  unique hi hj := C.strip_unique hi.2 hj.2
  union := (inter_iUnion ..).symm

def spike (i) := C.strip i ∩ C.Y ⁻¹' Ioi (C.Y (p i))

lemma convex_spike (i) : Convex ℝ (C.spike i) :=
  (C.convex_strip i).inter ((convex_Ioi _).linear_preimage C.Y.toLinearMap)
lemma open_spike (i) : IsOpen (C.spike i) :=
  (C.open_strip i).inter (isOpen_Ioi.preimage C.Y.continuous)

def spikes := ⋃ i, C.spike i

lemma spikes_sub : C.spikes ⊆ (range p)ᶜ := by
  refine iUnion_subset fun i z hz => C.strip_sub i ⟨hz.1, ?_⟩
  rintro (rfl : z = p i)
  exact lt_irrefl (C.Y (p i)) hz.2

lemma slit_or_spikes {z} (hz : z ∈ (range p)ᶜ) : z ∈ C.slit ∨ z ∈ C.spikes := by
  refine or_iff_not_imp_right.mpr fun h i hx => lt_of_le_of_ne
    (not_lt.mp fun lt => h (mem_iUnion.mpr ⟨i, C.mem_strip hx, lt⟩))
    fun e => hz ⟨i, (C.ext hx e).symm⟩

def lip (i : α) (right : Bool) :=
  C.spike i ∩ C.X ⁻¹' ((if right then Ioi else Iio) (C.X (p i)))

lemma lip_nonempty (i b) : (C.lip i b).Nonempty := by
  refine ⟨C.xy (C.X (p i) + if b then C.d/2 else -C.d/2) (C.Y (p i)+1), ?_⟩
  cases b <;> simp [lip, spike, strip, Metric.mem_ball, abs_of_pos C.pos] <;>
    repeat' first | constructor | linarith [C.pos]

lemma convex_lip (i b) : Convex ℝ (C.lip i b) := by
  refine (C.convex_spike i).inter (Convex.linear_preimage ?_ C.X.toLinearMap)
  split
  · exact convex_Ioi _
  · exact convex_Iio _

lemma open_lip (i b) : IsOpen (C.lip i b) := by
  refine (C.open_spike i).inter (IsOpen.preimage C.X.continuous ?_)
  split
  · exact isOpen_Ioi
  · exact isOpen_Iio

def spikeParts : Parts C.spikes α where
  part := C.spike
  open_part := C.open_spike
  contractible i := (C.convex_spike i).contractibleSpace
    ((C.lip_nonempty i true).mono inter_subset_left)
  unique hi hj := C.strip_unique hi.1 hj.1
  union := rfl

def lipParts : Parts (C.slit ∩ C.spikes) (α × Bool) where
  part e := C.lip e.1 e.2
  open_part e := C.open_lip e.1 e.2
  contractible e := (C.convex_lip e.1 e.2).contractibleSpace (C.lip_nonempty ..)
  unique := by
    rintro z ⟨i, b⟩ ⟨j, c⟩ hi hj
    obtain rfl : i=j := C.strip_unique hi.1.1 hj.1.1
    cases b <;> cases c
    · rfl
    · exact (lt_asymm (a:=C.X z) (b:=C.X (p i)) hi.2 hj.2).elim
    · exact (lt_asymm (a:=C.X z) (b:=C.X (p i)) hj.2 hi.2).elim
    · rfl
  union := by
    apply Subset.antisymm
    · refine iUnion_subset ?_
      rintro ⟨i, b⟩ z ⟨h, hb⟩
      refine ⟨C.strip_slit h.1 (fun hx => ?_), mem_iUnion.mpr ⟨i, h⟩⟩
      cases b <;> simp [hx] at hb
    · rintro z ⟨h, k⟩
      obtain ⟨i, m⟩ := mem_iUnion.mp k
      rcases lt_trichotomy (C.X z) (C.X (p i)) with l|e|g
      · exact mem_iUnion.mpr ⟨(i, false), m, l⟩
      · exact (lt_asymm (h i e) m.2).elim
      · exact mem_iUnion.mpr ⟨(i, true), m, g⟩

end Cuts

def Parts.subtype {X : Type} [TopologicalSpace X] {s U : Set X}
    (P : Parts U α) (h : U ⊆ s) : Parts ((Subtype.val : s → X) ⁻¹' U) α where
  part i := Subtype.val ⁻¹' P.part i
  open_part i := (P.open_part i).preimage continuous_subtype_val
  contractible i := by
    have := P.contractible i
    exact Homeomorph.contractibleSpace (Y:=P.part i) {
      toFun z := ⟨z.val.val, z.property⟩
      invFun z := ⟨⟨z.val, h (P.sub i z.property)⟩, z.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop
    }
  unique hi hj := P.unique hi hj
  union := by rw [← preimage_iUnion, P.union]

namespace Cuts

variable {p : α → ℂ} (C : Cuts p)

def split [Finite α] :
    Split ((Subtype.val : ↥(range p)ᶜ → ℂ) ⁻¹' C.slit) (Subtype.val ⁻¹' C.spikes)
      Unit α (α × Bool) where
  left := C.slitParts.subtype C.slit_sub
  right := C.spikeParts.subtype C.spikes_sub
  band := C.lipParts.subtype (inter_subset_left.trans C.slit_sub)
  cover z := C.slit_or_spikes z.property

def treeSet : Set (α × Bool) := {e | e.2 = false}

def lab : ↥((treeSet (α:=α))ᶜ) ≃ α where
  toFun e := e.val.1
  invFun i := ⟨(i, true), show true ≠ false by decide⟩
  left_inv := by
    rintro ⟨⟨i, _|_⟩, h⟩
    · exact (h rfl).elim
    · rfl
  right_inv _ := rfl

lemma tree [Finite α] : Tree C.split.l C.split.r treeSet := by
  have el : C.split.l = fun _ => .inl () := rfl
  have er : C.split.r = fun e => .inr e.1 := by
    funext e
    rw [Split.r]
    apply congrArg
    apply C.split.right.unique (C.split.right.idx_mem _)
    exact (C.split.point e).property.1
  rw [el, er]
  constructor
  · intro P h
    have h' : ∀ a, P (.inl ()) ↔ P a
      | .inl _ => Iff.rfl
      | .inr i => h (i, false) rfl
    intro a _ b _
    exact ((h' a).symm.trans (h' b)).mp
  · intro G inst f
    obtain ⟨g⟩ := inst
    refine ⟨Sum.elim (fun _ => g) (fun i => f (i, false) g), ?_⟩
    rintro ⟨i, b⟩ (rfl : b = false)
    rfl

open unitInterval

private lemma upper_arc {x : ℝ} (hx : Real.pi/2<x) (hk : x<2*Real.pi+Real.pi/2)
    (h : Real.cos x = 0) : Real.sin x < 0 := by
  rcases lt_trichotomy x (Real.pi + Real.pi/2) with l|rfl|g
  · exact ((Real.cos_neg_of_pi_div_two_lt_of_lt hx l).ne h).elim
  · simp [Real.sin_add]
  · have : 0 < Real.cos (x-2*Real.pi) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    simp [h] at this

lemma circle (i : α) {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : ℂ) (y : ↥(range p)ᶜ) (q : Path y y) (a : I),
      u ≠ 0 ∧ ‖u‖ < ε ∧
      (∀ t, (q t : ℂ) = p i + u * Complex.exp (2*Real.pi*Complex.I*(t : ℝ))) ∧
      (q 0 : ℂ) ∈ C.lip i true ∧ (q a : ℂ) ∈ C.lip i false ∧
      (∀ t ≤ a, (q t : ℂ) ∈ C.spikes) ∧
      (∀ t, a ≤ t → (q t : ℂ) ∈ C.slit) := by
  have hc := norm_pos_iff.mpr C.c_ne
  obtain ⟨r, hr, h⟩ := exists_between (lt_min C.pos (mul_pos hε hc))
  let θ (t : I) := Real.pi/4 + 2*Real.pi*t.val
  let e (x : ℝ) := Complex.exp (x * Complex.I)
  let u := (r/C.c : ℂ) * e (Real.pi/4)
  let z (t : I) := p i + u * Complex.exp (2*Real.pi*Complex.I*(t : ℝ))
  have zz (t) : C.c * z t = C.c * p i + r * e (θ t) := by
    unfold z u θ e
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    push_cast
    field_simp [C.c_ne]
  have x (t) : C.X (z t) = C.X (p i) + r*Real.cos (θ t) := by
    change (C.c * z t).re = (C.c * p i).re + _
    rw [zz]
    simp [e, Complex.exp_ofReal_mul_I_re]
  have y (t) : C.Y (z t) = C.Y (p i) + r*Real.sin (θ t) := by
    change (C.c * z t).im = (C.c * p i).im + _
    rw [zz]
    simp [e, Complex.exp_ofReal_mul_I_im]
  have hs (t) : z t ∈ C.strip i := by
    rw [strip, mem_preimage, Metric.mem_ball, x, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le (Real.abs_cos_le_one _)).trans_lt (lt_min_iff.mp h).1
  let a : I := ⟨1/4, by constructor <;> norm_num⟩
  have ta : θ a = 3*Real.pi/4 := by simp [θ, a]; ring
  have t0 : θ 0 = Real.pi/4 := by simp [θ]
  have inc : Monotone θ := fun _ _ h => by unfold θ; gcongr
  have hp := Real.pi_pos
  have sp (t) (ht : t ≤ a) : z t ∈ C.spike i := by
    refine ⟨hs _, show _ < C.Y _ from ?_⟩
    rw [y, lt_add_iff_pos_right]
    exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi
      (by linarith [inc (show 0 ≤ t from nonneg t)]) (by linarith [inc ht]))
  have spikes (t) (ht : t ≤ a) : z t ∈ C.spikes := mem_iUnion.mpr ⟨_, sp t ht⟩
  have slit (t) (ht : a ≤ t) : z t ∈ C.slit := by
    refine C.strip_slit (hs _) ?_
    rw [x, y, add_eq_left, mul_eq_zero, or_iff_right hr.ne', add_lt_iff_neg_left]
    intro hx
    apply mul_neg_of_pos_of_neg hr
    refine upper_arc (by linarith [inc ht]) ((inc (show t ≤ 1 from le_one t)).trans_lt ?_) hx
    simp [θ]
    linarith
  have m (t) : z t ∈ (range p)ᶜ := (le_total t a).elim
    (fun ht => C.spikes_sub (spikes t ht)) (fun ht => C.slit_sub (slit t ht))
  have n : ‖u‖ = r / ‖C.c‖ := by
    unfold u e
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I]
    simp [abs_of_pos hr]
  refine ⟨u, ⟨_, m 0⟩,
    ⟨⟨fun t => ⟨_, m t⟩, by unfold z; fun_prop⟩, rfl, Subtype.ext (show z 1 = z 0 by simp [z])⟩,
    a, norm_pos_iff.mp (n.symm ▸ div_pos hr hc), ?_, fun _ => rfl,
    ⟨sp 0 (nonneg a), show C.X (p i) < C.X (z 0) from ?_⟩,
    ⟨sp a le_rfl, show C.X (z a) < C.X (p i) from ?_⟩,
    spikes, slit⟩
  · rw [n, div_lt_iff₀ hc]
    exact (lt_min_iff.mp h).2
  · rw [x, t0, lt_add_iff_pos_right]
    exact mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  · rw [x, ta, add_lt_iff_neg_left]
    exact mul_neg_of_pos_of_neg hr (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith))

open Path.Homotopic.Quotient

lemma subdivide {Z : Type} [TopologicalSpace Z] (b : PathBasis Z α)
    {x y : Z} (q : Path x y) (a : I) :
    b.equiv (.mk q) = b.equiv (.mk (q.subpath a 1)) * b.equiv (.mk (q.subpath 0 a)) := by
  rw [← b.equiv_trans, ← mk_trans,
    eq.mpr ⟨Path.Homotopy.subpathTransSubpath ..⟩, Path.subpath_zero_one]
  exact (b.equiv_cast ..).symm

include C in
lemma positive [Finite α] :
    ∃ b : PathBasis ↥(range p)ᶜ α, ∀ x i, PositiveAround (p i) (b.gen x i) := by
  obtain ⟨b, hb₁, hb₂⟩ := Split.tree_basis C.tree lab
  refine ⟨b, fun x i ε hε => ?_⟩
  obtain ⟨u, y, q, a, ne, lt, e, r, l, h, g⟩ := C.circle i hε
  refine ⟨u, y, b.refPath x y, q, ne, lt, e, b.equiv.injective ?_⟩
  rw [b.equiv_gen, b.equiv_trans, b.equiv_symm, b.equiv_trans, b.equiv_refPath,
    inv_one, one_mul, mul_one, subdivide b q a, hb₁, one_mul,
    hb₂ (e:=(i, true)) (e':=(i, false)) _ _ r l]
  · simp [Split.canonical, treeSet]
    rfl
  · rw [Path.range_subpath_of_le _ _ _ (nonneg a)]
    rintro _ ⟨t, ht, rfl⟩
    exact h t ht.2
  · rw [Path.range_subpath_of_le _ _ _ (le_one a)]
    rintro _ ⟨t, ht, rfl⟩
    exact g t ht.1

end Cuts

variable {X : Type} [TopologicalSpace X] {f : X → ℂ}

theorem rank_cover [ConnectedSpace X] (s : Finset ℂ)
    (hc : Continuous f) (hm : ∀ x, f x ∉ s) (h : IsCoveringMapOn f (s:Set ℂ)ᶜ)
    (hf : ∀ z ∉ s, Finite (Pfiber f z))
    (d) (hd : ∀ z ∉ s, Nat.card (Pfiber f z) = d) :
    ∃ α : Type, Finite α ∧ Nonempty (PathBasis X α) ∧
      0 < d ∧ Nat.card α + d = 1 + d*s.card := by
  let p := (Subtype.val : s → ℂ)
  have e : range p = ↑s := Subtype.range_val
  obtain ⟨C⟩ := Cuts.exists_cuts (p:=p) Subtype.val_injective
  have pull {A : Type} [Finite A] {U : Set ℂ} (P : Parts U A) (sub : U ⊆ (range p)ᶜ) :
      ∃ B : Type, Finite B ∧ Nonempty (Parts (f ⁻¹' U) B) ∧
        Nat.card B = Nat.card A * d := by
    rw [e] at sub
    obtain ⟨B, h₁, h₂, g⟩ := P.preimage hc (h.mono sub) (fun z hz => hf z (sub hz))
    exact ⟨B, h₁, h₂, g d fun z hz => hd z (sub hz)⟩
  obtain ⟨_, _, ⟨L⟩, l⟩ := pull C.slitParts C.slit_sub
  obtain ⟨_, _, ⟨R⟩, r⟩ := pull C.spikeParts C.spikes_sub
  obtain ⟨_, _, ⟨M⟩, m⟩ := pull C.lipParts (inter_subset_left.trans C.slit_sub)
  obtain ⟨β, n, b, k⟩ := Split.rank {
    left:=L, right:=R, band:=M,
    cover:=fun x => by exact C.slit_or_spikes (by rw [e]; exact hm x)}
  refine ⟨β, n, b, ?_, ?_⟩
  · obtain ⟨x⟩ := (inferInstance : Nonempty X)
    rw [← hd _ (hm x)]
    exact Nat.card_pos_iff.mpr ⟨⟨x, rfl⟩, hf _ (hm x)⟩
  · rw [l, r, m] at k
    simp [Nat.card_eq_fintype_card] at k ⊢
    linarith

theorem split_ramified [T2Space X] [StronglyLocallyContractibleSpace X]
    (s : Finset ℂ) (hc : Continuous f) (hf : IsClosedMap f)
    (fin : ∀ z, (f ⁻¹' {z}).Finite) (h : IsCoveringMapOn f (s:Set ℂ)ᶜ) :
    ∃ (U V : Set X) (A B E : Type), Finite A ∧ Finite B ∧ Finite E ∧
      Nonempty (Split U V A B E) := by
  let p := (Subtype.val : s → ℂ)
  have e : range p = ↑s := Subtype.range_val
  rw [←e] at h
  obtain ⟨C⟩ := Cuts.exists_cuts (p:=p) Subtype.val_injective
  obtain ⟨A, m, ⟨L⟩, -⟩ := C.slitParts.preimage hc (h.mono C.slit_sub) (fun z _ => fin z)
  obtain ⟨E, n, ⟨M⟩, -⟩ := C.stripParts.preimage hc
    (h.mono (inter_subset_left.trans C.slit_sub)) (fun z _ => fin z)
  choose B g P using fun i => Parts.ramified_convex (C.convex_strip i) (C.open_strip i)
    (C.mem_strip rfl) hc hf (fin _) (h.mono (C.strip_sub i))
  exact ⟨_, _, A, Σ i, B i, E, m, inferInstance, n, ⟨{
    left := L
    right := Parts.sigma (fun i => Classical.choice (P i))
      (fun hi hj => C.strip_unique hi hj) (preimage_iUnion ..).symm
    band := M
    cover := fun x => C.slit_or_strip (f x)
  }⟩⟩

theorem assemblyStepFreeLine : FreeLine := by
  constructor
  intro α _ s p hs
  subst s
  obtain ⟨C⟩ := Cuts.exists_cuts p.injective
  exact C.positive

end OAI.NumberTheory.Transcendence.Curves.Bipartite
