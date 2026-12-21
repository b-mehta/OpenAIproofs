/- This file was written for this repository. -/
module

public import OAI.NumberTheory.Vojta.Geometry.Birational.Strata

/-!
# One blowup of the deepest stratum

Base-changing a blowup to a chart gives a chart upstairs: the chart-local labels become their
strict transforms, the exceptional divisor joins the global labels. When the centre is the set of
points with the most chart-local labels, that number drops.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing Scheme.IdealSheafData Limits AffineSpace

namespace OAI.NumberTheory.Vojta.Geometry.Strata

variable {k : Type} [Field k] {X : Scheme.{0}} {π : X ⟶ Sp k} {T : Set X} {ε : Type}
  [Finite ε] {E : ε → X.IdealSheafData}

lemma span_mul_quotBy {R : Type*} [CommRing R] [IsDomain R] {a b : R} (ha : a ≠ 0) :
    (Ideal.span {a * b}).quotBy (Ideal.span {a}) = Ideal.span {b} := by
  ext x
  rw [Ideal.mem_quotBy_span_singleton, Ideal.mem_span_singleton, Ideal.mem_span_singleton,
    mul_comm x, mul_dvd_mul_iff_left ha]

lemma span_self_quotBy {R : Type*} [CommRing R] (a : R) :
    (Ideal.span {a}).quotBy (Ideal.span {a}) = ⊤ :=
  eq_top_iff.mpr fun _ _ => Ideal.mem_quotBy_span_singleton.mpr
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self a))

/-- Labels after blowing up: the exceptional divisor and the pulled-back old labels. -/
def newE (E : ε → X.IdealSheafData) {X' : Scheme.{0}} (f : X' ⟶ X) (C : X.IdealSheafData) :
    Option ε → X'.IdealSheafData
  | none => C.comap f
  | some j => (E j).comap f

variable {X' : Scheme.{0}} {f : X' ⟶ X} {C : X.IdealSheafData}

/-- Strict transforms of the chart-local labels, the exceptional divisor and the pulled-back
global labels, on the base change of the blowup to a chart. -/
def upFamily (C : X.IdealSheafData) (c : Chart π T E) (f : X' ⟶ X) :
    c.ι ⊕ Option ε → (pullback c.p f).IdealSheafData
  | .inl i => ((c.W i).comap (pullback.fst c.p f)).quotBy
      ((C.comap c.p).comap (pullback.fst c.p f))
  | .inr none => (C.comap c.p).comap (pullback.fst c.p f)
  | .inr (some j) => ((E j).comap c.p).comap (pullback.fst c.p f)

namespace Chart

variable (c : Chart π T E)

lemma noeth : IsLocallyNoetherian c.U := by
  have := c.snc.smooth
  exact LocallyOfFiniteType.isLocallyNoetherian (c.p ≫ π)

lemma blU (bl : C.IsBlowup f) : (C.comap c.p).IsBlowup (pullback.fst c.p f) :=
  bl.baseChangeFlat (IsPullback.of_hasPullback c.p f).flip

lemma noeth_up (bl : C.IsBlowup f) : IsLocallyNoetherian (pullback c.p f) := by
  have := c.noeth
  have := (c.blU bl).proper (C.comap c.p).fg
  have := c.snc.smooth
  exact LocallyOfFiniteType.isLocallyNoetherian (pullback.fst c.p f ≫ c.p ≫ π)

lemma mem_W_of_mem (hK : C.comap c.p = ⨆ i, c.W i) {y : c.U}
    (hy : y ∈ (C.comap c.p).support) (i : c.ι) : y ∈ (c.W i).support := by
  rw [hK, support_iSup] at hy
  exact TopologicalSpace.Closeds.mem_iInf.mp hy i

/-- Off the centre, the upstairs labels are the pulled-back chart labels. -/
lemma sncAt_up_off (bl : C.IsBlowup f) (y' : ↥(pullback c.p f))
    (hy : pullback.fst c.p f y' ∉ (C.comap c.p).support) :
    (pullback.fst c.p f ≫ c.p ≫ π).SNCAt y' (upFamily C c f) := by
  have := c.noeth
  have := c.noeth_up bl
  have blU := c.blU bl
  have hs : (pullback.fst c.p f).SmoothAt y' := (blU.etaleAt hy).smoothAt
  have h0 := (c.snc.sncAt (pullback.fst c.p f y')).precomp hs
  have htop : ((C.comap c.p).comap (pullback.fst c.p f)).stalk y' = ⊤ := by
    rw [stalk_comap, not_ne_iff.mp ((mem_support_iff_stalk_ne_top _).not.mp hy), Ideal.map_top]
  have hnone : y' ∉ (upFamily C c f (.inr none)).support := fun h =>
    (mem_support_iff_stalk_ne_top _).mp h htop
  let e : Scheme.Hom.active y' (upFamily C c f) → c.ι ⊕ ε := fun s => match s with
    | ⟨.inl i, _⟩ => .inl i
    | ⟨.inr (some j), _⟩ => .inr j
    | ⟨.inr none, hs⟩ => (hnone hs).elim
  refine h0.of_stalk_eq (fun s => (upFamily C c f s).fg.fgAt y') (e := e) ?_ ?_
  · rintro ⟨(i | (_ | j)), hs⟩ ⟨(i' | (_ | j')), hs'⟩ he
    all_goals first | exact (hnone hs).elim | exact (hnone hs').elim | skip
    · simp only [e, Sum.inl.injEq] at he
      subst he
      rfl
    · simp [e] at he
    · simp [e] at he
    · simp only [e, Sum.inr.injEq] at he
      subst he
      rfl
  · rintro ⟨(i | (_ | j)), hs⟩
    · change (((c.W i).comap _).quotBy _).stalk y' = ((c.W i).comap _).stalk y'
      rw [stalk_quotBy _ blU.isCartier.fg, htop, Ideal.quotBy_top]
    · exact (hnone hs).elim
    · rfl

open Classical in
/-- Over the centre: coordinates upstairs and the stalks of the upstairs labels. -/
lemma coords_on (bl : C.IsBlowup f) (hK : C.comap c.p = ⨆ i, c.W i)
    (y' : ↥(pullback c.p f)) (hy : pullback.fst c.p f y' ∈ (C.comap c.p).support) :
    ∃ (i1 : c.ι) (w : Scheme.Hom.active (pullback.fst c.p f y')
        (Sum.elim c.W fun j => (E j).comap c.p) → (pullback c.p f).Os y'),
      (pullback.fst c.p f ≫ c.p ≫ π).Coord y' w ∧
      (upFamily C c f (.inr none)).stalk y' =
        Ideal.span {w ⟨.inl i1, c.mem_W_of_mem hK hy i1⟩} ∧
      (∀ i, (upFamily C c f (.inl i)).stalk y' =
        if i = i1 then ⊤ else Ideal.span {w ⟨.inl i, c.mem_W_of_mem hK hy i⟩}) ∧
      (∀ j (hj : pullback.fst c.p f y' ∈ ((E j).comap c.p).support),
        (upFamily C c f (.inr (some j))).stalk y' = Ideal.span {w ⟨.inr j, hj⟩}) ∧
      (∀ j, pullback.fst c.p f y' ∉ ((E j).comap c.p).support →
        (upFamily C c f (.inr (some j))).stalk y' = ⊤) := by
  classical
  have := c.noeth
  have blU := c.blU bl
  have hyW := c.mem_W_of_mem hK hy
  obtain ⟨z, hz, ez⟩ := (c.snc.sncAt (pullback.fst c.p f y')).coord
  let e0 : c.ι → Scheme.Hom.active (pullback.fst c.p f y')
      (Sum.elim c.W fun j => (E j).comap c.p) := fun i => ⟨.inl i, hyW i⟩
  have he0 : Function.Injective e0 := fun _ _ h => Sum.inl_injective (congrArg Subtype.val h)
  have ezW (i : c.ι) : (c.W i).stalk (pullback.fst c.p f y') = Ideal.span {z (e0 i)} :=
    ez (e0 i)
  have hI : (C.comap c.p).stalk (pullback.fst c.p f y') =
      Ideal.span (Set.range fun j : Set.range e0 => z j.val) := by
    have : (Set.range fun j : Set.range e0 => z j.val) = Set.range (z ∘ e0) := by
      ext
      simp
    rw [this, hK, stalk_iSup, Ideal.span_range_eq_iSup]
    exact iSup_congr fun i => ezW i
  obtain ⟨_, ⟨i1, rfl⟩, w, hbw, hw, hex⟩ :=
    blU.exists_coord y' ((C.comap c.p).fg.fgAt _) hz hI
  have hdom := hw.smoothAt.isDomain
  have hw0 : w (e0 i1) ≠ 0 := nonZeroDivisors.ne_zero (hw.mem_nonZeroDivisors _)
  have hφ (s) : (pullback.fst c.p f).mapOs y' (z s) = blowCoords (Set.range e0) (e0 i1) w s :=
    (congrFun hbw s).symm
  refine ⟨i1, w, hw, hex, fun i => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · have hst : (upFamily C c f (.inl i)).stalk y' =
        (Ideal.span {(pullback.fst c.p f).mapOs y' (z (e0 i))}).quotBy
          (Ideal.span {w (e0 i1)}) := by
      change (((c.W i).comap _).quotBy ((C.comap c.p).comap _)).stalk y' = _
      rw [stalk_quotBy _ blU.isCartier.fg, hex, stalk_comap, ezW i, Ideal.map_span,
        Set.image_singleton]
    rw [hst, hφ]
    split_ifs with h
    · subst h
      rw [blowCoords_self]
      exact span_self_quotBy _
    · rw [blowCoords_mem (Set.range e0) (e0 i1) w (Set.mem_range_self i) (fun e => h (he0 e)),
        span_mul_quotBy hw0]
  · change (((E j).comap c.p).comap _).stalk y' = _
    have ezE : ((E j).comap c.p).stalk (pullback.fst c.p f y') = Ideal.span {z ⟨.inr j, hj⟩} :=
      ez ⟨.inr j, hj⟩
    rw [stalk_comap, ezE, Ideal.map_span, Set.image_singleton, hφ]
    congr 1
    unfold blowCoords
    rw [if_neg]
    rintro ⟨⟨i, hi⟩, -⟩
    exact Sum.inl_ne_inr (congrArg Subtype.val hi)
  · change (((E j).comap c.p).comap _).stalk y' = _
    rw [stalk_comap, not_ne_iff.mp ((mem_support_iff_stalk_ne_top _).not.mp hj), Ideal.map_top]

/-- Over the centre, the upstairs labels are SNC. -/
lemma sncAt_up_on (bl : C.IsBlowup f) (hK : C.comap c.p = ⨆ i, c.W i)
    (y' : ↥(pullback c.p f)) (hy : pullback.fst c.p f y' ∈ (C.comap c.p).support) :
    (pullback.fst c.p f ≫ c.p ≫ π).SNCAt y' (upFamily C c f) := by
  classical
  have := c.noeth_up bl
  obtain ⟨i1, w, hw, hnone, hinl, hsome, hsome'⟩ := c.coords_on bl hK y' hy
  have hyW := c.mem_W_of_mem hK hy
  have act {I : (pullback c.p f).IdealSheafData} (h : y' ∈ I.support) : I.stalk y' ≠ ⊤ :=
    (mem_support_iff_stalk_ne_top _).mp h
  have hi1 {i} (h : y' ∈ (upFamily C c f (.inl i)).support) : i ≠ i1 := by
    rintro rfl
    exact act h (by rw [hinl, if_pos rfl])
  have hj {j} (h : y' ∈ (upFamily C c f (.inr (some j))).support) :
      pullback.fst c.p f y' ∈ ((E j).comap c.p).support := by
    by_contra hn
    exact act h (hsome' j hn)
  let L := Sum.elim c.W fun j => (E j).comap c.p
  let g : Scheme.Hom.active y' (upFamily C c f) →
      Scheme.Hom.active (pullback.fst c.p f y') L := fun s => match s with
    | ⟨.inl i, _⟩ => ⟨.inl i, hyW i⟩
    | ⟨.inr none, _⟩ => ⟨.inl i1, hyW i1⟩
    | ⟨.inr (some j), hs⟩ => ⟨.inr j, hj hs⟩
  refine Scheme.Hom.SNCAt.of_coord (fun s => (upFamily C c f s).fg.fgAt y') hw (e := g) ?_ ?_
  · rintro ⟨(i | (_ | j)), hs⟩ ⟨(i' | (_ | j')), hs'⟩ he <;>
      have hv := congrArg Subtype.val he
    · cases Sum.inl_injective (hv : Sum.inl i = Sum.inl i')
      rfl
    · exact (hi1 hs (Sum.inl_injective (hv : Sum.inl i = Sum.inl i1))).elim
    · exact (Sum.inl_ne_inr (hv : Sum.inl i = Sum.inr j')).elim
    · exact (hi1 hs' (Sum.inl_injective (hv : Sum.inl i1 = Sum.inl i')).symm).elim
    · rfl
    · exact (Sum.inl_ne_inr (hv : Sum.inl i1 = Sum.inr j')).elim
    · exact (Sum.inl_ne_inr (hv : Sum.inr j = Sum.inl i').symm).elim
    · exact (Sum.inl_ne_inr (hv : Sum.inr j = Sum.inl i1).symm).elim
    · cases Sum.inr_injective (hv : Sum.inr j = Sum.inr j')
      rfl
  · rintro ⟨(i | (_ | j)), hs⟩
    · change _ = Ideal.span {w ⟨.inl i, hyW i⟩}
      rw [hinl, if_neg (hi1 hs)]
    · exact hnone
    · exact hsome j (hj hs)

/-- Over the centre, some strict transform misses the point. -/
lemma exists_not_mem_up (bl : C.IsBlowup f) (hK : C.comap c.p = ⨆ i, c.W i)
    (y' : ↥(pullback c.p f)) (hy : pullback.fst c.p f y' ∈ (C.comap c.p).support) :
    ∃ i, y' ∉ (upFamily C c f (.inl i)).support := by
  obtain ⟨i1, w, -, -, hinl, -, -⟩ := c.coords_on bl hK y' hy
  refine ⟨i1, fun h => (mem_support_iff_stalk_ne_top _).mp h ?_⟩
  rw [hinl, if_pos rfl]

lemma sncAt_up (bl : C.IsBlowup f) (hK : C.comap c.p = ⊤ ∨ C.comap c.p = ⨆ i, c.W i)
    (y' : ↥(pullback c.p f)) :
    (pullback.fst c.p f ≫ c.p ≫ π).SNCAt y' (upFamily C c f) := by
  by_cases hy : pullback.fst c.p f y' ∈ (C.comap c.p).support
  · refine c.sncAt_up_on bl (hK.resolve_left fun e => ?_) y' hy
    rw [e, support_top] at hy
    exact hy
  · exact c.sncAt_up_off bl y' hy

lemma up_le (i : c.ι) : (c.W i).comap (pullback.fst c.p f) ≤ upFamily C c f (.inl i) :=
  Scheme.IdealSheafData.le_quotBy_iff.mpr ((Scheme.IdealSheafData.le_iff_stalk _ _).mpr fun _ => by
    rw [stalk_mul]
    exact Ideal.mul_le_left)

/-- The chart upstairs. -/
def up (bl : C.IsBlowup f) (hK : C.comap c.p = ⊤ ∨ (Nonempty c.ι ∧ C.comap c.p = ⨆ i, c.W i)) :
    Chart (f ≫ π) (f ⁻¹' T) (newE E f C) where
  U := pullback c.p f
  p := pullback.snd c.p f
  ι := c.ι
  W i := upFamily C c f (.inl i)
  snc := by
    have e1 : pullback.snd c.p f ≫ f ≫ π = pullback.fst c.p f ≫ c.p ≫ π := by
      rw [← Category.assoc, ← pullback.condition, Category.assoc]
    have e2 : (Sum.elim (fun i => upFamily C c f (.inl i))
        fun o => (newE E f C o).comap (pullback.snd c.p f)) = upFamily C c f := by
      funext s
      rcases s with i | (_ | j)
      · rfl
      · simp only [Sum.elim_inr, newE, upFamily, ← comap_comp, pullback.condition]
      · simp only [Sum.elim_inr, newE, upFamily, ← comap_comp, pullback.condition]
    rw [e1, e2]
    exact Scheme.Hom.snc_iff.mpr fun y' =>
      c.sncAt_up bl (hK.imp_right And.right) y'
  union y' := by
    have hpt : f (pullback.snd c.p f y') = c.p (pullback.fst c.p f y') := by
      rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]
    have hW (i : c.ι) : y' ∈ (upFamily C c f (.inl i)).support →
        pullback.fst c.p f y' ∈ (c.W i).support := fun h => by
      have := support_antitone (c.up_le (C := C) (f := f) i) h
      rwa [mem_support_comap] at this
    rw [Set.mem_preimage, hpt, c.union, Option.exists]
    simp only [newE, mem_support_comap, hpt]
    rw [← mem_support_comap C c.p]
    by_cases hy : pullback.fst c.p f y' ∈ (C.comap c.p).support
    · have hall : ∃ i, pullback.fst c.p f y' ∈ (c.W i).support := by
        obtain ⟨hn, hK'⟩ := hK.resolve_left fun e => by rw [e, support_top] at hy; exact hy
        obtain ⟨i⟩ := hn
        exact ⟨i, c.mem_W_of_mem hK' hy i⟩
      simp only [hy, hall, true_or, or_true]
    · have htop : ((C.comap c.p).comap (pullback.fst c.p f)).stalk y' = ⊤ := by
        rw [stalk_comap, not_ne_iff.mp ((mem_support_iff_stalk_ne_top _).not.mp hy),
          Ideal.map_top]
      have := c.noeth_up bl
      have hiff (i : c.ι) : y' ∈ (upFamily C c f (.inl i)).support ↔
          pullback.fst c.p f y' ∈ (c.W i).support := by
        rw [← mem_support_comap, mem_support_iff_stalk_ne_top, mem_support_iff_stalk_ne_top]
        change (((c.W i).comap _).quotBy _).stalk y' ≠ ⊤ ↔ _
        rw [stalk_quotBy _ (c.blU bl).isCartier.fg, htop, Ideal.quotBy_top]
      simp only [hy, hiff, false_or]

end Chart

end OAI.NumberTheory.Vojta.Geometry.Strata
