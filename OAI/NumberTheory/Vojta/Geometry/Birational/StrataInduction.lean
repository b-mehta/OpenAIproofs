/- This file was written for this repository. -/
module

public import OAI.NumberTheory.Vojta.Geometry.Birational.StrataBlowup
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import OAI.NumberTheory.Transcendence.Geo.Ideal.Dense
import OAI.NumberTheory.Vojta.Geometry.Scheme.Image
import OAI.NumberTheory.Vojta.Geometry.Birational.IsomorphismLocus

/-!
# Normal crossings to simple normal crossings

Repeatedly blowing up the points with the most chart-local labels ends with at most one
chart-local label through each point; then those labels glue to one global smooth label and the
boundary is SNC.

This is a lemma of Szabó (E. Szabó, Divisorial log terminal singularities, J. Math. Sci. Univ.
Tokyo 1 (1994), 631-639).
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing Scheme.IdealSheafData Limits

namespace OAI.NumberTheory.Vojta.Geometry.Strata

variable {k : Type} [Field k] {X U : Scheme.{0}} {π : X ⟶ Sp k} {T : Set X} {ε : Type}
  [Finite ε] {E : ε → X.IdealSheafData}

namespace Pair

variable {h : Pair π T E} {N : ℕ} {X' : Scheme.{0}} {f : X' ⟶ X}

lemma shape (c : Chart π T E) (hc : Nat.card c.ι ≤ N) (hN : 1 ≤ N) :
    (h.centreIdeal N).comap c.p = ⊤ ∨
      (Nonempty c.ι ∧ (h.centreIdeal N).comap c.p = ⨆ i, c.W i) := by
  rcases hc.lt_or_eq with hlt | heq
  · exact .inl (comap_centreIdeal_of_lt c hlt)
  · exact .inr ⟨(Finite.card_pos_iff).mp (heq ▸ hN), comap_centreIdeal_of_eq c heq⟩

lemma cnt_up_lt (c : Chart π T E) (hc : Nat.card c.ι ≤ N) (hN : 1 ≤ N)
    (bl : (h.centreIdeal N).IsBlowup f) (y' : ↥(pullback c.p f)) :
    (c.up bl (shape c hc hN)).cnt y' < N := by
  by_cases hy : pullback.fst c.p f y' ∈ ((h.centreIdeal N).comap c.p).support
  · have hK := (shape (h := h) c hc hN).resolve_left fun e => by
      rw [e, support_top] at hy
      exact hy
    obtain ⟨i, hi⟩ := c.exists_not_mem_up bl hK.2 y' hy
    exact (Finite.card_subtype_lt
      (p := fun j => y' ∈ (upFamily (h.centreIdeal N) c f (.inl j)).support) hi).trans_le hc
  · have hlt : c.cnt (pullback.fst c.p f y') < N := by
      rw [← h.mult_eq]
      rw [mem_support_comap, centreIdeal,
        mem_support_boundaryIdeal (show IsClosed (h.centreSet N) from h.isClosed_le N)] at hy
      simpa [centreSet] using hy
    refine lt_of_le_of_lt (Nat.card_le_card_of_injective
      (fun i : Scheme.Hom.active y' (c.up bl (shape c hc hN)).W => (⟨i.val, ?_⟩ :
        Scheme.Hom.active (pullback.fst c.p f y') c.W)) ?_) hlt
    · have := support_antitone (c.up_le (C := h.centreIdeal N) (f := f) i.val) i.2
      rwa [mem_support_comap] at this
    · intro a b e
      have := congrArg Subtype.val e
      exact Subtype.ext this

variable [CharZero k] [Smooth π]

/-- Blowing up the points with `N` labels leaves fewer than `N` everywhere. -/
theorem exists_up (h : Pair π T E) (hb : ∀ x, h.mult x ≤ N) (hN : 1 ≤ N)
    (bl : (h.centreIdeal N).IsBlowup f) :
    ∃ h' : Pair (f ≫ π) (f ⁻¹' T) (newE E f (h.centreIdeal N)), ∀ x', h'.mult x' < N := by
  have key (x' : X') : ∃ (c' : Chart (f ≫ π) (f ⁻¹' T) (newE E f (h.centreIdeal N)))
      (y' : c'.U), c'.p y' = x' ∧ c'.cnt y' < N := by
    obtain ⟨c, y, hy, hcen⟩ := h.exists_centred (f x')
    have hc : Nat.card c.ι ≤ N := by
      rw [← Chart.Centred.cnt c hcen, ← h.mult_eq, hy]
      exact hb _
    obtain ⟨y', -, hy'⟩ := Scheme.Pullback.exists_preimage_pullback y x' hy
    exact ⟨c.up bl (shape c hc hN), y', hy', cnt_up_lt c hc hN bl y'⟩
  refine ⟨fun x' => (key x').elim fun c' ⟨y', e, _⟩ => ⟨c', Set.mem_range.mpr ⟨y', e⟩⟩,
    fun x' => ?_⟩
  obtain ⟨c', y', rfl, hlt⟩ := key x'
  exact (Pair.mult_eq _ c' y').trans_lt hlt

lemma subset_of_one_le (h : Pair π T E) (hN : 1 ≤ N) : h.centreSet N ⊆ T := by
  intro x hx
  obtain ⟨c, y, rfl⟩ := h x
  have : 0 < c.cnt y := by
    rw [← h.mult_eq]
    exact lt_of_lt_of_le hN hx
  obtain ⟨i⟩ := (Finite.card_pos_iff).mp this
  exact (c.union y).mpr (.inl ⟨i.val, i.2⟩)

end Pair

/-- A family of ideal stalks whose extensions along a flat morphism are SNC labels upstairs is
SNC at a smooth point downstairs. -/
lemma sncAt_of_map [CharZero k] {p : U ⟶ X} [Flat p] {u : U} (hf : π.SmoothAt (p u))
    {ι : Type} [Finite ι] {I : ι → X.IdealSheafData} (fg : ∀ i, FGAt (p u) (I i).stalk)
    {κ : Type} {J : κ → U.IdealSheafData} (hJ : (p ≫ π).SNCAt u J)
    (e : Scheme.Hom.active (p u) I → κ) (he : Function.Injective e)
    (hst : ∀ s : Scheme.Hom.active (p u) I,
      ((I s).stalk (p u)).map (p.mapOs u) = (J (e s)).stalk u) :
    π.SNCAt (p u) I := by
  classical
  have := hJ.finite
  obtain ⟨z, hz, ez⟩ := hJ.coord
  let φ := p.mapOs u
  have hle (s : Scheme.Hom.active (p u) I) : (I s).stalk (p u) ≤ maximalIdeal _ :=
    le_maximalIdeal ((mem_support_iff_stalk_ne_top _).mp s.2)
  have hact (s : Scheme.Hom.active (p u) I) : u ∈ (J (e s)).support := by
    rw [mem_support_iff_stalk_ne_top, ← hst]
    refine ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top ?_
    exact Ideal.map_le_iff_le_comap.mpr fun x hx => Ideal.mem_comap.mpr
      ((map_mem_nonunits_iff φ x).mpr (hle s hx))
  let e' : Scheme.Hom.active (p u) I → Scheme.Hom.active u J := fun s => ⟨e s, hact s⟩
  have he' : Function.Injective e' := fun a b hab => he (congrArg Subtype.val hab)
  have hpc (s : Scheme.Hom.active (p u) I) : PrincipalCartier ((I s).stalk (p u)) :=
    principalCartier_of_faithfullyFlat φ (Scheme.Hom.faithfullyFlat_mapOs p u)
      ⟨z (e' s), hz.mem_nonZeroDivisors _, (hst s).trans (ez (e' s))⟩
  choose g _ hg using hpc
  have hgm (s : Scheme.Hom.active (p u) I) : g s ∈ maximalIdeal _ := hle s (hg s ▸ Ideal.mem_span_singleton_self _)
  have hspan (s : Scheme.Hom.active (p u) I) : Ideal.span {φ (g s)} = Ideal.span {z (e' s)} := by
    rw [← Set.image_singleton, ← Ideal.map_span, ← hg s, hst s]
    exact ez (e' s)
  have hrange : Ideal.span (Set.range fun s => φ (g s)) = Ideal.span (Set.range (z ∘ e')) := by
    rw [Ideal.span_range_eq_iSup, Ideal.span_range_eq_iSup]
    exact iSup_congr hspan
  have hne : Ideal.span (Set.range (z ∘ e')) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top
      (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun s => ?_))
    exact mem_maximalIdeal_of_span (ez (e' s)) ((mem_support_iff_stalk_ne_top _).mp (e' s).2)
  have hcu : (p ≫ π).Coord u (fun s => φ (g s)) :=
    (hz.restrict he').of_same_span hne hrange le_rfl
  exact ⟨inferInstance, fg, g, coord_of_comp hf (fun s => ⟨g s, hgm s⟩) hcu, hg⟩

namespace Pair

variable [CharZero k] [Smooth π]

/-- With at most one chart-local label through each point, the boundary is SNC. -/
theorem snc (h : Pair π T E) (hb : ∀ x, h.mult x ≤ 1) : SNC π T := by
  classical
  have := LocallyOfFiniteType.isLocallyNoetherian π
  let I : Option ε → X.IdealSheafData := fun o => o.elim (h.centreIdeal 1) E
  have hmem (x : X) : x ∈ (h.centreIdeal 1).support ↔ 1 ≤ h.mult x :=
    mem_support_boundaryIdeal (h.isClosed_le 1)
  refine ⟨Option ε, I, Scheme.Hom.snc_iff.mpr fun x => ?_, fun x => ?_⟩
  · obtain ⟨c, y, rfl, hcen⟩ := h.exists_centred x
    have hc : Nat.card c.ι ≤ 1 := by
      rw [← Chart.Centred.cnt c hcen, ← h.mult_eq]
      exact hb _
    have := (Finite.card_le_one_iff_subsingleton).mp hc
    have hne (hs : c.p y ∈ (I none).support) : Nonempty c.ι := by
      rw [show I none = h.centreIdeal 1 from rfl, hmem, h.mult_eq,
        Chart.Centred.cnt c hcen] at hs
      exact (Finite.card_pos_iff).mp hs
    let e : Scheme.Hom.active (c.p y) I → c.ι ⊕ ε := fun s => match s with
      | ⟨some j, _⟩ => .inr j
      | ⟨none, hs⟩ => .inl (hne hs).some
    refine sncAt_of_map (π.smoothAt _) (fun o => (I o).fg.fgAt _) (c.snc.sncAt y) e ?_ ?_
    · rintro ⟨(_ | j), hs⟩ ⟨(_ | j'), hs'⟩ he
      · rfl
      · simp [e] at he
      · simp [e] at he
      · simp only [e, Sum.inr.injEq] at he
        subst he
        rfl
    · rintro ⟨(_ | j), hs⟩
      · have hn := hne hs
        have hcard : Nat.card c.ι = 1 :=
          le_antisymm hc (Nat.one_le_iff_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨hn, inferInstance⟩))
        change ((h.centreIdeal 1).stalk (c.p y)).map _ = (c.W hn.some).stalk y
        rw [← stalk_comap, comap_centreIdeal_of_eq c hcard]
        congr 1
        exact le_antisymm (iSup_le fun i => by rw [Subsingleton.elim i hn.some])
          (le_iSup _ hn.some)
      · exact (stalk_comap _ _ _).symm
  · obtain ⟨c, y, rfl⟩ := h x
    rw [c.union, Option.exists]
    simp only [I, Option.elim_none, Option.elim_some]
    rw [hmem, h.mult_eq]
    refine or_congr ⟨fun ⟨i, hi⟩ => Finite.card_pos_iff.mpr ⟨⟨i, hi⟩⟩, fun hp => ?_⟩ Iff.rfl
    obtain ⟨i⟩ := Finite.card_pos_iff.mp hp
    exact ⟨i.val, i.2⟩

omit [CharZero k] [Smooth π] in
lemma exists_bound [CompactSpace X] (h : Pair π T E) : ∃ N, ∀ x, h.mult x ≤ N := by
  choose c hc using fun x => h x
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => Set.range (c x).p)
    (fun x => (c x).p.isOpenMap.isOpen_range) (fun x _ => Set.mem_iUnion.mpr ⟨x, hc x⟩)
  refine ⟨t.sup fun x => Nat.card (c x).ι, fun x => ?_⟩
  obtain ⟨x0, hx0, y, rfl⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  rw [h.mult_eq (c x0) y]
  exact (Finite.card_subtype_le _).trans (Finset.le_sup (f := fun x => Nat.card (c x).ι) hx0)

end Pair

omit [Finite ε] in
lemma pair_of_nc {D : Set X} (hD : NC π D) :
    Pair π D (Empty.elim : Empty → X.IdealSheafData) := by
  intro x
  obtain ⟨Y, p, _, hx, ι, I, hs, hu⟩ := hD x
  have := hs.finite
  refine ⟨{ U := Y, p := p, ι := ι, W := I, snc := ?_, union := fun y => ?_ }, hx⟩
  · have := hs.restrict (e := Sum.elim id Empty.elim)
      (Sum.elim_injective.mpr ⟨Function.injective_id, fun a => a.elim, fun _ b => b.elim⟩)
    convert this using 2
    funext s
    rcases s with i | j
    · rfl
    · exact j.elim
  · exact (hu y).trans (or_iff_left fun ⟨j, _⟩ => j.elim).symm

lemma blowup_props [Smooth π] [IsIntegral X] {C : X.IdealSheafData} {X' : Scheme.{0}}
    {f : X' ⟶ X} (bl : C.IsBlowup f) [Smooth (f ≫ π)] (hTu : T ≠ Set.univ)
    (hCT : (C.support : Set X) ⊆ T) :
    IsIntegral X' ∧ Birat f ∧ f ⁻¹' T ≠ Set.univ := by
  let V : X.Opens := ⟨(C.support : Set X)ᶜ, C.support.isClosed.isOpen_compl⟩
  obtain ⟨x0, hx0⟩ : ∃ x, x ∉ T := by
    by_contra! h'
    exact hTu (Set.eq_univ_of_forall h')
  have hxV : x0 ∈ V := fun h' => hx0 (hCT h')
  have : IsIso (f ∣_ V) := bl.isIso_restrict V fun _ hx => hx
  let v : V.toScheme := ⟨x0, hxV⟩
  let w : (f ⁻¹ᵁ V).toScheme := inv (f ∣_ V) v
  have hw : f ((f ⁻¹ᵁ V).ι w) = x0 := by
    have : (f ∣_ V) w = v := by
      rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
      rfl
    rw [← Scheme.Hom.comp_apply, ← morphismRestrict_ι, Scheme.Hom.comp_apply, this]
    rfl
  have : Nonempty (f ⁻¹ᵁ V) := ⟨w⟩
  have hd : Dense ((f ⁻¹ᵁ V : X'.Opens) : Set X') := by
    convert bl.isCartier.dense_compl using 1
    ext x'
    simp [V, support_comap]
  have : IsOpenImmersion ((f ⁻¹ᵁ V).ι ≫ f) := by
    rw [← morphismRestrict_ι]
    infer_instance
  have : IsIntegral (f ⁻¹ᵁ V) := isIntegral_of_isOpenImmersion ((f ⁻¹ᵁ V).ι ≫ f)
  have : IsDominant (f ⁻¹ᵁ V).ι := by
    rw [isDominant_iff, DenseRange, Scheme.Opens.range_ι]
    exact hd
  have : IrreducibleSpace X' := irreducibleSpace_of_isDominant (f ⁻¹ᵁ V).ι
  have : IsReduced X' := Smooth.isReduced (f ≫ π)
  have : IsDominant V.ι := by
    rw [isDominant_iff, DenseRange, Scheme.Opens.range_ι]
    exact V.isOpen.dense ⟨x0, hxV⟩
  refine ⟨isIntegral_of_irreducibleSpace_of_isReduced X', ⟨_, (f ⁻¹ᵁ V).ι, inferInstance,
    inferInstance, inferInstance, ?_⟩, fun he => hx0 ?_⟩
  · rw [← morphismRestrict_ι]
    infer_instance
  · rw [← hw]
    exact (Set.ext_iff.mp he _).mpr (Set.mem_univ _)

variable [CharZero k]

theorem exists_snc_of_pair : ∀ (N : ℕ) {X : Scheme.{0}} (π : X ⟶ Sp k) [Smooth π] [IsProper π]
    [IsIntegral X] {T : Set X} {ε : Type} [Finite ε] {E : ε → X.IdealSheafData}
    (h : Pair π T E), (∀ x, h.mult x ≤ N) → T ≠ Set.univ →
    ∃ (Y : Scheme.{0}) (g : Y ⟶ X), IsIntegral Y ∧ IsProper (g ≫ π) ∧ Birat g ∧
      SNC (g ≫ π) (g ⁻¹' T)
  | 0, X, π, _, _, _, T, ε, _, E, h, hb, _ => by
    refine ⟨X, 𝟙 X, inferInstance, by rw [Category.id_comp]; infer_instance,
      ⟨X, 𝟙 X, inferInstance, inferInstance, by rw [Category.comp_id]; infer_instance,
        by rw [Category.comp_id]; infer_instance⟩, ?_⟩
    rw [Category.id_comp]
    convert h.snc fun x => (hb x).trans (Nat.zero_le 1)
    ext x
    simp
  | n + 1, X, π, _, _, _, T, ε, _, E, h, hb, hT => by
    have := LocallyOfFiniteType.isLocallyNoetherian π
    obtain ⟨X', f, bl⟩ := (h.centreIdeal (n + 1)).exists_isBlowup
    have : Smooth (f ≫ π) := bl.smooth (h.smoothIdeal_centre hb)
    have : IsProper f := bl.proper (h.centreIdeal (n + 1)).fg
    have hCT : ((h.centreIdeal (n + 1)).support : Set X) ⊆ T := fun x hx =>
      h.subset_of_one_le (Nat.le_add_left 1 n)
        ((mem_support_boundaryIdeal (h.isClosed_le _)).mp hx)
    obtain ⟨hint, hbir, hT'⟩ := blowup_props (π := π) bl hT hCT
    obtain ⟨h', hb'⟩ := Pair.exists_up h hb (Nat.le_add_left 1 n) bl
    obtain ⟨Y, g, hY, hp, hg, hs⟩ :=
      exists_snc_of_pair n (f ≫ π) h' (fun x' => Nat.lt_succ_iff.mp (hb' x')) hT'
    refine ⟨Y, g ≫ f, hY, by rwa [Category.assoc], Birat.comp hg hbir, ?_⟩
    rw [Category.assoc]
    convert hs using 1
    ext y
    simp

end OAI.NumberTheory.Vojta.Geometry.Strata
