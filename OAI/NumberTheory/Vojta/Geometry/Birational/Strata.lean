/- This file was written for this repository. -/
module

public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Reduced
public import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
public import OAI.NumberTheory.Transcendence.Geo.Blowup.Smooth
public import OAI.NumberTheory.Transcendence.Geo.Blowup.Proper
public import OAI.NumberTheory.Vojta.Geometry.Birational.Morphism
public import Mathlib.AlgebraicGeometry.PullbackCarrier
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import OAI.NumberTheory.Transcendence.Geo.Ideal.Decompose

/-!
# Normal crossings to simple normal crossings by blowing up strata

Local algebra: coordinates descend along local homomorphisms to smooth points, and the number of
labels of an SNC family through a point depends only on the union of the labels.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing Scheme.IdealSheafData

namespace OAI.NumberTheory.Vojta.Geometry.Strata

variable {k : Type} [Field k] {X U : Scheme.{0}}

lemma smul_jet {R : Type*} [CommRing R] [IsLocalRing R] (a : R) (x : maximalIdeal R) :
    residue R a • jet R x = jet R (a • x) := by
  rw [map_smul]
  exact IsScalarTower.algebraMap_smul (ResidueField R) a _

/-- Coordinates descend along any morphism to a smooth point. -/
lemma coord_of_comp [PerfectField k] {f : X ⟶ Sp k} {p : U ⟶ X} {u : U}
    (hf : f.SmoothAt (p u)) {ι : Type} [Finite ι] (g : ι → maximalIdeal (X.Os (p u)))
    (h : (p ≫ f).Coord u (fun i => p.mapOs u (g i).val)) :
    f.Coord (p u) (fun i => (g i).val) := by
  let := Fintype.ofFinite ι
  refine (hf.coord_iff_jet g).mpr ?_
  let φ := p.mapOs u
  let g' : ι → maximalIdeal (U.Os u) := fun i => ⟨φ (g i).val,
    (map_mem_nonunits_iff φ _).mpr (g i).property⟩
  have hl := Scheme.Hom.Coord.linearIndependent_jet g' h
  rw [Fintype.linearIndependent_iff] at hl ⊢
  intro c hc i
  choose a ha using fun i => residue_surjective (c i)
  have hm : ∑ j, a j • (g j).val ∈ maximalIdeal (X.Os (p u)) ^ 2 := by
    have e : jet _ (∑ j, a j • g j) = 0 := by
      rw [map_sum, ← hc]
      exact Finset.sum_congr rfl fun j _ => by rw [← ha j, smul_jet]
    have := (Ideal.toCotangent_eq_zero _ _).mp e
    simpa using this
  have hm' : ∑ j, φ (a j) • (g' j).val ∈ maximalIdeal (U.Os u) ^ 2 := by
    have := Ideal.mem_map_of_mem φ hm
    rw [Ideal.map_pow] at this
    refine Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr
      fun x (hx : x ∈ maximalIdeal _) =>
        Ideal.mem_comap.mpr ((map_mem_nonunits_iff φ x).mpr hx)) 2 ?_
    simpa [g', map_sum] using this
  have e : ∑ j, residue _ (φ (a j)) • jet _ (g' j) = 0 := by
    simp_rw [smul_jet, ← map_sum]
    refine (Ideal.toCotangent_eq_zero _ _).mpr ?_
    simpa using hm'
  have h0 := hl _ e i
  rw [← ha i]
  rw [residue_eq_zero_iff] at h0 ⊢
  exact (map_mem_nonunits_iff φ _).mp h0

section Jet

variable {A : Type*} [CommRing A] [IsLocalRing A]

lemma jet_sum {ι : Type*} [Fintype ι] (a : ι → A) (z : ι → maximalIdeal A) :
    jet A (∑ i, a i • z i) = ∑ i, residue A (a i) • jet A (z i) := by
  simp [map_sum, smul_jet]

/-- An element of an ideal spanned by elements with independent jets that lies in `m²`
lies in `m` times the ideal. -/
lemma mem_smul_of_jet {ι : Type*} [Finite ι] (z : ι → maximalIdeal A)
    (hz : LinearIndependent (ResidueField A) (fun i => jet A (z i))) {d : maximalIdeal A}
    (hd : d.val ∈ Ideal.span (Set.range fun i => (z i).val)) (h0 : jet A d = 0) :
    d.val ∈ maximalIdeal A • Ideal.span (Set.range fun i => (z i).val) := by
  let := Fintype.ofFinite ι
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hd
  have e : d = ∑ i, a i • z i := Subtype.ext (by rw [← ha]; simp)
  rw [e, jet_sum] at h0
  have hm i : a i ∈ maximalIdeal A :=
    (residue_eq_zero_iff _).mp (Fintype.linearIndependent_iff.mp hz _ h0 i)
  rw [← ha]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem_smul (hm i) (Ideal.subset_span ⟨i, rfl⟩)

/-- Elements of an ideal spanned by elements with independent jets generate it as soon as their
jets span the same space. -/
lemma span_eq_of_jet {ι σ : Type*} [Finite ι] [Finite σ]
    (z : ι → maximalIdeal A) (hz : LinearIndependent (ResidueField A) (fun i => jet A (z i)))
    (y : σ → maximalIdeal A) (hy : ∀ s, (y s).val ∈ Ideal.span (Set.range fun i => (z i).val))
    (hs : ∀ i, jet A (z i) ∈ Submodule.span (ResidueField A) (Set.range fun s => jet A (y s))) :
    Ideal.span (Set.range fun s => (y s).val) = Ideal.span (Set.range fun i => (z i).val) := by
  let := Fintype.ofFinite σ
  refine le_antisymm (Ideal.span_le.mpr (Set.range_subset_iff.mpr hy)) ?_
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (Submodule.fg_span (Set.finite_range _))
    (maximalIdeal_le_jacobson _) (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i => ?_))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp (hs i)
  choose b hb using fun s => residue_surjective (c s)
  let d : maximalIdeal A := z i - ∑ s, b s • y s
  have h0 : jet A d = 0 := by
    simp only [d, map_sub, jet_sum, hb, hc, sub_self]
  have hd : d.val ∈ Ideal.span (Set.range fun i => (z i).val) := by
    simp only [d, Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul]
    exact sub_mem (Ideal.subset_span ⟨i, rfl⟩)
      (Submodule.sum_mem _ fun s _ => Ideal.mul_mem_left _ _ (hy s))
  have hz' : (z i).val = (∑ s, b s • y s).val + d.val := by simp [d]
  rw [SetLike.mem_coe, hz']
  refine Submodule.add_mem_sup ?_ (mem_smul_of_jet z hz hd h0)
  simp only [Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul]
  exact Submodule.sum_mem _ fun s _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨s, rfl⟩)

end Jet

/-- An ideal at a smooth point whose extension along a flat morphism is generated by
coordinates is itself generated by coordinates. -/
lemma exists_coord_of_map [PerfectField k] {f : X ⟶ Sp k} {p : U ⟶ X} [Flat p] {u : U}
    (hf : f.SmoothAt (p u)) {I : Ideal (X.Os (p u))} (hI : I.FG) (ne : I ≠ ⊤)
    {ι : Type} [Finite ι] {z : ι → U.Os u} (hz : (p ≫ f).Coord u z)
    (e : I.map (p.mapOs u) = Ideal.span (Set.range z)) :
    ∃ (κ : Type) (_ : Finite κ) (g : κ → X.Os (p u)),
      f.Coord (p u) g ∧ I = Ideal.span (Set.range g) := by
  classical
  obtain ⟨s, hs⟩ := hI
  let φ := p.mapOs u
  have hmx (t : s) : t.val ∈ maximalIdeal (X.Os (p u)) :=
    le_maximalIdeal ne (hs ▸ Ideal.subset_span t.2)
  have hzI (i : ι) : z i ∈ I.map φ := e ▸ Ideal.subset_span ⟨i, rfl⟩
  have hle : I.map φ ≤ maximalIdeal (U.Os u) := Ideal.map_le_iff_le_comap.mpr
    fun x (hx : x ∈ I) => Ideal.mem_comap.mpr
      ((map_mem_nonunits_iff φ x).mpr (le_maximalIdeal ne hx))
  let zm : ι → maximalIdeal (U.Os u) := fun i => ⟨z i, hle (hzI i)⟩
  let hm : s → maximalIdeal (U.Os u) := fun t =>
    ⟨φ t.val, hle (Ideal.mem_map_of_mem φ (hs ▸ Ideal.subset_span t.2))⟩
  have hzj := Scheme.Hom.Coord.linearIndependent_jet zm hz
  have hmap : I.map φ = Ideal.span (Set.range fun t : s => (hm t).val) := by
    rw [← hs, Ideal.map_span, Set.image_eq_range]
    rfl
  have hy (t : s) : (hm t).val ∈ Ideal.span (Set.range fun i => (zm i).val) := by
    rw [show (Set.range fun i => (zm i).val) = Set.range z from rfl, ← e, hmap]
    exact Ideal.subset_span ⟨t, rfl⟩
  have hsp (i : ι) : jet (U.Os u) (zm i) ∈
      Submodule.span (ResidueField (U.Os u)) (Set.range fun t => jet (U.Os u) (hm t)) := by
    have : (zm i).val ∈ Ideal.span (Set.range fun t : s => (hm t).val) := hmap ▸ hzI i
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp this
    have : zm i = ∑ t, c t • hm t := Subtype.ext (by rw [← hc]; simp)
    rw [this, jet_sum]
    exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  obtain ⟨κ, a, ha, hspan, hli⟩ :=
    exists_linearIndependent' (ResidueField (U.Os u)) (fun t => jet _ (hm t))
  have : Finite κ := Finite.of_injective a ha
  have hcu : (p ≫ f).Coord u (fun j => (hm (a j)).val) :=
    (hz.smoothAt.coord_iff_jet (hm ∘ a)).mpr hli
  refine ⟨κ, this, fun j => (a j).val,
    coord_of_comp hf (fun j => ⟨(a j).val, hmx (a j)⟩) hcu, ?_⟩
  apply ideal_map_injective p u
  rw [e, Ideal.map_span, ← Set.range_comp]
  refine (span_eq_of_jet zm hzj (hm ∘ a) (fun j => hy (a j)) (fun i => ?_)).symm
  rw [show (Set.range fun j => jet _ ((hm ∘ a) j)) =
    Set.range ((fun t => jet _ (hm t)) ∘ a) from rfl, hspan]
  exact hsp i

lemma prime_of_coord {f : X ⟶ Sp k} {x : X} {z : X.Os x} (hz : z ∈ maximalIdeal _)
    (h : f.Coord x (fun _ : Unit => z)) : Prime z := by
  have := h.smoothAt.isRegularLocalRing
  have hj := Scheme.Hom.Coord.linearIndependent_jet
    (fun _ : Unit => (⟨z, hz⟩ : maximalIdeal (X.Os x))) h
  have h2 : z ∉ maximalIdeal (X.Os x) ^ 2 := by
    intro h2
    exact hj.ne_zero () ((Ideal.toCotangent_eq_zero _ _).mpr (by simpa using h2))
  have := IsRegularLocalRing.quotient_singleton hz h2
  have : IsDomain (X.Os x ⧸ Ideal.span {z}) := IsRegularLocalRing.isDomain _
  have hp : (Ideal.span {z}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp this
  have hz0 : z ≠ 0 := fun e => h2 (by rw [e]; exact zero_mem _)
  exact (Ideal.span_singleton_prime hz0).mp hp

lemma mem_maximalIdeal_of_span {R : Type*} [CommRing R] [IsLocalRing R] {I : Ideal R} {z : R}
    (h : I = Ideal.span {z}) (ne : I ≠ ⊤) : z ∈ maximalIdeal R := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  exact fun hu => ne (h.trans (Ideal.span_singleton_eq_top.mpr hu))

variable {V : Scheme.{0}} {f : V ⟶ Sp k}

open Classical in
lemma stalk_prod_labels {ι : Type} [Fintype ι] {D : ι → V.IdealSheafData} {v : V}
    {z : Scheme.Hom.active v D → V.Os v}
    (hz : ∀ i : Scheme.Hom.active v D, (D i).stalk v = Ideal.span {z i}) :
    (∏ i, D i).stalk v = Ideal.span {∏ i, z i} := by
  rw [stalk_prod, ← Fintype.prod_subtype_mul_prod_subtype (fun i => v ∈ (D i).support)]
  have h1 : ∏ i : {i // ¬ v ∈ (D i).support}, (D i).stalk v = 1 :=
    Finset.prod_eq_one fun i _ => by
      have := i.2
      rw [mem_support_iff_stalk_ne_top, not_not] at this
      rw [this, Ideal.one_eq_top]
  rw [h1, mul_one]
  simp_rw [hz]
  convert Ideal.prod_span_singleton _ _

/-- Two SNC families with the same union have equally many labels through each point. -/
lemma card_active_eq {ι κ : Type} [Finite ι] [Finite κ] {I : ι → V.IdealSheafData}
    {J : κ → V.IdealSheafData} (hI : f.SNC I) (hJ : f.SNC J)
    (h : ∀ y, (∃ i, y ∈ (I i).support) ↔ ∃ j, y ∈ (J j).support) (v : V) :
    Nat.card (Scheme.Hom.active v I) = Nat.card (Scheme.Hom.active v J) := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  have e : (∏ i, I i) = ∏ j, J j := by
    rw [← boundaryIdeal_eq_prod (D := {y | ∃ i, y ∈ (I i).support}) hI (fun _ => Iff.rfl),
      boundaryIdeal_eq_prod hJ (fun y => h y)]
  obtain ⟨z, hz, ez⟩ := (hI.sncAt v).coord
  obtain ⟨w, hw, ew⟩ := (hJ.sncAt v).coord
  have hs := congrArg (fun K => K.stalk v) e
  rw [stalk_prod_labels ez, stalk_prod_labels ew] at hs
  have := (hI.sncAt v).smoothAt.isDomain
  have ha := Ideal.span_singleton_eq_span_singleton.mp hs
  have pz (a : Scheme.Hom.active v I) : Prime (z a) :=
    prime_of_coord (mem_maximalIdeal_of_span (ez a) ((mem_support_iff_stalk_ne_top _).mp a.2))
      (hz.restrict (Function.injective_of_subsingleton (fun _ : Unit => a)))
  have pw (a : Scheme.Hom.active v J) : Prime (w a) :=
    prime_of_coord (mem_maximalIdeal_of_span (ew a) ((mem_support_iff_stalk_ne_top _).mp a.2))
      (hw.restrict (Function.injective_of_subsingleton (fun _ : Unit => a)))
  have r := prime_factors_unique (f := Finset.univ.val.map z) (g := Finset.univ.val.map w)
    (fun x hx => by obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hx; exact pz a)
    (fun x hx => by obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hx; exact pw a)
    (by simpa only [Finset.prod_eq_multiset_prod] using ha)
  have := Multiset.card_eq_card_of_rel r
  simpa [Nat.card_eq_fintype_card] using this

section Chart

variable (π : X ⟶ Sp k)

/-- An étale chart in which `T` is the union of chart-local labels `W` and the pulled-back
global labels `E`, all together SNC. -/
structure Chart (T : Set X) {ε : Type} (E : ε → X.IdealSheafData) where
  U : Scheme.{0}
  p : U ⟶ X
  [etale : Etale p]
  ι : Type
  [finite : Finite ι]
  W : ι → U.IdealSheafData
  snc : (p ≫ π).SNC (Sum.elim W fun j => (E j).comap p)
  union : ∀ y, p y ∈ T ↔ (∃ i, y ∈ (W i).support) ∨ ∃ j, p y ∈ (E j).support

attribute [instance] Chart.etale Chart.finite

/-- `T` and the labels `E` have étale charts everywhere. -/
def Pair (T : Set X) {ε : Type} (E : ε → X.IdealSheafData) : Prop :=
  ∀ x, ∃ c : Chart π T E, x ∈ Set.range c.p

variable {π} {T : Set X} {ε : Type} {E : ε → X.IdealSheafData}

namespace Chart

variable (c : Chart π T E)

/-- Number of chart-local labels through a point. -/
def cnt (y : c.U) : ℕ := Nat.card (Scheme.Hom.active y c.W)

/-- All chart-local labels pass through the point. -/
def Centred (y : c.U) : Prop := ∀ i, y ∈ (c.W i).support

lemma card_active_sum [Finite ε] (y : c.U) :
    Nat.card (Scheme.Hom.active y (Sum.elim c.W fun j => (E j).comap c.p)) =
      c.cnt y + Nat.card {j // c.p y ∈ (E j).support} := by
  rw [Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
  congr 1
  exact Nat.card_congr (Scheme.Hom.activeComap c.p y E)

lemma mem_supports (y : c.U) :
    c.p y ∈ T ↔ ∃ s, y ∈ ((Sum.elim c.W fun j => (E j).comap c.p) s).support := by
  rw [c.union, Sum.exists]
  simp only [Sum.elim_inl, Sum.elim_inr, mem_support_comap]

/-- The count does not depend on the chart. -/
lemma cnt_eq [Finite ε] (c' : Chart π T E) {y : c.U} {y' : c'.U} (h : c.p y = c'.p y') :
    c.cnt y = c'.cnt y' := by
  obtain ⟨v, hv, hv'⟩ := Scheme.Pullback.exists_preimage_pullback y y' h
  let a := Limits.pullback.fst c.p c'.p
  let b := Limits.pullback.snd c.p c'.p
  have : Smooth a := inferInstanceAs (Smooth (Limits.pullback.fst c.p c'.p))
  have : Smooth b := inferInstanceAs (Smooth (Limits.pullback.snd c.p c'.p))
  have hF := c.snc.precomp a
  have hG := c'.snc.precomp b
  have e : b ≫ c'.p ≫ π = a ≫ c.p ≫ π := by
    rw [← Category.assoc, ← Limits.pullback.condition, Category.assoc]
  rw [e] at hG
  have hu (w : ↥(Limits.pullback c.p c'.p)) :
      (∃ s, w ∈ (((Sum.elim c.W fun j => (E j).comap c.p) s).comap a).support) ↔
      ∃ s, w ∈ (((Sum.elim c'.W fun j => (E j).comap c'.p) s).comap b).support := by
    simp only [mem_support_comap]
    rw [← c.mem_supports, ← c'.mem_supports]
    change (a ≫ c.p) w ∈ T ↔ (b ≫ c'.p) w ∈ T
    rw [Limits.pullback.condition]
  have hc := card_active_eq hF hG hu v
  rw [Nat.card_congr (Scheme.Hom.activeComap a v _),
    Nat.card_congr (Scheme.Hom.activeComap b v _)] at hc
  change Nat.card (Scheme.Hom.active (a v) _) = Nat.card (Scheme.Hom.active (b v) _) at hc
  rw [hv, hv', c.card_active_sum, c'.card_active_sum, h] at hc
  exact Nat.add_right_cancel hc

/-- Near a point, only labels through the point occur. -/
def nbhd (y : c.U) : c.U.Opens where
  carrier := {y' | ∀ i, y' ∈ (c.W i).support → y ∈ (c.W i).support}
  is_open' := by
    have : {y' | ∀ i, y' ∈ (c.W i).support → y ∈ (c.W i).support} =
        ⋂ i, {y' | y' ∈ (c.W i).support → y ∈ (c.W i).support} := by
      ext; simp
    rw [this]
    refine isOpen_iInter_of_finite fun i => ?_
    by_cases hi : y ∈ (c.W i).support
    · simp [hi]
    · simp only [hi, imp_false]
      exact (c.W i).support.isClosed.isOpen_compl

lemma mem_nbhd (y : c.U) : y ∈ c.nbhd y := fun _ h => h

lemma cnt_le_of_mem_nbhd {y y' : c.U} (h : y' ∈ c.nbhd y) : c.cnt y' ≤ c.cnt y :=
  Nat.card_le_card_of_injective (fun i => ⟨i.val, h i.val i.2⟩)
    fun _ _ e => Subtype.ext (by simpa using congrArg Subtype.val e)

/-- Restrict to the neighbourhood of a point and keep the labels through it. -/
def centre (y : c.U) : Chart π T E where
  U := c.nbhd y
  p := (c.nbhd y).ι ≫ c.p
  ι := Scheme.Hom.active y c.W
  W i := (c.W i.val).comap (c.nbhd y).ι
  snc := by
    have h := (c.snc.precomp (c.nbhd y).ι).restrict
      (e := Sum.map (Subtype.val : Scheme.Hom.active y c.W → c.ι) id)
      (Sum.map_injective.mpr ⟨Subtype.val_injective,
        Function.injective_id⟩)
    rw [Category.assoc]
    convert h using 2
    funext s
    rcases s with i | j
    · rfl
    · simp [comap_comp]
  union y' := by
    rw [Scheme.Hom.comp_apply, c.union]
    simp only [mem_support_comap]
    constructor
    · rintro (⟨i, hi⟩ | h)
      · exact .inl ⟨⟨i, y'.2 i hi⟩, hi⟩
      · exact .inr h
    · rintro (⟨i, hi⟩ | h)
      · exact .inl ⟨i.val, hi⟩
      · exact .inr h

lemma centred_centre (y : c.U) : (c.centre y).Centred ⟨y, c.mem_nbhd y⟩ := by
  intro i
  exact (mem_support_comap (c.W i.val) (c.nbhd y).ι _).mpr i.2

lemma Centred.cnt {y : c.U} (h : c.Centred y) : c.cnt y = Nat.card c.ι :=
  Nat.card_congr ⟨Subtype.val, fun i => ⟨i, h i⟩, fun _ => rfl, fun _ => rfl⟩

end Chart

namespace Pair

variable (h : Pair π T E)

/-- Number of chart-local labels through a point, in any chart. -/
def mult (x : X) : ℕ := (h x).choose.cnt (h x).choose_spec.choose

lemma mult_eq [Finite ε] (c : Chart π T E) (y : c.U) : h.mult (c.p y) = c.cnt y :=
  Chart.cnt_eq _ c (h (c.p y)).choose_spec.choose_spec

include h in
lemma exists_centred (x : X) :
    ∃ (c : Chart π T E) (y : c.U), c.p y = x ∧ c.Centred y := by
  obtain ⟨c, y, rfl⟩ := h x
  exact ⟨c.centre y, ⟨y, c.mem_nbhd y⟩, rfl, c.centred_centre y⟩

lemma isClosed_le [Finite ε] (N : ℕ) : IsClosed {x | N ≤ h.mult x} := by
  refine isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun x hx => ?_)
  obtain ⟨c, y, rfl⟩ := h x
  refine ⟨c.p '' c.nbhd y, ?_, c.p.isOpenMap _ (c.nbhd y).isOpen, ⟨y, c.mem_nbhd y, rfl⟩⟩
  rintro _ ⟨y', hy', rfl⟩
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le, h.mult_eq] at hx ⊢
  exact (c.cnt_le_of_mem_nbhd hy').trans_lt hx

variable (N : ℕ)

/-- The points with at least `N` chart-local labels. -/
def centreSet : Set X := {x | N ≤ h.mult x}

/-- Reduced ideal of the centre. -/
def centreIdeal : X.IdealSheafData := boundaryIdeal (h.centreSet N)

variable {h N}

lemma comap_centreIdeal_of_lt [Finite ε] (c : Chart π T E) (hc : Nat.card c.ι < N) :
    (h.centreIdeal N).comap c.p = ⊤ := by
  rw [centreIdeal, ← boundaryIdeal_comap]
  have : c.p ⁻¹' h.centreSet N = ∅ := by
    ext y
    simp only [centreSet, Set.mem_preimage, Set.mem_setOf_eq, h.mult_eq, Set.mem_empty_iff_false,
      iff_false, not_le]
    exact (Finite.card_subtype_le _).trans_lt hc
  rw [this, boundaryIdeal_empty]

lemma card_eq_iff (c : Chart π T E) (y : c.U) :
    c.cnt y = Nat.card c.ι ↔ ∀ i, y ∈ (c.W i).support := by
  refine ⟨fun he i => ?_, fun hy => (Chart.Centred.cnt c hy)⟩
  by_contra hi
  exact (Finite.card_subtype_lt (p := fun j => y ∈ (c.W j).support) hi).ne he

lemma isReduced_stratum (c : Chart π T E) :
    IsReduced (⨆ i, c.W i).subscheme := by
  have hs := c.snc.stratum_range (i := (⨆ i, c.W i).subschemeι) (e := Sum.inl)
    (m := (Empty.elim : Empty → c.ι ⊕ ε)) Sum.inl_injective (fun a => a.elim)
    (fun _ b => b.elim) (by rw [ker_subschemeι]; rfl)
  have := hs.smooth
  exact Smooth.isReduced ((⨆ i, c.W i).subschemeι ≫ c.p ≫ π)

lemma comap_centreIdeal_of_eq [Finite ε] (c : Chart π T E) (hc : Nat.card c.ι = N) :
    (h.centreIdeal N).comap c.p = ⨆ i, c.W i := by
  rw [centreIdeal, ← boundaryIdeal_comap]
  have e : c.p ⁻¹' h.centreSet N = ((⨆ i, c.W i).support : Set c.U) := by
    ext y
    simp only [centreSet, Set.mem_preimage, Set.mem_setOf_eq, h.mult_eq, support_iSup,
      TopologicalSpace.Closeds.coe_iInf, Set.mem_iInter, SetLike.mem_coe]
    rw [← card_eq_iff, ← hc]
    exact ⟨fun h' => le_antisymm (Finite.card_subtype_le _) h', fun h' => h'.ge⟩
  have := isReduced_stratum c
  rw [e, boundaryIdeal_of_isClosed (⨆ i, c.W i).support.isClosed]
  exact vanishingIdeal_support_of_reduced _

lemma smoothIdeal_centre [CharZero k] [Smooth π] [Finite ε] (hb : ∀ x, h.mult x ≤ N) :
    π.SmoothIdeal (h.centreIdeal N) := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  refine ⟨(h.centreIdeal N).fg, fun x hx => ?_⟩
  have hZ : x ∈ h.centreSet N := (mem_support_boundaryIdeal (h.isClosed_le N)).mp hx
  obtain ⟨c, y, rfl, hy⟩ := h.exists_centred x
  have hcard : Nat.card c.ι = N := by
    rw [← Chart.Centred.cnt c hy, ← h.mult_eq]
    exact le_antisymm (hb _) hZ
  obtain ⟨z, hz, ez⟩ := (c.snc.sncAt y).coord
  let e : c.ι → Scheme.Hom.active y (Sum.elim c.W fun j => (E j).comap c.p) :=
    fun i => ⟨.inl i, hy i⟩
  have he : Function.Injective e := fun a b hab => Sum.inl_injective (congrArg Subtype.val hab)
  have hst : ((h.centreIdeal N).stalk (c.p y)).map (c.p.mapOs y) =
      Ideal.span (Set.range (z ∘ e)) := by
    rw [← stalk_comap, comap_centreIdeal_of_eq c hcard, stalk_iSup, Ideal.span_range_eq_iSup]
    exact iSup_congr fun i => ez (e i)
  have : IsNoetherianRing (X.Os (c.p y)) :=
    inferInstanceAs (IsNoetherianRing (X.presheaf.stalk _))
  exact exists_coord_of_map (π.smoothAt _) (IsNoetherian.noetherian _)
    ((mem_support_iff_stalk_ne_top _).mp hx) (hz.restrict he) hst

end Pair

end Chart

end OAI.NumberTheory.Vojta.Geometry.Strata
