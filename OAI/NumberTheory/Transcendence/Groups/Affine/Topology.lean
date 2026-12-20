module
public import OAI.NumberTheory.Transcendence.Groups.Affine.Basic
public import Mathlib.Topology.NoetherianSpace

/-!
# Zariski topology: ideals and irreducible components

* Vanishing ideals, zero loci, Noetherianity.
* Irreducibility and connectedness.
* Irreducible components and constructible sets.

We develop here results not needing the Nullstellensatz. In particular, many
arguments just use topology, and apply to preaffine spaces without any
finiteness assumptions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Set Topology TopologicalSpace

attribute [local instance high] zariski

variable {X Y : Type} [Preaffine X] [Preaffine Y]
variable {s t u : Set X} {x : X}

/-! ## Vanishing ideals -/

instance : IsReduced (coords X) := by
  constructor
  rintro f ⟨n, hn⟩
  refine Subtype.ext (funext fun x => ?_)
  change point x f = 0
  exact IsNilpotent.eq_zero ⟨n, by rw [← map_pow, hn, map_zero]⟩

/-- Restriction of coordinate functions to a subspace. -/
def coordsRestrict (s : Set X) : coords X →ₐ[ℂ] coords s := regular_subtype_val.pull

/-- The ideal of functions vanishing on a set. -/
def vanishingIdeal (s : Set X) : Ideal (coords X) := RingHom.ker (coordsRestrict s)

theorem mem_vanishingIdeal {f : coords X} :
    f ∈ vanishingIdeal s ↔ ∀ x ∈ s, f.val x = 0 :=
  ⟨fun h x hx => congrFun (congrArg Subtype.val (show coordsRestrict s f = 0 from h)) ⟨x, hx⟩,
    fun h => Subtype.ext (funext fun x => h x.val x.prop)⟩

theorem vanishingIdeal_anti (h : s ⊆ t) : vanishingIdeal t ≤ vanishingIdeal s :=
  fun _ hf => mem_vanishingIdeal.mpr fun x hx => mem_vanishingIdeal.mp hf x (h hx)

theorem vanishingIdeal_singleton (x : X) :
    vanishingIdeal {x} = RingHom.ker (point x) := by
  ext
  simp [mem_vanishingIdeal, RingHom.mem_ker]

@[simp] theorem vanishingIdeal_eq_top_iff : vanishingIdeal s = ⊤ ↔ s = ∅ := by
  rw [Ideal.eq_top_iff_one, mem_vanishingIdeal, eq_empty_iff_forall_notMem]
  simp

/-! ## Zero loci -/

/-- Zero locus of an ideal. -/
def zeroLocus (I : Ideal (coords X)) : Set X := {x | ∀ f ∈ I, f.val x = 0}

variable {I J : Ideal (coords X)}

theorem mem_zeroLocus : x ∈ zeroLocus I ↔ ∀ f ∈ I, f.val x = 0 := .rfl

theorem le_vanishingIdeal_iff : I ≤ vanishingIdeal s ↔ s ⊆ zeroLocus I :=
  ⟨fun h x hx _ hf => mem_vanishingIdeal.mp (h hf) x hx,
    fun h f hf => mem_vanishingIdeal.mpr fun _ hx => h hx f hf⟩

@[simp] theorem zeroLocus_vanishingIdeal : zeroLocus (vanishingIdeal s) = zClosure s := by
  ext
  simp only [mem_zeroLocus, mem_vanishingIdeal, mem_zClosure_iff]

theorem vanishingIdeal_le_iff : vanishingIdeal s ≤ vanishingIdeal t ↔ t ⊆ zClosure s := by
  rw [le_vanishingIdeal_iff, zeroLocus_vanishingIdeal]

/-! ## Noetherianity -/

theorem ZClosed.vanishingIdeal_lt (hs : ZClosed s) (h : s ⊂ t) :
    vanishingIdeal t < vanishingIdeal s :=
  lt_of_le_not_ge (vanishingIdeal_anti h.1) (by
    rw [vanishingIdeal_le_iff, hs.zClosure_eq]
    exact h.2)

instance [ZFiniteType X] : NoetherianSpace X :=
  ((noetherianSpace_TFAE X).out 1 2).mpr <|
    StrictAnti.wellFoundedLT (f := fun s : Closeds X => vanishingIdeal (s : Set X))
      (fun s _ h => ZClosed.vanishingIdeal_lt s.isClosed h)

section

variable [ZFiniteType X]

theorem isCompact_zariski (s : Set X) : IsCompact s :=
  noetherianSpace_iff_isCompact.mp inferInstance s

end

/-! ## Irreducibility -/

theorem ZIrreducible.isIrreducible (h : ZIrreducible s) : IsIrreducible s := h

theorem ZIrreducible.nonempty (h : ZIrreducible s) : s.Nonempty := h.isIrreducible.nonempty

theorem ZIrreducible.image (h : ZIrreducible s) {f : X → Y} (hf : Regular f) :
    ZIrreducible (f '' s) :=
  h.isIrreducible.image f hf.continuous.continuousOn

@[simp] theorem zIrreducible_zClosure_iff :
    ZIrreducible (zClosure s) ↔ ZIrreducible s :=
  isIrreducible_iff_closure

theorem ZIrreducible.zClosure (h : ZIrreducible s) : ZIrreducible (zClosure s) :=
  zIrreducible_zClosure_iff.mpr h

@[simp] theorem zIrreducible_singleton : ZIrreducible ({x} : Set X) :=
  isIrreducible_singleton

theorem ZIrreducible.zClosure_inter (hs : ZIrreducible s) (ht : ZOpen t)
    (h : (s ∩ t).Nonempty) :
    Groups.zClosure (s ∩ t) = Groups.zClosure s :=
  Subset.antisymm (zClosure_mono inter_subset_left)
    (zClosure_minimal
      (subset_closure_inter_of_isPreirreducible_of_isOpen
        hs.isIrreducible.isPreirreducible ht h) zClosed_zClosure)

theorem zIrreducible_iff_union :
    ZIrreducible s ↔ s.Nonempty ∧
      ∀ t u : Set X, ZClosed t → ZClosed u → s ⊆ t ∪ u → s ⊆ t ∨ s ⊆ u :=
  and_congr_right' isPreirreducible_iff_isClosed_union_isClosed

theorem ZIrreducible.subset_union (hs : ZIrreducible s) (ht : ZClosed t) (hu : ZClosed u)
    (h : s ⊆ t ∪ u) : s ⊆ t ∨ s ⊆ u :=
  (zIrreducible_iff_union.mp hs).2 t u ht hu h

theorem ZInducing.zIrreducible_image {f : X → Y} (hf : ZInducing f) :
    ZIrreducible (f '' s) ↔ ZIrreducible s := by
  refine ⟨fun hs => zIrreducible_iff_union.mpr ⟨image_nonempty.mp hs.nonempty, ?_⟩,
    fun hs => hs.image hf.regular⟩
  intro t u ht hu h
  obtain ⟨t, ht', rfl⟩ := hf.zClosed_iff.mp ht
  obtain ⟨u, hu', rfl⟩ := hf.zClosed_iff.mp hu
  exact (hs.subset_union ht' hu' (image_subset_iff.mpr h)).imp
    image_subset_iff.mp image_subset_iff.mp

/-! ## Prime ideals -/

/-! ## Components -/

/-- Irreducible component of a subset. -/
structure ZIsComponent (t s : Set X) : Prop where
  irreducible : ZIrreducible t
  subset : t ⊆ s
  maximal : ∀ ⦃u⦄, ZIrreducible u → u ⊆ s → t ⊆ u → u ⊆ t

theorem ZIsComponent.eq (ht : ZIsComponent t s) (hu : ZIrreducible u)
    (hu' : u ⊆ s) (h : t ⊆ u) : t = u :=
  h.antisymm (ht.maximal hu hu' h)

theorem ZIsComponent.zClosed (h : ZIsComponent t s) (hs : ZClosed s) : ZClosed t := by
  rw [h.eq h.irreducible.zClosure (zClosure_minimal h.subset hs) subset_zClosure]
  exact zClosed_zClosure

theorem zIsComponent_image_val {u : Set s}
    (hu : u ∈ irreducibleComponents s) :
    ZIsComponent (Subtype.val '' u) s := by
  refine ⟨ZIrreducible.image hu.1 regular_subtype_val,
    image_subset_iff.mpr (fun x _ => x.prop), ?_⟩
  intro t ht hts h
  have e : (Subtype.val : s → X) '' (Subtype.val ⁻¹' t) = t :=
    image_preimage_eq_of_subset (by simpa using hts)
  have hi := zInducing_subtype_val.zIrreducible_image.mp (e.symm ▸ ht)
  exact (subset_of_eq e.symm).trans (image_mono (hu.2 hi (image_subset_iff.mp h)))

theorem ZIsComponent.preimage_val (ht : ZIsComponent t s) :
    Subtype.val ⁻¹' t ∈ irreducibleComponents s := by
  have e : (Subtype.val : s → X) '' (Subtype.val ⁻¹' t) = t :=
    image_preimage_eq_of_subset (by simpa using ht.subset)
  refine ⟨zInducing_subtype_val.zIrreducible_image.mp (by rw [e]; exact ht.irreducible), ?_⟩
  intro u hu h
  exact image_subset_iff.mp (ht.maximal (ZIrreducible.image hu regular_subtype_val)
    (image_subset_iff.mpr fun x _ => x.prop)
    ((subset_of_eq e.symm).trans (image_mono h)))

theorem ZIrreducible.exists_component (ht : ZIrreducible t) (h : t ⊆ s) :
    ∃ u, ZIsComponent u s ∧ t ⊆ u := by
  have e : (Subtype.val : s → X) '' (Subtype.val ⁻¹' t) = t :=
    image_preimage_eq_of_subset (by simpa using h)
  obtain ⟨u, hu, hu'⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    ((Subtype.val : s → X) ⁻¹' t)
    (zInducing_subtype_val.zIrreducible_image.mp (by rw [e]; exact ht))
  exact ⟨_, zIsComponent_image_val hu, (subset_of_eq e.symm).trans (image_mono hu')⟩

theorem ZIsComponent.exists_open [ZFiniteType X] (ht : ZIsComponent t s) :
    ∃ u, ZOpen u ∧ (s ∩ u).Nonempty ∧ s ∩ u ⊆ t := by
  obtain ⟨v, hv, hv', hv''⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ ht.preimage_val
  obtain ⟨u, hu, rfl⟩ := zInducing_subtype_val.zOpen_iff.mp hv
  obtain ⟨x, hx⟩ := hv'
  exact ⟨u, hu, ⟨x.val, x.prop, hx⟩, fun y hy => @hv'' ⟨y, hy.1⟩ hy.2⟩

/-! ## Constructible sets -/

theorem ZConstructible.induction {P : Set X → Prop} (hs : ZConstructible s)
    (op : ∀ s, ZOpen s → P s)
    (union : ∀ s t, P s → P t → P (s ∪ t))
    (compl : ∀ s, P s → P sᶜ) :
    P s :=
  IsConstructible.empty_union_induction (p := fun s _ => P s)
    (fun s h _ => op s h) (fun s _ t _ => union s t) (fun s _ => compl s) hs

theorem ZConstructible.dense_compl_frontier (hs : ZConstructible s) :
    Dense (frontier s)ᶜ := by
  refine hs.induction (P := fun s => Dense (frontier s)ᶜ) ?_ ?_ ?_
  · intro u hu
    rw [hu.isOpen.frontier_eq]
    intro x
    by_cases hx : x ∈ closure u
    · refine closure_mono ?_ hx
      exact fun _ hy h => h.2 hy
    · exact subset_closure (fun h => hx h.1)
  · intro u v hu hv
    refine (hu.inter_of_isOpen_left hv isClosed_frontier.isOpen_compl).mono ?_
    exact fun _ hx h => (frontier_union_subset u v h).elim (fun h => hx.1 h.1) (fun h => hx.2 h.2)
  · intro u hu
    rwa [frontier_compl]

/-- A dense constructible set contains a dense open. -/
theorem ZConstructible.exists_dense_open (hs : ZConstructible s) (hd : zClosure s = univ) :
    ∃ t, ZOpen t ∧ zClosure t = univ ∧ t ⊆ s := by
  refine ⟨_, isOpen_interior, ?_, interior_subset⟩
  rw [← closure_sdiff_frontier, show closure s = univ from hd, sdiff_eq, univ_inter]
  exact hs.dense_compl_frontier.closure_eq

variable [ZFiniteType X]

theorem ZOpen.zConstructible (hs : ZOpen s) : ZConstructible s :=
  IsRetrocompact.isConstructible hs (fun _ _ _ => isCompact_zariski _)

theorem ZClosed.zConstructible (hs : ZClosed s) : ZConstructible s :=
  isConstructible_compl.mp hs.compl.zConstructible

theorem ZConstructible.preimage {u : Set Y} (hu : ZConstructible u)
    {f : X → Y} (hf : Regular f) : ZConstructible (f ⁻¹' u) :=
  IsConstructible.preimage hf.continuous (fun _ _ _ _ _ _ => isCompact_zariski _) hu

/-- If `s` is constructible and dense in `t`, it contains a relatively open
dense subset of `t`. No irreducibility assumptions. -/
theorem ZConstructible.exists_relative_dense_open (hs : ZConstructible s)
    (h : s ⊆ t) (hd : t ⊆ zClosure s) :
    ∃ u, ZOpen u ∧ t ∩ u ⊆ s ∧ t ⊆ zClosure (t ∩ u) := by
  have hd' : zClosure ((Subtype.val : t → X) ⁻¹' s) = univ := by
    rw [zClosure_subtype_preimage h]
    exact eq_univ_of_forall fun x => hd x.prop
  obtain ⟨_, ho, hd, h⟩ := (hs.preimage regular_subtype_val).exists_dense_open hd'
  obtain ⟨u, hu, rfl⟩ := zInducing_subtype_val.zOpen_iff.mp ho
  refine ⟨u, hu, fun x hx => @h ⟨x, hx.1⟩ hx.2, ?_⟩
  simpa [image_preimage_eq_inter_range, inter_comm u] using zClosure_eq_univ_subtype_iff.mp hd

end OAI.NumberTheory.Transcendence.Groups
