module

public import OAI.NumberTheory.Transcendence.Groups.Affine.Null
public import OAI.NumberTheory.Transcendence.Groups.Affine.Rational

/-!
# Rational points and components

On an affine algebraic set defined over an algebraically closed field K
inside ℂ, the K-rational points are Zariski dense.
Consequently the irreducible components are also defined over K.

In particular, for any point its closure over K is irreducible.
For general K the components form one orbit.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Set

variable {X : Type} [Preaffine X] {s t u : Set X}

/-! ## Components in a dense subset -/

theorem ZIrreducible.of_dense (hs : ZIrreducible s) (h : s ⊆ Groups.zClosure t)
    (h' : t ⊆ Groups.zClosure s) : ZIrreducible t := by
  rw [← zIrreducible_zClosure_iff, ← Set.Subset.antisymm
    (zClosure_minimal h zClosed_zClosure) (zClosure_minimal h' zClosed_zClosure)]
  exact hs.zClosure

theorem ZIrreducible.of_subset_zClosure (hs : ZIrreducible s)
    (h : s ⊆ t) (h' : t ⊆ Groups.zClosure s) : ZIrreducible t :=
  hs.of_dense (h.trans subset_zClosure) h'

theorem ZIrreducible.inter_zClosure (hs : ZIrreducible s) (h : s ⊆ t) :
    ZIrreducible (t ∩ Groups.zClosure s) :=
  hs.of_subset_zClosure (subset_inter h subset_zClosure) inter_subset_right

theorem ZIsComponent.inter_zClosure_eq (hs : ZIsComponent s t) :
    t ∩ zClosure s = s :=
  (hs.eq (hs.irreducible.inter_zClosure hs.subset) inter_subset_left
    (subset_inter hs.subset subset_zClosure)).symm

section

namespace ZIsComponent

variable [ZFiniteType X]

theorem zClosure_dense_inter (hu : ZIsComponent u t) (h : s ⊆ t) (hd : t ⊆ zClosure s) :
    zClosure (s ∩ u) = zClosure u := by
  apply Set.Subset.antisymm (zClosure_mono inter_subset_right)
  obtain ⟨v,hv,hne,hsub⟩ := hu.exists_open
  rw [← hu.irreducible.zClosure_inter hv (hne.mono (subset_inter hsub inter_subset_right))]
  apply zClosure_minimal _ zClosed_zClosure
  calc u ∩ v
    _ ⊆ v ∩ zClosure s := subset_inter inter_subset_right
      (inter_subset_left.trans (hu.subset.trans hd))
    _ ⊆ zClosure (v ∩ s) := hv.inter_zClosure
    _ ⊆ zClosure (s ∩ u) :=
      zClosure_mono fun _ ⟨hx,hy⟩ => ⟨hy, hsub ⟨h hy,hx⟩⟩

theorem dense_inter (hu : ZIsComponent u t) (h : s ⊆ t) (hd : t ⊆ zClosure s) :
    ZIsComponent (s ∩ u) s := by
  have e := hu.zClosure_dense_inter h hd
  refine ⟨?_, inter_subset_left, fun v hv hvs huv => subset_inter hvs ?_⟩
  · rw [← zIrreducible_zClosure_iff, e]
    exact hu.irreducible.zClosure
  · refine (subset_inter (hvs.trans h) subset_zClosure).trans <|
      hu.maximal (hv.inter_zClosure (hvs.trans h)) inter_subset_left
        (subset_inter hu.subset ?_)
    exact subset_zClosure.trans (e ▸ zClosure_mono huv)

theorem extend (hu : ZIsComponent u s) (h : s ⊆ t) (hd : t ⊆ zClosure s) :
    ZIsComponent (t ∩ zClosure u) t := by
  obtain ⟨v,hv,huv⟩ := hu.irreducible.exists_component (hu.subset.trans h)
  rw [hu.eq (hv.dense_inter h hd).irreducible inter_subset_left (subset_inter hu.subset huv),
    hv.zClosure_dense_inter h hd, hv.inter_zClosure_eq]
  exact hv

theorem zClosure_component (hu : ZIsComponent u s) : ZIsComponent (zClosure u) (zClosure s) := by
  have := hu.extend subset_zClosure (Subset.rfl (s := Groups.zClosure s))
  rwa [inter_eq_self_of_subset_right (zClosure_mono hu.subset)] at this

end ZIsComponent

end

/-! ## Rational points and algebra points -/

variable [HasSigma X] [RationalFrame X]
variable {K : Type} [Field K] [Algebra K ℂ]

omit [RationalFrame X] in
instance : IsReduced (rcoords K s) :=
  isReduced_of_injective (rcoordsMap K s) rcoordsMap_injective

theorem DefinedOver.isRationalPoint_iff_rcoords [ZSeparated s]
    (hs : DefinedOver K s) {x : s} :
    IsRationalPoint K x.val ↔
      ∀ f : rcoords K s, f.val x ∈ Set.range (algebraMap K ℂ) := by
  simp only [← isRationalPoint_iff]
  refine ⟨fun h f => (rationalOn_rcoord f).isRationalPoint h, fun h σ hσ => ?_⟩
  let y : s := ⟨_, hs σ hσ x.prop⟩
  have e : y = x := (zInducing_rcoords (K := K)).injective <| funext fun f =>
    ((rationalOn_rcoord f).twist_eq hσ (x := x) (x' := y) rfl).symm.trans (h f σ hσ)
  exact congrArg Subtype.val e

theorem DefinedOver.exists_isRationalPoint_algHom [Affine s]
    (hs : DefinedOver K s) (φ : rcoords K s →ₐ[K] K) :
    ∃ x : s, IsRationalPoint K x.val ∧ ∀ f : rcoords K s, f.val x = algebraMap K ℂ (φ f) := by
  obtain ⟨x,hx⟩ := hs.bijective_rpoint.2 ((Algebra.ofId K ℂ).comp φ)
  exact ⟨x, hs.isRationalPoint_iff_rcoords.mpr fun f => ⟨φ f, (DFunLike.congr_fun hx f).symm⟩,
    DFunLike.congr_fun hx⟩

/-! ## Density and components -/

section

variable [Affine X] [IsAlgClosed K]

theorem ZClosed.zClosure_isRationalPoint (hs : ZClosed s) (hd : DefinedOver K s) :
    zClosure {x | x ∈ s ∧ IsRationalPoint K x} = s := by
  set t := {x | x ∈ s ∧ IsRationalPoint K x}
  have ht : DefinedOver K t := .of_isRationalPoint fun _ h => h.2
  apply Set.Subset.antisymm (zClosure_minimal (fun _ (h : _ ∈ t) => h.1) hs)
  rw [← ht.zClosureOver_eq]
  have := hs.affine
  have := hd.finiteType_rcoords
  refine fun x hx => mem_zClosureOver_iff.mpr fun f hf he hz => ?_
  let g := (hf.restrict s).rcoord (he.restrict s)
  have hg : g = 0 := by
    apply eq_zero_of_forall_algHom K K
    intro φ
    obtain ⟨y,hy,e⟩ := hd.exists_isRationalPoint_algHom φ
    apply (algebraMap K ℂ).injective
    rw [← e, map_zero]
    exact hz _ ⟨y.prop,hy⟩
  exact congrFun (congrArg Subtype.val hg) ⟨x,hx⟩

theorem ZConstructible.zClosure_isRationalPoint_of_closure (hs : ZConstructible s)
    (hd : DefinedOver K (zClosure s)) :
    zClosure {x | x ∈ s ∧ IsRationalPoint K x} = zClosure s := by
  apply Set.Subset.antisymm
    (zClosure_mono fun _ (h : _ ∈ {x | x ∈ s ∧ IsRationalPoint K x}) => h.1)
  obtain ⟨u,hu,hsub,hde⟩ := hs.exists_relative_dense_open subset_zClosure (Subset.refl _)
  refine hde.trans (zClosure_minimal ?_ zClosed_zClosure)
  rw [inter_comm, ← zClosed_zClosure.zClosure_isRationalPoint hd]
  exact hu.inter_zClosure.trans (zClosure_mono fun _ h => ⟨hsub ⟨h.2.1,h.1⟩,h.2.2⟩)

theorem ZConstructible.zClosure_isRationalPoint (hs : ZConstructible s)
    (hd : DefinedOver K s) :
    zClosure {x | x ∈ s ∧ IsRationalPoint K x} = zClosure s :=
  hs.zClosure_isRationalPoint_of_closure hd.zClosure

/-- Each component is defined over K. -/
theorem ZIsComponent.definedOver (ht : ZIsComponent t s)
    (hs : DefinedOver K s) :
    DefinedOver K t := by
  let q := {x | x ∈ zClosure s ∧ IsRationalPoint K x}
  have hq : zClosure q = zClosure s := zClosed_zClosure.zClosure_isRationalPoint hs.zClosure
  have ht' := ht.zClosure_component
  have e := ht'.zClosure_dense_inter (fun x (hx : x ∈ q) => hx.1) hq.ge
  rw [zClosure_zClosure] at e
  rw [← ht.inter_zClosure_eq, ← e]
  exact hs.inter
    (DefinedOver.of_isRationalPoint fun _ (h : _ ∈ q ∩ zClosure t) => h.1.2).zClosure

/-- Closure with all conjugates preserves irreducibility. -/
theorem ZIrreducible.zClosureOver_irreducible (hs : ZIrreducible s) :
    ZIrreducible (zClosureOver K s) := by
  obtain ⟨t,ht,hst⟩ := hs.exists_component (subset_zClosureOver (K := K))
  have h := zClosureOver_minimal hst (ht.zClosed zClosed_zClosureOver)
    (ht.definedOver definedOver_zClosureOver)
  rw [h.antisymm ht.subset]
  exact ht.irreducible

theorem zIrreducible_zClosureOver_singleton (x : X) :
    ZIrreducible (zClosureOver K {x}) :=
  zIrreducible_singleton.zClosureOver_irreducible

end

end OAI.NumberTheory.Transcendence.Groups
