module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.Split

public section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.MumfordTate.A.Boundary

open AlgebraicGeometry Scheme IdealSheafData Scheme.Hom

universe u

variable {X : Scheme.{u}}
    {k : Type u} [Field k]
    {f : X ⟶ Sp k}
    {ι : Type*} [Fintype ι] {D : ι → X.IdealSheafData}

variable [CompactSpace X]

lemma prod_unfold (h : f.SNC D) :
    ∃ (n : ℕ) (E : Fin n → X.IdealSheafData),
      f.SNC E ∧ (∀ j, IsIrreducible ((E j).support : Set X)) ∧
      (∏ i, D i) = ∏ j, E j := by
  classical
  obtain ⟨n, E, p, hs, hir, hspl⟩ := h.split
  refine ⟨n, E, hs, hir, ?_⟩
  rw [← Finset.prod_fiberwise_of_maps_to
    (g := p) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  exact Finset.prod_congr rfl (fun i _ => hspl.prod i _ (by simp))

open IsLocalRing

omit [CompactSpace X] in
lemma snc_iff_jets [PerfectField k] [Smooth f] :
    f.SNC D ↔
    ∀ x : X, ∃ z : active x D → maximalIdeal (X.Os x),
      LinearIndependent (ResidueField (X.Os x)) (fun i => jet _ (z i)) ∧
      ∀ i : active x D, (D i).stalk x = Ideal.span {(z i).val} := by
  constructor
  · intro h x
    obtain ⟨z,hz,he⟩ := h.coord x
    have hx (i) := ((mem_support_iff_stalk_le _).mp i.property)
      ((he i).ge (Ideal.subset_span rfl))
    exact ⟨fun i => ⟨_,hx i⟩, ((f.smoothAt x).coord_iff_jet _).mp hz, he⟩
  · intro h
    have := LocallyOfFiniteType.isLocallyNoetherian f
    refine ⟨inferInstance, inferInstance, fun i => fg (D i), fun x => ?_⟩
    obtain ⟨z,hz,he⟩ := h x
    exact ⟨_, ((f.smoothAt x).coord_iff_jet z).mpr hz, he⟩

end OAI.NumberTheory.Transcendence.MumfordTate.A.Boundary
