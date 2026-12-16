module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Model

/-!
# Local charts and upper half plane plots

Analytic support for the geometry of modular curve models.
-/

@[expose] public section
noncomputable section

open Filter Topology UpperHalfPlane MatrixGroups OAI.NumberTheory.Transcendence.Analytic

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

/-! ## `ChartAt` API -/

namespace ChartAt

variable {X Y Z W : Type*} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  [TopologicalSpace Z] [Plots Z] [TopologicalSpace W] [Plots W] {x : X} {z : Z} {f : X → Y}

lemma regAt (h : ChartAt f x) {k : Reg} : RegAt k f x := by
  obtain ⟨e, he, rfl⟩ := h
  exact (e.regAt he).mono k.le_hol

lemma map_nhds (h : ChartAt f x) : Filter.map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨e, he, rfl⟩ := h
  exact e.map_nhds_eq he

lemma exists_inverse (h : ChartAt f x) : ∃ g : Y → X, RegAt .hol g (f x) ∧
    (∀ᶠ t in 𝓝 x, g (f t) = t) ∧ (∀ᶠ t in 𝓝 (f x), f (g t) = t) := by
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨e.symm, e.symm_regAt (e.map_source he), e.eventually_left_inv he,
    e.eventually_right_inv (e.map_source he)⟩


lemma of_inverse (g : Y → X) (hf : RegAt .hol f x) (hg : RegAt .hol g (f x))
    (hl : ∀ᶠ t in 𝓝 x, g (f t) = t) (hr : ∀ᶠ t in 𝓝 (f x), f (g t) = t) :
    ChartAt f x := by
  obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp (hl.and hf.eventually)
  obtain ⟨V, hV, hv, hy⟩ := mem_nhds_iff.mp (hr.and hg.eventually)
  have hc : ContinuousOn f U := fun _ ht => (hU ht).2.continuousAt.continuousWithinAt
  have hd : ContinuousOn g V := fun _ ht => (hV ht).2.continuousAt.continuousWithinAt
  let e : PartialEquiv X Y := {
    toFun := f, invFun := g, source := U ∩ f ⁻¹' V, target := V ∩ g ⁻¹' U
    map_source' := fun t ht =>
      ⟨ht.2, show g (f t) ∈ U by rw [(hU ht.1).1]; exact ht.1⟩
    map_target' := fun t ht =>
      ⟨ht.2, show f (g t) ∈ V by rw [(hV ht.1).1]; exact ht.1⟩
    left_inv' := fun _ ht => (hU ht.1).1
    right_inv' := fun _ ht => (hV ht.1).1
  }
  exact ⟨RegChart.ofPartialEquiv e (hc.isOpen_inter_preimage ho hv)
    (hd.isOpen_inter_preimage hv ho) (fun _ ht => (hU ht.1).2) (fun _ ht => (hV ht.1).2),
    ⟨hx, hy⟩, rfl⟩


lemma congr (h : ChartAt f x) {f' : X → Y} (he : f =ᶠ[𝓝 x] f') : ChartAt f' x := by
  obtain ⟨g, hg, hl, hr⟩ := h.exists_inverse
  apply of_inverse g (h.regAt.congr he) (he.self_of_nhds ▸ hg)
  · filter_upwards [hl, he] with t ht ht'
    rwa [← ht']
  · rw [← he.self_of_nhds]
    have lt : Tendsto g (𝓝 (f x)) (𝓝 x) := by simpa [hl.self_of_nhds] using hg.continuousAt.tendsto
    filter_upwards [hr, lt.eventually he] with t ht ht'
    exact ht'.symm.trans ht

lemma comp {g : Y → Z} (hg : ChartAt g (f x)) (hf : ChartAt f x) :
    ChartAt (g ∘ f) x := by
  obtain ⟨e, he, rfl⟩ := hf
  obtain ⟨d, hd, rfl⟩ := hg
  refine ⟨e.trans d, ?_, rfl⟩
  rw [RegChart.trans_source]
  exact ⟨he, hd⟩

end ChartAt

/-! ## Upper half plane -/

instance : Plots ℍ := Plots.induced (fun z : ℍ => (z : ℂ))

variable {k : Reg} {X : Type*} [TopologicalSpace X] [Plots X]

@[fun_prop] lemma regAt_upper_coe {z : ℍ} : RegAt k (fun w : ℍ => (w : ℂ)) z :=
  regAt_induced _ continuous_coe

lemma regAt_upper_iff {f : X → ℍ} {x : X} :
    RegAt k f x ↔ RegAt k (fun t => (f t : ℂ)) x :=
  regAt_induced_iff _ isEmbedding_coe.isInducing

@[fun_prop] lemma regAt_ofComplex {z : ℂ} (hz : 0 < z.im) : RegAt k ofComplex z :=
  regAt_upper_iff.mpr (regAt_id.congr (eventuallyEq_coe_comp_ofComplex hz).symm)

lemma chart_upper_coe (z : ℍ) : ChartAt (fun w : ℍ => (w : ℂ)) z :=
  .of_inverse ofComplex regAt_upper_coe (regAt_ofComplex z.im_pos)
    (.of_forall ofComplex_apply) (eventuallyEq_coe_comp_ofComplex z.im_pos)

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
