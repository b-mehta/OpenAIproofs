module

public import OAI.NumberTheory.Transcendence.Geo.QC.Free
public import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeExact
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.Topology.Compactness.Compact

/-!
# Finiteness properties on ringed spaces

This file records stalk consequences of finite type / finite presentation /
vector bundle hypotheses and criteria for propagating facts at one stalk to a
neighborhood. It also shows how to extract finitely many generators over a
compact set. Finally we show that pullback preserves presentations, hence
quasi-coherence and the finiteness properties.

Highlights:
* `FTAt.eventually_surjective`, `FPAt.eventually_bijective`
* `FPAt.exists_homRegAt`: spreading a map from the stalk
* `FPAt.vbAt_of_free`
* `RingSh.freeSec`, `FreeOn.isBC_germ`: sections on compact opens
* `IsPullOn`: local realization of a pullback; preservation properties
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

variable {X : Type} [TopologicalSpace X]
variable {R : RingSh (TopSite X)} {M N P : ModSh R}
variable {x : X} {U : Set X} {ι κ : Type*}

namespace ModSh

open OAI.NumberTheory.Transcendence.QC

/-! ## Stalks -/

lemma FreeAt.exists_basis (h : M.FreeAt x ι) : Nonempty (Module.Basis ι (R x) (M x)) := by
  obtain ⟨g, _, hb⟩ := freeAt_iff.mp h
  exact ⟨.ofRepr (LinearEquiv.ofBijective (g x) hb.self_of_nhds).symm⟩

end ModSh

/-! ## Descending and lifting maps -/

namespace QC

lemma free_bijective_iff {A D : Type*} [Semiring A] [AddCommMonoid D] [Module A D]
    (f : (ι →₀ A) →ₗ[A] D) :
    Bijective f ↔ ∃ b : Module.Basis ι A D, ∀ i, b i = f (Finsupp.single i 1) := by
  constructor
  · intro h
    exact ⟨.ofRepr (LinearEquiv.ofBijective f h).symm, fun _ ↦ rfl⟩
  · rintro ⟨b, hb⟩
    have e : f = b.repr.symm.toLinearMap := free_ext fun i ↦ (hb i).symm
    rw [e]
    exact b.repr.symm.bijective

lemma linearCombination_bijective_iff {A D : Type*} [Semiring A] [AddCommMonoid D]
    [Module A D] (s : ι → D) :
    Bijective (Finsupp.linearCombination A s) ↔
      ∃ b : Module.Basis ι A D, ∀ i, b i = s i := by
  simp [free_bijective_iff]

end QC

namespace ModSh

open OAI.NumberTheory.Transcendence.QC

lemma freeOn_iff_basis :
    M.FreeOn U ι ↔ ∃ s : ι → M.Raw, (∀ i, M.RegOn U (s i)) ∧
      ∀ x ∈ U, ∃ b : Module.Basis ι (R x) (M x), ∀ i, b i = s i x := by
  constructor
  · rintro ⟨g, hg, hb⟩
    exact ⟨_, hg.column, fun x hx ↦ (free_bijective_iff _).mp (hb x hx)⟩
  · rintro ⟨s, hs, hb⟩
    exact ⟨fun x ↦ Finsupp.linearCombination (R x) (fun i ↦ s i x),
      homRegOn_linearCombination hs, fun x hx ↦
        (linearCombination_bijective_iff _).mpr (hb x hx)⟩

lemma freeAt_iff_basis [Finite ι] :
    M.FreeAt x ι ↔ ∃ s : ι → M.Raw, (∀ i, M.RegAt x (s i)) ∧
      ∀ᶠ y in 𝓝 x, ∃ b : Module.Basis ι (R y) (M y), ∀ i, b i = s i y := by
  rw [freeAt_iff]
  constructor
  · rintro ⟨g, hg, hb⟩
    exact ⟨_, hg.column, hb.mono fun _ ↦ (free_bijective_iff _).mp⟩
  · rintro ⟨s, hs, hb⟩
    exact ⟨fun y ↦ Finsupp.linearCombination (R y) (fun i ↦ s i y),
      homRegAt_linearCombination hs, hb.mono fun _ ↦ (linearCombination_bijective_iff _).mpr⟩

end ModSh

/-! ## Sections of a free sheaf -/

namespace RingSh

/-- A section on a compact set has uniformly finite support. -/
lemma free_support_finite (hU : IsCompact U) {s : (R.free ι).Raw}
    (hs : (R.free ι).RegOn U s) :
    ∃ I : Finset ι, ∀ x ∈ U, (s x).support ⊆ I := by
  classical
  obtain ⟨T, _, hT⟩ := hU.elim_nhds_subcover
    (fun x ↦ {y | (s y).support ⊆ (s x).support})
    (fun _ hx ↦ free_eventually_support (hs hx))
  refine ⟨T.biUnion fun x ↦ (s x).support, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, e⟩ := Set.mem_iUnion₂.mp (hT hx)
  exact fun i hi ↦ Finset.mem_biUnion.mpr ⟨y, hy, e hi⟩

variable (R ι)

/-- Canonical map from the free module on sections to sections of the
free sheaf. -/
def freeSec (V : Opens X) :
    (ι →₀ R.Sec V) →ₗ[R.Sec V] (R.free ι).Sec V :=
  Finsupp.linearCombination (R.Sec V) fun i ↦ (R.free_regOn_single_one V i).sec

variable {R ι} {V : Opens X}

lemma freeSec_app (v : ι →₀ R.Sec V) (x : X) (hx) (i : ι) :
    R.freeSec ι V v x hx i = v i x hx := by
  induction v using Finsupp.induction with
  | zero => simp
  | single_add j a v _ _ ih =>
    have hj : R.freeSec ι V (Finsupp.single j a) x hx i = Finsupp.single j a i x hx := by
      by_cases h : j = i <;> simp [freeSec, h]
    simp [hj, ih]

variable (R ι)

lemma injective_freeSec (V : Opens X) : Injective (R.freeSec ι V) := by
  intro v w e
  ext i x hx
  rw [← freeSec_app v, ← freeSec_app w, e]

lemma bijective_freeSec (hV : IsCompact (V : Set X) ∨ Finite ι) :
    Bijective (R.freeSec ι V) := by
  refine ⟨R.injective_freeSec ι V, fun s ↦ ?_⟩
  obtain ⟨I, hI⟩ : ∃ I : Finset ι, ∀ x ∈ V, (s.extend x).support ⊆ I := by
    rcases hV with hV | hι
    · exact free_support_finite hV s.regOn_extend
    · let := Fintype.ofFinite ι
      exact ⟨Finset.univ, fun _ _ ↦ Finset.subset_univ _⟩
  let c (i : ι) : R.Sec V := (ModSh.homRegOn_lapply i).sec s
  have hc (i : ι) : c i ≠ 0 → i ∈ I := by
    contrapose!
    intro hi
    ext x hx
    have hx' := hI x hx.down
    rw [s.extend_of_mem hx.down] at hx'
    exact Finsupp.notMem_support_iff.mp (mt (@hx' i) hi)
  refine ⟨Finsupp.onFinset I c hc, ?_⟩
  ext x hx i
  rw [freeSec_app]
  rfl

variable {R ι}

lemma freeSec_apply (v : ι →₀ R.Sec V) (x : X) (hx) :
    R.freeSec ι V v x hx = Finsupp.mapRange (R.germ V x hx) (map_zero _) v :=
  Finsupp.ext (freeSec_app v x hx)

end RingSh

namespace ModSh

variable {V : Opens X}

lemma HomRegOn.injective_sec {f : ∀ x, M x →ₗ[R x] N x}
    (hf : M.HomRegOn N V f) (hi : ∀ x ∈ V, Injective (f x)) :
    Injective hf.sec := by
  intro s t e
  ext x hx
  exact hi x hx.down (congrArg (fun v : N.Sec V ↦ v x hx) e)

lemma HomRegOn.bijective_sec {f : ∀ x, M x →ₗ[R x] N x}
    (hf : M.HomRegOn N V f) (hb : ∀ x ∈ V, Bijective (f x)) :
    Bijective hf.sec := by
  obtain ⟨g, hg, he⟩ := hf.exists_inverse V.isOpen hb
  refine ⟨hf.injective_sec (fun x hx ↦ (hb x hx).1), fun t ↦ ⟨hg.sec t, ?_⟩⟩
  ext x hx
  exact (he x hx.down).2 _

lemma FreeOn.isBC_germ (h : M.FreeOn V ι) (hV : IsCompact (V : Set X) ∨ Finite ι)
    (hx : (TopSite X).ptOver V x) :
    IsBC (R.germ V x hx) (M.germ V x hx) := by
  obtain ⟨f, hf, hb⟩ := h
  have hl := IsBC.of_bijective (hf.sec.comp (R.freeSec ι V)) surjective_id
    ((hf.bijective_sec hb).comp (R.bijective_freeSec ι hV))
  have hr := IsBC.of_bijective (f x) surjective_id (hb x hx.down)
  apply hl.of_comp
  exact (hr.comp (IsBC.finsupp (R.germ V x hx) ι)).congr (by simp) fun v ↦
    congrArg (f x) (R.freeSec_apply v x hx).symm

end ModSh

/-! ## Pullback -/

namespace ModSh

variable {Y : Type} [TopologicalSpace Y] {S : RingSh (TopSite Y)}

/-- A realization on `W` of a pullback of `M`. This pointwise interface lets us
also handle maps of ringed spaces defined on open subsets only (in particular
a ring hom on stalks needn't extend as a ring hom). As for `HomRegOn`, use
mainly on *open* `W`. -/
structure IsPullOn (M : ModSh R) (L : ModSh S)
    (W : Set Y) (f : Y → X)
    (σ : ∀ y, R (f y) → S y) (i : ∀ y, M (f y) → L y) : Prop where
  continuousAt : ∀ y ∈ W, ContinuousAt f y
  map_zero : ∀ y, σ y 0 = 0
  regAt_ring {y} : y ∈ W → ∀ ⦃s⦄, R.RegAt (f y) s →
    S.RegAt y (fun z ↦ σ z (s (f z)))
  regAt {y} : y ∈ W → ∀ ⦃s⦄, M.RegAt (f y) s →
    L.RegAt y (fun z ↦ i z (s (f z)))
  bc : ∀ y ∈ W, ∃ φ : R (f y) →+* S y, ⇑φ = σ y ∧ IsBC φ (i y)

namespace IsPullOn

open OAI.NumberTheory.Transcendence.QC

variable {L : ModSh S} {W : Set Y} {f : Y → X}
  {σ : ∀ y, R (f y) → S y} {i : ∀ y, M (f y) → L y}
  (h : IsPullOn M L W f σ i)

include h

lemma mono {W' : Set Y} (he : W' ⊆ W) : IsPullOn M L W' f σ i where
  continuousAt _ hy := h.continuousAt _ (he hy)
  map_zero := h.map_zero
  regAt_ring hy _ hs := h.regAt_ring (he hy) hs
  regAt hy _ hs := h.regAt (he hy) hs
  bc _ hy := h.bc _ (he hy)

variable {y : Y}

lemma regOn (hf : Set.MapsTo f W U) {s : M.Raw} (hs : M.RegOn U s) :
    L.RegOn W (fun y ↦ i y (s (f y))) :=
  fun _ hy ↦ h.regAt hy (hs (hf hy))

lemma freeOn (hf : Set.MapsTo f W U) (hm : M.FreeOn U ι) :
    L.FreeOn W ι := by
  obtain ⟨s, hs, hb⟩ := freeOn_iff_basis.mp hm
  refine freeOn_iff_basis.mpr ⟨_, fun j ↦ h.regOn hf (hs j), fun y hy ↦ ?_⟩
  obtain ⟨_, _, hbc⟩ := h.bc y hy
  obtain ⟨b, e⟩ := hb _ (hf hy)
  exact ⟨hbc.basis b, fun j ↦ by rw [IsBC.basis_apply, e]⟩

lemma freeAt (hy : W ∈ 𝓝 y) (hm : M.FreeAt (f y) ι) :
    L.FreeAt y ι := by
  obtain ⟨U, hU, hm'⟩ := hm
  exact ⟨W ∩ f ⁻¹' U, inter_mem hy (h.continuousAt y (mem_of_mem_nhds hy) hU),
    (h.mono Set.inter_subset_left).freeOn (fun _ h ↦ h.2) hm'⟩

end IsPullOn

end ModSh
end OAI.NumberTheory.Transcendence
