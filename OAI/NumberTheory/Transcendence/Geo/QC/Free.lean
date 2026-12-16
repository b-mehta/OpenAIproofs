module

public import OAI.NumberTheory.Transcendence.Geo.QC.Defs

/-!
# Free sheaf API

Maps from a free sheaf are regular iff their columns are regular.
We include a criterion for testing properties of germs on generators.
Then basic generator/presentation methods including changing universes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

universe u v

variable {X : Type} [TopologicalSpace X]
variable {R : RingSh.{0,u} (TopSite X)} {M : ModSh.{0,u,v} R} {N : ModSh R}
variable {x : X} {U : Set X} {ι κ ι' κ' : Type*}

namespace ModSh

/-- Induct on a regular germ in a span. The predicate is on raw sections;
it can depend on regularity by using a conclusion of the form `RegAt ... → ...`. -/
lemma regAt_span_induction (P : M.Raw → Prop) {s : M.Raw} (hs : M.RegAt x s)
    {S : Set (M x)} (h : s x ∈ Submodule.span (R x) S)
    (mem : ∀ m ∈ S, ∃ t, M.RegAt x t ∧ t x = m ∧ P t)
    (congr : ∀ s t, M.RegAt x s → (∀ᶠ y in 𝓝 x, s y = t y) → P s → P t)
    (zero : P 0)
    (add : ∀ s t, M.RegAt x s → M.RegAt x t → P s → P t → P (s + t))
    (smul : ∀ a s, R.RegAt x a → M.RegAt x s → P s → P (a • s)) :
    P s := by
  have hex (m : M x) (hm : m ∈ Submodule.span (R x) S) :
      ∃ t, M.RegAt x t ∧ t x = m ∧ P t := by
    induction hm using Submodule.span_induction with
    | mem m hm => exact mem m hm
    | zero => exact ⟨0, M.regAt_zero x, rfl, zero⟩
    | add _ _ _ _ ih jh =>
      obtain ⟨s, hs, rfl, ps⟩ := ih
      obtain ⟨t, ht, rfl, pt⟩ := jh
      exact ⟨s + t, hs.add ht, rfl, add s t hs ht ps pt⟩
    | smul a _ _ ih =>
      obtain ⟨s, hs, rfl, ps⟩ := ih
      obtain ⟨t, ht, rfl⟩ := R.exists_regAt a
      exact ⟨t • s, ht.smul hs, rfl, smul t s ht hs ps⟩
  obtain ⟨t, ht, e, pt⟩ := hex _ h
  exact congr t s ht (ht.eventuallyEq hs e) pt

lemma regAt_apply_of_span {f : ∀ y, M y →ₗ[R y] N y} {S : Set (M x)}
    {s : M.Raw} (hs : M.RegAt x s) (h : s x ∈ Submodule.span (R x) S)
    (hf : ∀ m ∈ S, ∃ t, M.RegAt x t ∧ t x = m ∧ N.RegAt x (fun y ↦ f y (t y))) :
    N.RegAt x (fun y ↦ f y (s y)) := by
  refine regAt_span_induction (fun s ↦ N.RegAt x (fun y ↦ f y (s y))) hs h hf
    (fun _ _ _ e ht ↦ ht.congr (e.mono fun y hy ↦ congrArg (f y) hy)) ?_
    (fun s t _ _ hs ht ↦ ?_) (fun a s ha _ hs ↦ ?_)
  · simpa using! N.regAt_zero x
  · simpa using! hs.add ht
  · simpa using! ha.smul hs

lemma homRegOn_of_span {f : ∀ y, M y →ₗ[R y] N y} {s : ι → M.Raw}
    (hs : ∀ i, M.RegOn U (s i))
    (hg : ∀ x ∈ U, Submodule.span (R x) (Set.range (fun i ↦ s i x)) = ⊤)
    (hf : ∀ i, N.RegOn U (fun y ↦ f y (s i y))) :
    M.HomRegOn N U f := by
  intro x hx _ ht
  refine regAt_apply_of_span ht ((hg x hx).ge Submodule.mem_top) ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨_, hs i hx, rfl, hf i hx⟩

end ModSh

namespace QC

variable {A P : Type*} [Semiring A] [AddCommMonoid P]

lemma free_ext {B : Type*} [Semiring B] [Module B P] {σ : A →+* B}
    {f g : (ι →₀ A) →ₛₗ[σ] P}
    (h : ∀ i, f (Finsupp.single i 1) = g (Finsupp.single i 1)) :
    f = g := by
  ext i
  exact h i

variable [Module A P]

lemma linearCombination_columns (f : (ι →₀ A) →ₗ[A] P) :
    Finsupp.linearCombination A (fun i ↦ f (Finsupp.single i 1)) = f :=
  free_ext fun _ ↦ by simp

lemma span_columns (f : (ι →₀ A) →ₗ[A] P) :
    Submodule.span A (Set.range (fun i ↦ f (Finsupp.single i 1))) = LinearMap.range f := by
  rw [← Finsupp.range_linearCombination, linearCombination_columns]

lemma span_columns_top {f : (ι →₀ A) →ₗ[A] P} (hf : Surjective f) :
    Submodule.span A (Set.range (fun i ↦ f (Finsupp.single i 1))) = ⊤ := by
  rwa [span_columns, LinearMap.range_eq_top]

lemma span_generators :
    Submodule.span A (Set.range (fun i : ι ↦ Finsupp.single i (1 : A))) = ⊤ :=
  span_columns_top (f := LinearMap.id) surjective_id

end QC

namespace RingSh

lemma free_regAt_single {a : R.Raw} (ha : R.RegAt x a) (i : ι) :
    (R.free ι).RegAt x (fun y ↦ Finsupp.single i (a y)) :=
  free_regAt_iff.mpr (Free.regAt_single ha i)

variable (R) in
lemma free_regAt_single_one (x : X) (i : ι) :
    (R.free ι).RegAt x (fun _ ↦ Finsupp.single i 1) :=
  free_regAt_single (R.regAt_one x) i

variable (R) in
lemma free_regOn_single_one (U : Set X) (i : ι) :
    (R.free ι).RegOn U (fun _ ↦ Finsupp.single i 1) :=
  fun x _ ↦ R.free_regAt_single_one x i

lemma free_eventually_support {s : ∀ y, ι →₀ R y} (hs : (R.free ι).RegAt x s) :
    ∀ᶠ y in 𝓝 x, (s y).support ⊆ (s x).support :=
  Free.RegAt.eventually_support (free_regAt_iff.mp hs)

end RingSh

open QC

namespace ModSh

section

variable {f : ∀ y, (ι →₀ R y) →ₗ[R y] M y}

lemma HomRegOn.column (hf : (R.free ι).HomRegOn M U f) (i : ι) :
    M.RegOn U (fun y ↦ f y (Finsupp.single i 1)) :=
  hf.regOn (R.free_regOn_single_one U i)

lemma HomRegAt.column (hf : (R.free ι).HomRegAt M x f) (i : ι) :
    M.RegAt x (fun y ↦ f y (Finsupp.single i 1)) :=
  hf.regAt (R.free_regAt_single_one x i)

lemma homRegOn_from_free_iff :
    (R.free ι).HomRegOn M U f ↔
      ∀ i, M.RegOn U (fun y ↦ f y (Finsupp.single i 1)) :=
  ⟨HomRegOn.column,
    homRegOn_of_span (R.free_regOn_single_one U) (fun _ _ ↦ span_generators)⟩

lemma homRegAt_from_free_iff [Finite ι] :
    (R.free ι).HomRegAt M x f ↔
      ∀ i, M.RegAt x (fun y ↦ f y (Finsupp.single i 1)) := by
  refine ⟨HomRegAt.column, fun h ↦ ?_⟩
  refine HomRegOn.homRegAt ?_ (eventually_all.mpr fun i ↦ (h i).eventually)
  exact homRegOn_from_free_iff.mpr fun i _ hx ↦ hx i

lemma homRegOn_linearCombination {s : ∀ y, ι → M y}
    (hs : ∀ i, M.RegOn U (fun y ↦ s y i)) :
    (R.free ι).HomRegOn M U (fun y ↦ Finsupp.linearCombination (R y) (s y)) :=
  homRegOn_from_free_iff.mpr fun i ↦ by simpa using hs i

lemma homRegAt_linearCombination [Finite ι] {s : ∀ y, ι → M y}
    (hs : ∀ i, M.RegAt x (fun y ↦ s y i)) :
    (R.free ι).HomRegAt M x (fun y ↦ Finsupp.linearCombination (R y) (s y)) :=
  homRegAt_from_free_iff.mpr fun i ↦ by simpa using hs i

end

end ModSh

/-! ## Changing generator and relation sets -/

namespace QC

lemma exact_post_of_exact_pre {A B C D : Type*} [Zero D]
    {f : A → B} {p : B → C} {g : C → D}
    (hp : Surjective p) (h : Exact f (g ∘ p)) :
    Exact (p ∘ f) g := by
  rintro c
  constructor
  · obtain ⟨b, rfl⟩ := hp c
    intro e
    obtain ⟨a, rfl⟩ := (h b).mp e
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact h.apply_apply_eq_zero a

lemma surjective_lmapDomain (A : Type*) [Semiring A] {e : ι → κ} (h : Surjective e) :
    Surjective (Finsupp.lmapDomain A A e) :=
  Finsupp.mapDomain_surjective h

end QC

namespace ModSh

lemma homRegOn_lmapDomain (e : ι → κ) :
    (R.free ι).HomRegOn (R.free κ) U (fun y ↦ Finsupp.lmapDomain (R y) (R y) e) := by
  refine homRegOn_from_free_iff.mpr fun i ↦ ?_
  simpa using R.free_regOn_single_one U (e i)

/-- Remove duplicate columns of a presentation matrix. -/
lemma HomRegOn.dedup {f : ∀ y, (ι →₀ R y) →ₗ[R y] M y}
    (hf : (R.free ι).HomRegOn M U f) :
    ∃ (ι' : Type (max u v)) (e : ι → ι') (f' : ∀ y, (ι' →₀ R y) →ₗ[R y] M y),
      Surjective e ∧ (R.free ι').HomRegOn M U f' ∧
      ∀ y, f y = (f' y).comp (Finsupp.lmapDomain (R y) (R y) e) := by
  let s : ι → M.Raw := fun i y ↦ f y (Finsupp.single i 1)
  let ι' := ULift.{u} (Set.range s)
  let e : ι → ι' := fun i ↦ ⟨⟨s i, i, rfl⟩⟩
  refine ⟨ι', e, fun y ↦ Finsupp.linearCombination (R y) (fun i ↦ i.down.val y), ?_,
    homRegOn_linearCombination ?_, fun y ↦ free_ext fun i ↦ ?_⟩
  · rintro ⟨_, i, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨_, i, rfl⟩
    exact hf.column i
  · simp [e, s]

lemma PresOn.resize (h : M.PresOn U ι κ) :
    ∃ ι' κ' : Type (max u v), M.PresOn U ι' κ' := by
  obtain ⟨g, f, hg, hf, hs, he⟩ := h
  obtain ⟨ι', p, g', hp, hg', eg⟩ := hg.dedup
  obtain ⟨κ', q, f', hq, hf', ef⟩ := ((homRegOn_lmapDomain p).comp hf).dedup
  refine ⟨ι', κ', g', f', hg', hf', fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have h := hs y hy
    rw [eg] at h
    exact Surjective.of_comp h
  · have h := he y hy
    rw [eg] at h
    apply (surjective_lmapDomain (R y) hq).comp_exact_iff_exact.mp
    rw [← ef]
    rw [LinearMap.coe_comp]
    exact exact_post_of_exact_pre (surjective_lmapDomain (R y) hp) h

lemma PresAt.qcAt (h : M.PresAt x ι κ) : M.QCAt x := by
  obtain ⟨U, hx, hU⟩ := h
  obtain ⟨ι', κ', h'⟩ := hU.resize
  exact ⟨ι', κ', U, hx, h'⟩

lemma FPAt.qcAt (h : M.FPAt x) : M.QCAt x := by
  obtain ⟨_, _, _, _, h⟩ := h
  exact h.qcAt

lemma FP.qc (h : M.FP) : M.QC := fun x ↦ (h x).qcAt
lemma VB.qc (h : M.VB) : M.QC := h.fp.qc

lemma homRegOn_domLCongr (e : ι ≃ κ) :
    (R.free ι).HomRegOn (R.free κ) U (fun _ ↦ (Finsupp.domLCongr e).toLinearMap) := by
  refine homRegOn_from_free_iff.mpr fun i ↦ ?_
  simpa using R.free_regOn_single_one U (e i)

lemma FreeOn.reindex (h : M.FreeOn U ι) (e : ι ≃ ι') : M.FreeOn U ι' := by
  obtain ⟨g, hg, hb⟩ := h
  exact ⟨_, hg.comp (homRegOn_domLCongr e.symm),
    fun y hy ↦ (hb y hy).comp (Finsupp.domLCongr e.symm).bijective⟩

lemma FreeAt.vbAt [Finite ι] (h : M.FreeAt x ι) : M.VBAt x := by
  obtain ⟨U, hx, hU⟩ := h
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact ⟨Fin n, inferInstance, U, hx, hU.reindex e⟩

/-! ## Transport -/

section

variable {f : ∀ y, M y →ₗ[R y] N y}

lemma FreeOn.of_bijective (h : M.FreeOn U ι) (hf : M.HomRegOn N U f)
    (hb : ∀ y ∈ U, Bijective (f y)) :
    N.FreeOn U ι := by
  obtain ⟨g, hg, hb'⟩ := h
  exact ⟨_, hf.comp hg, fun y hy ↦ (hb y hy).comp (hb' y hy)⟩

lemma FreeAt.of_bijective (h : M.FreeAt x ι) (hf : M.HomRegAt N x f)
    (hb : ∀ᶠ y in 𝓝 x, Bijective (f y)) :
    N.FreeAt x ι := by
  obtain ⟨U, hx, hU⟩ := h
  obtain ⟨V, hx', hf'⟩ := hf.homRegOn
  have hm : (U ∩ V) ∩ {y | Bijective (f y)} ∈ 𝓝 x := inter_mem (inter_mem hx hx') hb
  exact ⟨_, hm,
    (hU.mono fun _ (h : _ ∈ (U ∩ V) ∩ {y | Bijective (f y)}) ↦ h.1.1).of_bijective
      (hf'.mono fun _ (h : _ ∈ (U ∩ V) ∩ {y | Bijective (f y)}) ↦ h.1.2)
      (fun _ (h : _ ∈ (U ∩ V) ∩ {y | Bijective (f y)}) ↦ h.2)⟩

end

/-! ## Examples -/

lemma homRegOn_lapply (i : ι) :
    (R.free ι).HomRegOn R.self U (fun _ ↦ Finsupp.lapply i) :=
  fun _ _ _ h ↦ (RingSh.free_regAt_iff.mp h).1 i

end ModSh

namespace RingSh

variable (R)

lemma freeOn_self (U : Set X) : R.self.FreeOn U Unit :=
  ⟨_, ModSh.homRegOn_lapply (), fun _ _ ↦ (Finsupp.uniqueAddEquiv ()).bijective⟩

variable (ι)

lemma freeOn_free (U : Set X) : (R.free ι).FreeOn U ι :=
  ⟨_, ModSh.homRegOn_id .., fun _ _ ↦ bijective_id⟩

end RingSh
end OAI.NumberTheory.Transcendence
