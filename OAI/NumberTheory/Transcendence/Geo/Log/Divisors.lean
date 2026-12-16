module

public import OAI.NumberTheory.Transcendence.Geo.Log.LogSch
public import OAI.NumberTheory.Transcendence.Geo.Ideal.FG

/-!
# Log structure from labels

`OAI.NumberTheory.Transcendence.LogSch.ofDivisors D` has as monoid the functions locally generating
monomials in the labelled ideals `D`. No hypotheses on the ideals needed for the
definitions/maps here; later mostly used with SNC divisors, then with better chart results.
In particular, unlike the full divisorial log structure, this has the intended monoid
even in families over non-normal bases.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology

namespace OAI.NumberTheory.Transcendence.LogSch

open AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{0}} {ι κ : Type*} (D : ι → X.IdealSheafData) {x : X}

/-- Submonoid of monomial ideals. -/
abbrev monomials := Submonoid.closure (Set.range D)

lemma mem_monomials (i : ι) : D i ∈ monomials D :=
  Submonoid.subset_closure (Set.mem_range_self _)

/-- Generators of monomial ideals on some neighborhood. -/
def divisorsSub (x : X) : Submonoid (X.Os x) where
  carrier := {a | ∃ I ∈ monomials D, ∃ s, X.RegAt x s ∧ s x = a ∧
    ∀ᶠ y in 𝓝 x, I.stalk y = Ideal.span {s y}}
  one_mem' := ⟨1, one_mem _, 1, X.regAt_one _, rfl, .of_forall fun _ => by simp⟩
  mul_mem' := by
    rintro _ _ ⟨I, hI, s, hs, rfl, he⟩ ⟨J, hJ, t, ht, rfl, he'⟩
    refine ⟨I * J, mul_mem hI hJ, s * t, hs.mul ht, rfl, ?_⟩
    filter_upwards [he, he'] with _ e e'
    rw [stalk_mul, e, e', Ideal.span_singleton_mul_span_singleton]
    rfl

lemma divisorsSub_open : PrelogSh.IsOpenSub (A := X.𝒪) (divisorsSub D) := by
  refine PrelogSh.isOpenSub_of_eventually fun x s hs h => ?_
  obtain ⟨I, hI, t, ht, e, h⟩ := h
  filter_upwards [ht.eventually, ht.eventuallyEq (X.regAt_𝒪.mp hs) e, h.eventually_nhds]
    with y hy e h
  exact ⟨I, hI, t, hy, e, h⟩

lemma mem_divisorsSub_of_fg {I : X.IdealSheafData} (hI : I ∈ monomials D)
    (h : I.FG) {a : X.Os x} (e : I.stalk x = Ideal.span {a}) :
    a ∈ divisorsSub D x := by
  obtain ⟨s, hs, rfl⟩ := X.exists_regAt a
  exact ⟨I, hI, s, hs, rfl, (h.fgAt x).eventually_eq (fgAt_span_singleton hs) e⟩

lemma mem_divisorsSub_of_isUnit {a : X.Os x} (ha : IsUnit a) : a ∈ divisorsSub D x :=
  mem_divisorsSub_of_fg D (one_mem _) fg_top (by simp [Ideal.span_singleton_eq_top.mpr ha])

/-- Log scheme of functions generating monomials in the labelled ideals. -/
@[implicit_reducible]
def ofDivisors : LogSch where
  X := X
  log := .submonoid _ (divisorsSub_open D)
  isLog := PrelogSh.submonoid_isLog _ _
    (fun _ u => mem_divisorsSub_of_isUnit D u.isUnit)

lemma ofDivisors_injective : (ofDivisors D).log.Injective :=
  PrelogSh.submonoid_injective _ (divisorsSub_open D)

lemma ofDivisors_monomial (a : (ofDivisors D).M x) :
    ∃ I ∈ monomials D, I.stalk x = Ideal.span {(ofDivisors D).α x a} := by
  obtain ⟨a, I, hI, s, -, rfl, he⟩ := a
  exact ⟨I, hI, he.self_of_nhds⟩

lemma trivialAt_ofDivisors (h : ∀ i, x ∉ (D i).support) : (ofDivisors D).TrivialAt x := by
  intro a
  obtain ⟨I, hI, e⟩ := ofDivisors_monomial D a
  rw [← Ideal.span_singleton_eq_top, ← e]
  clear e
  induction hI using Submonoid.closure_induction with
  | mem _ hi =>
    obtain ⟨i, rfl⟩ := hi
    simpa [mem_support_iff_stalk_ne_top] using h i
  | one => simp
  | mul _ _ _ _ h₁ h₂ => simp [h₁, h₂]

end OAI.NumberTheory.Transcendence.LogSch
