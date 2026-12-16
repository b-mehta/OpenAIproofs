module

public import OAI.NumberTheory.Transcendence.Schanuel.Ax.Residue
import OAI.NumberTheory.Transcendence.Groups.RSys.RectField
import Mathlib.RingTheory.Derivation.Lie
import OAI.NumberTheory.Transcendence.Shared.FieldDerivation


/-! # A tangential Ax-type lemma

In a field with derivation D, the discrepancy of D gives a single vector.
Suppose this vector lies in a plane spanned by D-constant directions.
If some multiplicative coordinate moves, then

    (that plane) + (discrepancy image on all derivations)

contains a nonzero integral vector in the translation coordinates
(outside the `2πi` coordinate). The point is that the same sum with derivations
relative to D-constants descends to constants. So the residue
argument applies.

For primitive counterexamples, by minimality this forces full spanning!
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Ax

open OAI.NumberTheory.Transcendence.Groups

variable {ι F : Type} [Field F] [CharZero F]

private theorem diff_dot [Fintype ι] (D : Derivation ℚ F F) (c x : ι → F) :
    D (c ⬝ᵥ x) = c ⬝ᵥ (D ∘ x) + (D ∘ c) ⬝ᵥ x := by
  simp only [dotProduct, map_sum, D.leibniz, smul_eq_mul, Function.comp_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm (x i)]

-- A D-stable subspace can be tested by D-constant rows alone. If m were
-- outside S, we'd have ⟨c,m⟩=1 for some c orthogonal to S. Minimizing support
-- forces Dc=0 (otherwise eliminate an entry by adding a multiple of Dc).
private theorem descend [Fintype ι] (D : Derivation ℚ F F)
    (S : Submodule F (ι → F)) (hS : ∀ x ∈ S, D ∘ x ∈ S)
    (m : ι → F) (hm : D ∘ m = 0)
    (h : ∀ c ∈ dotPerp S, (∀ i, D (c i) = 0) → c ⬝ᵥ m = 0) :
    m ∈ S := by
  classical
  rw [← dotPerp_dotPerp S, mem_dotPerp]
  by_contra! ⟨c₀, hc₀, hm₀⟩
  rw [dotProduct_comm] at hm₀
  have dc (c) (hc : c ∈ dotPerp S) : D ∘ c ∈ dotPerp S := mem_dotPerp.mpr fun w hw => by
    have := diff_dot D c w
    rw [mem_dotPerp.mp hc w hw, mem_dotPerp.mp hc _ (hS w hw), map_zero] at this
    linear_combination -this
  obtain ⟨c, ⟨hc, hcm⟩, hmin⟩ :=
    (measure fun c : ι → F => (Finset.univ.filter (c · ≠ 0)).card).wf.has_min
    {c | c ∈ dotPerp S ∧ c ⬝ᵥ m = 1} ⟨(c₀ ⬝ᵥ m)⁻¹ • c₀, Submodule.smul_mem _ _ hc₀, by simp [hm₀]⟩
  by_cases hD : ∀ i, D (c i) = 0
  · simp [h c hc hD] at hcm
  obtain ⟨k, hk⟩ := not_forall.mp hD
  have hck : c k ≠ 0 := fun e => hk (by simp [e])
  refine hmin (c - (c k / D (c k)) • (D ∘ c)) ⟨sub_mem hc (Submodule.smul_mem _ _ (dc c hc)), ?_⟩
    (Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i => ?_).mpr ⟨k, ?_⟩))
  · have := diff_dot D c m
    simp [hm, hcm] at this
    simp [sub_dotProduct, hcm, ← this]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact mt fun e => by simp [e]
  · simp [hck, div_mul_cancel₀ _ hk]

private theorem closed (y z : ι → F) (D E : Derivation ℚ F F) :
    D ∘ disc y z E = disc y z ⁅D, E⁆ + E ∘ disc y z D := by
  funext i
  -- Use product rule on dy / y; the Hessian-like term is symmetric.
  simp only [Function.comp_apply, Pi.add_apply, disc_apply, map_sub, div_eq_mul_inv,
    Derivation.leibniz, Derivation.leibniz_inv, Derivation.commutator_apply, smul_eq_mul]
  ring

private theorem stable (D : Derivation ℚ F F)
    {s : Set (ι → F)} (h : ∀ x ∈ s, D ∘ x ∈ Submodule.span F s) :
    ∀ x ∈ Submodule.span F s, D ∘ x ∈ Submodule.span F s := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [show D ∘ (0 : ι → F) = 0 from funext fun _ => map_zero D]; exact zero_mem _
  | add x y _ _ hx hy =>
    rw [show D ∘ (x + y) = D ∘ x + D ∘ y from funext fun _ => map_add ..]
    exact add_mem hx hy
  | smul c x hx h =>
    rw [show D ∘ (c • x) = c • (D ∘ x) + (D c) • x by
      funext i
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz,
        Pi.add_apply]
      rw [mul_comm (D c)]]
    exact add_mem (Submodule.smul_mem _ _ h) (Submodule.smul_mem _ _ hx)

private theorem integral_vector [Fintype ι] (y z : ι → F)
    (D : Derivation ℚ F F) {J : Type} (v : J → ι → F)
    (hc : ∀ k i, D (v k i) = 0)
    (hd : disc y z D ∈ Submodule.span F (Set.range v))
    (i : ι) (hi : D (y i) ≠ 0) :
    ∃ m : ι → ℤ, m i ≠ 0 ∧ (∀ j, y j = 1 → m j = 0) ∧
      (fun j => (m j : F)) ∈ LinearMap.range (disc y z) ⊔ Submodule.span F (Set.range v) := by
  let C := {a | D a = 0}
  let L := IntermediateField.adjoin ℚ C
  obtain ⟨m, hmi, hm0, hm⟩ := residue L y z i fun h =>
    hi (FieldDerivation.deriv_zero_of_isAlgebraic_adjoin h fun _ ha => ha)
  let r := {E : Derivation ℚ F F | ∀ a ∈ C, E a = 0}
  have hrel E (hE : E ∈ r) : disc y z E ∈ Submodule.span F (disc y z '' r ∪ Set.range v) :=
    Submodule.subset_span (.inl ⟨E, hE, rfl⟩)
  refine ⟨m, hmi, hm0, Submodule.span_le.mpr (Set.union_subset ((Set.image_subset_range _ r).trans
    fun _ hx => Submodule.mem_sup_left (LinearMap.mem_range.mpr hx))
    fun _ hx => Submodule.mem_sup_right (Submodule.subset_span hx))
    (descend D _ (stable D ?_) _ (funext fun _ => by simp) fun c hc' hD => ?_)⟩
  · rintro _ (⟨E, hE, rfl⟩ | ⟨k, rfl⟩)
    · rw [closed]
      refine add_mem (hrel _ fun a ha => by
        simp [Derivation.commutator_apply, hE a ha, show D a = 0 from ha]) ?_
      refine Submodule.span_mono Set.subset_union_right (stable E ?_ _ hd)
      rintro _ ⟨k, rfl⟩
      simp [show E ∘ v k = 0 from funext fun j => hE _ (hc k j)]
    · simp [show D ∘ v k = 0 from funext (hc k)]
  · exact hm c (fun j => IntermediateField.subset_adjoin ℚ C (hD j)) fun E hE =>
      mem_dotPerp.mp hc' _ (hrel E fun a ha => hE a (IntermediateField.subset_adjoin ℚ C ha))

variable {E : Type} [Field E] [CharZero E]

/-- Surjectivity modulo a plane, invariant under embeddings: descend by linear
projection, ascend by extending derivations. -/
public theorem disc_cover_map_iff [Finite ι] {J : Type} [Finite J]
    (y z : ι → F) (v : J → ι → F) (f : F →+* E) :
    LinearMap.range (disc (f ∘ y) (f ∘ z)) ⊔
          Submodule.span E (Set.range (fun j => f ∘ v j)) = ⊤ ↔
      LinearMap.range (disc y z) ⊔ Submodule.span F (Set.range v) = ⊤ := by
  classical
  have := Fintype.ofFinite J
  let := f.toAlgebra
  obtain ⟨p, hp⟩ := (Algebra.linearMap F E).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr f.injective)
  have hp' (a) : p (f a) = a := LinearMap.congr_fun hp a
  constructor
  · refine fun h => eq_top_iff.mpr fun x _ => ?_
    obtain ⟨_, ⟨D, rfl⟩, b, hb, hx⟩ := Submodule.mem_sup.mp (h.ge (Submodule.mem_top (x := f ∘ x)))
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp hb
    obtain ⟨D', -, hD'⟩ := project y z D p
    refine Submodule.mem_sup.mpr ⟨_, ⟨D', rfl⟩, _,
      (Submodule.mem_span_range_iff_exists_fun F).mpr ⟨p ∘ c, rfl⟩, funext fun i => ?_⟩
    have := congrArg (fun w => p (w i)) hx
    have hpm (a b) : p (b * f a) = p b * a := by
      simpa [Algebra.smul_def, mul_comm, RingHom.algebraMap_toAlgebra] using p.map_smul a b
    simpa [← hD', Finset.sum_apply, hpm, RingHom.algebraMap_toAlgebra, hp'] using this
  · refine fun h => eq_top_iff.mpr ((Pi.basisFun E ι).span_eq ▸ Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    obtain ⟨_, ⟨d, rfl⟩, b, hb, hx⟩ :=
      Submodule.mem_sup.mp (h.ge (Submodule.mem_top (x := Pi.single i 1)))
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hb
    obtain ⟨D, hD⟩ := prolong d f
    refine Submodule.mem_sup.mpr ⟨_, ⟨D, rfl⟩, _,
      (Submodule.mem_span_range_iff_exists_fun E).mpr ⟨f ∘ c, rfl⟩, funext fun j => ?_⟩
    have := congrArg (fun w => f (w j)) hx
    simpa [disc_apply, hD, Finset.sum_apply, Pi.single_apply, apply_ite f] using this

public theorem disc_range_map_iff [Finite ι]
    (y z : ι → F) (f : F →+* E) :
    LinearMap.range (disc (f ∘ y) (f ∘ z)) = ⊤ ↔
      LinearMap.range (disc y z) = ⊤ := by
  simpa using disc_cover_map_iff y z (J := Unit) (fun _ => 0) f

@[expose] public section

/-- Primitivity coming from minimality of the counterexample. -/
structure Primitive (y z : Option ι → F) : Prop where
  one : y none = 1
  bad : LinearMap.range (disc y z) ≠ ⊤
  fills (m : Option ι → ℤ) (hz : m none = 0) (hm : m ≠ 0) :
    LinearMap.range (disc y z) ⊔ F ∙ (fun i => (m i : F)) = ⊤

end

public theorem primitive_map_iff [Finite ι]
    (y z : Option ι → F) (f : F →+* E) :
    Primitive (f ∘ y) (f ∘ z) ↔ Primitive y z := by
  have ho : (f ∘ y) none = 1 ↔ y none = 1 := by
    rw [Function.comp_apply, ← f.injective.eq_iff, map_one]
  have hb := not_congr (disc_range_map_iff y z f)
  have hf (m : Option ι → ℤ) :
      LinearMap.range (disc (f ∘ y) (f ∘ z)) ⊔ E ∙ (fun i => (m i : E)) = ⊤ ↔
      LinearMap.range (disc y z) ⊔ F ∙ (fun i => (m i : F)) = ⊤ := by
    simpa [Function.comp_def] using
      disc_cover_map_iff y z (fun _ : Unit => fun i => (m i : F)) f
  exact ⟨fun h => ⟨ho.mp h.one, hb.mp h.bad, fun m h₀ h₁ => (hf m).mp (h.fills m h₀ h₁)⟩,
    fun h => ⟨ho.mpr h.one, hb.mpr h.bad, fun m h₀ h₁ => (hf m).mpr (h.fills m h₀ h₁)⟩⟩

namespace Primitive

variable [Fintype ι] {y z : Option ι → F}

public theorem ax (h : Primitive y z)
    (D : Derivation ℚ F F) {J : Type} (v : J → Option ι → F)
    (hc : ∀ k i, D (v k i) = 0)
    (hd : disc y z D ∈ Submodule.span F (Set.range v))
    (hm : ∃ i, D (y i) ≠ 0) :
    LinearMap.range (disc y z) ⊔ Submodule.span F (Set.range v) = ⊤ := by
  obtain ⟨i, hi⟩ := hm
  obtain ⟨m, hmi, hm0, hm⟩ := integral_vector y z D v hc hd i hi
  apply top_unique
  rw [← h.fills m (hm0 _ h.one) (fun e => hmi (congrFun e i))]
  exact sup_le le_sup_left (Submodule.span_singleton_le_iff_mem .. |>.mpr hm)

public theorem injective (h : Primitive y z)
    (hgen : IntermediateField.adjoin ℚ (Set.range y ∪ Set.range z) = ⊤) :
    Function.Injective (disc y z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro D hD
  have hy (i) : D (y i) = 0 := by
    by_contra hi
    apply h.bad
    simpa using h.ax D (fun _ : Unit => 0) (by simp) (by rw [hD]; exact zero_mem _) ⟨i, hi⟩
  ext a
  apply FieldDerivation.deriv_zero_of_isAlgebraic_adjoin (s := Set.range y ∪ Set.range z)
  · rw [hgen]
    exact isAlgebraic_algebraMap (A := F) (R := (⊤ : IntermediateField ℚ F)) ⟨a, trivial⟩
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact hy i
    · simpa [disc_apply, hy] using congrFun hD i

public theorem finrank (h : Primitive y z) :
    Module.finrank F (LinearMap.range (disc y z)) = Fintype.card ι := by
  classical
  have upper := Submodule.finrank_lt h.bad
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_option] at upper
  refine le_antisymm (by omega) ?_
  cases isEmpty_or_nonempty ι with
  | inl h => simp
  | inr hι =>
    obtain ⟨i⟩ := hι
    let m : Option ι → ℤ := Pi.single (some i) 1
    have hm : m ≠ 0 := fun e => by simpa [m] using congrFun e (some i)
    have hd := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range (disc y z)) (F ∙ fun j => (m j : F))
    have hv : (fun j => (m j : F)) ≠ 0 := fun e => by simpa [m] using congrFun e (some i)
    rw [h.fills m (by simp [m]) hm, finrank_span_singleton hv,
      finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_option] at hd
    omega

end Primitive

end OAI.NumberTheory.Transcendence.Schanuel.Ax
