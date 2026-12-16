module

public import OAI.NumberTheory.Transcendence.Arith.Place.LocalGlobal

/-! # Local norms and traces to ℝ, ℚ_p; signs -/

@[expose] public section
noncomputable section

open NumberField Function
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

section dimOne
variable (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]

lemma algebraMap_surjective_of_dimOne (h : Module.finrank F E = 1) :
    Surjective (algebraMap F E) := by
  have : FiniteDimensional F E := FiniteDimensional.of_finrank_pos (by simp [h])
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Algebra.linearMap F E)
    ((Module.finrank_self F).trans h.symm)).mp (algebraMap F E).injective

lemma algebraMap_equivSelf (e : E ≃ₐ[F] F) (x : E) :
    algebraMap F E (e x) = x :=
  e.injective (e.commutes (e x))

end dimOne

namespace PPlace

open Place

variable {p : ℕ} [Fact p.Prime]

variable (v : PPlace ℚ p)

def ratEquiv : v.place.Completion ≃ₐ[ℚ_[p]] ℚ_[p] :=
  (AlgEquiv.ofBijective (Algebra.ofId ..)
    ⟨(algebraMap ℚ_[p] v.place.Completion).injective, algebraMap_surjective_of_dimOne _
      (v.finrank.trans v.place.rat_deg)⟩).symm

@[simp] lemma norm_ratEquiv (x : v.place.Completion) :
    ‖v.ratEquiv x‖ = ‖x‖ := by
  rw [← norm_algebraMap' v.place.Completion, algebraMap_equivSelf]

lemma isometry_ratEquiv : Isometry v.ratEquiv :=
  AddMonoidHomClass.isometry_of_norm _ (norm_ratEquiv v)

@[simp] lemma ratEquiv_algebraMap (q : ℚ) :
    v.ratEquiv (algebraMap ℚ _ q) = q := by
  exact map_ratCast v.ratEquiv q

end PPlace

namespace Place.Infinity

variable {v : InfinitePlace K} {w : InfinitePlace L} {i : K →+* L}

lemma map_tower (h : (inf w).comap i = inf v) :
    letI := mapAlgebra i h
    IsScalarTower ℝ (inf v).Completion (inf w).Completion :=
  letI := mapAlgebra i h
  IsScalarTower.of_algebraMap_eq (fun x => (map_commutes_real i h x).symm)

lemma norm_isReal (hv : v.IsReal) (x : (inf v).Completion) :
    Algebra.norm ℝ x = equivReal hv x := by
  rw [← Algebra.norm_eq_of_algEquiv (equivReal hv), Algebra.norm_self]
  rfl

variable (v)

lemma norm_unit_ne (x : (inf v).Completionˣ) : Algebra.norm ℝ x.val ≠ 0 :=
  (Units.map (Algebra.norm ℝ) x).ne_zero

/-- Sign character, trivial at complex places. -/
def sign : (inf v).Completionˣ →* ℤˣ where
  toFun x := if 0 < Algebra.norm ℝ x.val then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    simp only [Units.val_mul, map_mul, mul_pos_iff]
    rcases (norm_unit_ne v x).lt_or_gt with h | h <;>
      rcases (norm_unit_ne v y).lt_or_gt with g | g <;>
      simp [h,g, not_lt_of_ge h.le, not_lt_of_ge g.le]

lemma sign_eq_one (x : (inf v).Completionˣ) :
    sign v x = 1 ↔ 0 < Algebra.norm ℝ x.val := by
  simp [sign]

lemma sign_eq_neg_one (x : (inf v).Completionˣ) :
    sign v x = -1 ↔ Algebra.norm ℝ x.val < 0 := by
  simp [sign, le_iff_lt_or_eq]

lemma isOpen_ker_sign : IsOpen ((sign v).ker : Set (inf v).Completionˣ) := by
  rw [show ((sign v).ker : Set (inf v).Completionˣ) = {x | 0 < Algebra.norm ℝ x.val} from
    Set.ext (sign_eq_one v)]
  exact isOpen_lt continuous_const ((continuous_algebraNorm ℝ).comp Units.continuous_val)

lemma continuous_sign : Continuous (sign v) := by
  apply continuous_of_continuousAt_one
  refine continuousAt_const (y := 1) |>.congr ?_
  filter_upwards [(isOpen_ker_sign v).mem_nhds ((sign v).ker.one_mem)] with x hx
  exact Eq.symm hx

lemma sign_sq (x : (inf v).Completionˣ) : sign v (x ^ 2) = 1 := by
  rw [map_pow]
  rcases Int.units_eq_one_or (sign v x) with h|h <;> simp [h]

lemma exists_path (x : (inf v).Completionˣ)
    (hx : ∀ hv : v.IsReal, 0 < equivReal hv x.val) :
    ∃ f : ℝ → (inf v).Completionˣ, Continuous f ∧ f 0 = 1 ∧ f 1 = x ∧
      ∀ a b, f (a+b) = f a * f b := by
  rcases v.isReal_or_isComplex with h|h
  · let e := equivReal h
    let r := Real.log (e x.val)
    have hr : Real.exp r = e x.val :=
      Real.exp_log (hx h)
    refine ⟨fun a => Units.mk0 (e.symm (Real.exp (a * r)))
      ((map_ne_zero_iff _ e.symm.injective).mpr (Real.exp_ne_zero _)), ?_, ?_, ?_, ?_⟩
    · exact Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
        (e.symm.toLinearMap.continuous_of_finiteDimensional.comp
          (Real.continuous_exp.comp (continuous_id.mul continuous_const)))
    · ext; simp
    · ext; simp [hr]
    · intro a b; ext; simp [add_mul, Real.exp_add]
  · let e := equivComplex h
    let r := Complex.log (e x.val)
    have hr : Complex.exp r = e x.val :=
      Complex.exp_log ((map_ne_zero_iff e e.injective).mpr x.ne_zero)
    refine ⟨fun a => Units.mk0 (e.symm (Complex.exp ((a:ℂ) * r)))
      ((map_ne_zero_iff _ e.symm.injective).mpr (Complex.exp_ne_zero _)), ?_, ?_, ?_, ?_⟩
    · exact Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
        (e.symm.toLinearMap.continuous_of_finiteDimensional.comp
          (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))
    · ext; simp
    · ext; simp [hr]
    · intro a b; ext; simp [add_mul, Complex.exp_add]

lemma sign_eq_one_iff (x : (inf v).Completionˣ) :
    sign v x = 1 ↔ ∀ hv : v.IsReal, 0 < equivReal hv x.val := by
  constructor
  · intro hx hv
    rw [← norm_isReal]
    exact (sign_eq_one ..).mp hx
  · intro hx
    obtain ⟨f, _, _, h1, hadd⟩ := exists_path v x hx
    rw [← h1, show (1:ℝ) = 1/2 + 1/2 by norm_num, hadd, ← sq, sign_sq]

lemma exists_pow (x : (inf v).Completionˣ) (hx : sign v x = 1) {n : ℕ} (hn : n ≠ 0) :
    ∃ y, y ^ n = x := by
  obtain ⟨f, _, h0, h1, hadd⟩ := exists_path v x ((sign_eq_one_iff ..).mp hx)
  have hp (a : ℝ) (k : ℕ) : f a ^ k = f (k * a) := by
    induction k with
    | zero => simp [h0]
    | succ k ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, hadd]
  exact ⟨f (n : ℝ)⁻¹, by rw [hp, mul_inv_cancel₀ (by exact_mod_cast hn), h1]⟩

lemma sign_square_iff (x : (inf v).Completionˣ) :
    sign v x = 1 ↔ ∃ y, y ^ 2 = x :=
  ⟨fun hx => exists_pow v x hx (by decide), by rintro ⟨y,rfl⟩; exact sign_sq ..⟩

lemma sign_ker_le {H : Subgroup (inf v).Completionˣ} (hH : IsOpen (H : Set (inf v).Completionˣ)) :
    (sign v).ker ≤ H := by
  intro x hx
  obtain ⟨f, hc, h0, h1, _⟩ := exists_path v x ((sign_eq_one_iff ..).mp hx)
  exact (isPreconnected_range hc).subset_isClopen
    ⟨H.isClosed_of_isOpen hH, hH⟩ ⟨1, ⟨0,h0⟩, H.one_mem⟩ ⟨1, h1⟩

variable {v}

lemma sign_real (hv : v.IsReal) (x : (inf v).Completionˣ) :
    sign v x = 1 ↔ 0 < equivReal hv x.val := by rw [sign_eq_one, norm_isReal hv]

lemma sign_neg_one (hv : v.IsReal) : sign v (-1) = -1 := by
  rw [sign_eq_neg_one, norm_isReal hv]; simp

lemma sign_surjective (hv : v.IsReal) : Surjective (sign v) := by
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1,map_one _⟩
  · exact ⟨-1, sign_neg_one hv⟩

lemma sign_complex (hv : v.IsComplex) (x : (inf v).Completionˣ) :
    sign v x = 1 :=
  (sign_eq_one_iff ..).mpr (fun h =>
    (InfinitePlace.not_isReal_iff_isComplex.mpr hv h).elim)

lemma sign_normMap (h : (inf w).comap i = inf v) (x : (inf w).Completionˣ) :
    sign v (normMap h x) = sign w x := by
  let := mapAlgebra i h
  have := map_tower h
  have he : Algebra.norm ℝ (normMap h x).val = Algebra.norm ℝ x.val :=
    Algebra.norm_norm (S := (inf v).Completion)
  simp [sign, he]

lemma ker_sign_le_range (h : (inf w).comap i = inf v) :
    (sign v).ker ≤ (normMap h).range := by
  intro x hx
  obtain ⟨y, rfl⟩ := exists_pow v x hx ((inf w).relDeg_pos i).ne'
  exact ⟨_, normMap_mapUnits h y⟩

lemma range_normMap_complex (h : (inf w).comap i = inf v) (hw : w.IsComplex) :
    (normMap h).range = (sign v).ker := by
  refine le_antisymm ?_ (ker_sign_le_range h)
  rintro _ ⟨x,rfl⟩
  exact (sign_normMap h x).trans (sign_complex hw x)

omit [NumberField K] [NumberField L] in
lemma relDeg_inf (h : (inf w).comap i = inf v) :
    (inf w).relDeg i = if v.IsReal ∧ w.IsComplex then 2 else 1 := by
  rw [relDeg, h, deg_inf, deg_inf, InfinitePlace.mult, InfinitePlace.mult]
  by_cases hw : w.IsReal
  · have hv : v.IsReal := Place.inf.inj h ▸ hw.comap i
    simp [hw,hv,← InfinitePlace.not_isReal_iff_isComplex]
  · by_cases hv : v.IsReal <;> simp [hw,hv,← InfinitePlace.not_isReal_iff_isComplex]

lemma mem_range_normMap (h : (inf w).comap i = inf v) (x : (inf v).Completionˣ) :
    x ∈ (normMap h).range ↔ (w.IsComplex → sign v x = 1) := by
  by_cases hw : w.IsComplex
  · rw [range_normMap_complex h hw, imp_iff_right hw]; rfl
  · simp only [hw, false_implies, iff_true]
    exact ⟨mapUnits h x, by rw [normMap_mapUnits, relDeg_inf h, ite_eq_right (by simp [hw]), pow_one]⟩

lemma index_ker_sign (v : InfinitePlace K) :
    (sign v).ker.index = if v.IsReal then 2 else 1 := by
  split
  · rename_i hv
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (sign_surjective hv), Subgroup.card_top]
    simp
  · rename_i hv
    rw [show (sign v).ker = ⊤ from top_unique (fun x _ =>
      sign_complex (InfinitePlace.not_isReal_iff_isComplex.mp hv) x), Subgroup.index_top]

lemma index_range_normMap (h : (inf w).comap i = inf v) :
    (normMap h).range.index = (inf w).relDeg i := by
  rw [relDeg_inf h]
  by_cases hw : w.IsComplex
  · simp [hw, range_normMap_complex h hw, index_ker_sign]
  · have htop : (normMap h).range = ⊤ :=
      top_unique fun x _ => (mem_range_normMap h x).mpr (fun hc => (hw hc).elim)
    simp [htop, hw]

lemma isOpen_range_normMap (h : (inf w).comap i = inf v) :
    IsOpen ((normMap h).range : Set (inf v).Completionˣ) :=
  Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset
    ((isOpen_ker_sign v).mem_nhds (sign v).ker.one_mem)
    (ker_sign_le_range h))

end Place.Infinity

end OAI.NumberTheory.Transcendence.Arith
