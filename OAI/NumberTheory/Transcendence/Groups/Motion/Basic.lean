module

public import OAI.NumberTheory.Transcendence.Groups.Motion.Defs
import OAI.NumberTheory.Transcendence.Groups.Group.Localization
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Transport of residual motion

Motion can be transported along polynomial maps over ℚ, e.g. for rational change of
basis, provided image is large enough and one controls integrality. We also specialize
a witness to polynomial nonvanishing on a model point. These are steps toward getting
motion criteria via dominance.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix MvPolynomial Filter Arith.Local

variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
variable {S : Set Nat.Primes} {A : Type}
    {G : Subgroup (GL m ℂ)} {H : Subgroup (GL n ℂ)}
    {ρ : ↥S × A → GL m ℂ}

/-- Matrix entry coordinates (without inverse). -/
abbrev glValues {R : Type*} [CommRing R] (g : GL n R) : n × n → R :=
  fun ij => g.val ij.1 ij.2

lemma aeval_glValues_map_int {R T : Type*} [CommRing R] [CommRing T]
    [a : Algebra ℤ R] [b : Algebra ℤ T]
    (u : R →+* T) (x : GL n R) (f : MvPolynomial (n × n) ℤ) :
    aeval (glValues (GeneralLinearGroup.map u x)) f = u (aeval (glValues x) f) := by
  cases Subsingleton.elim a (Ring.toIntAlgebra R)
  cases Subsingleton.elim b (Ring.toIntAlgebra T)
  exact (comp_aeval_apply (glValues x) u.toIntAlgHom f).symm

lemma exists_pull_glValues (F : GL m ℂ → GL n ℂ)
    (hpoly : ∃ Q : n × n → MvPolynomial (m × m) ℚ,
      ∀ x i, aeval (glValues x) (Q i) = glValues (F x) i)
    (f : MvPolynomial (n × n) ℤ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ r : MvPolynomial (m × m) ℤ,
      ∀ x, aeval (glValues x) r = d * aeval (glValues (F x)) f := by
  obtain ⟨Q, hQ⟩ := hpoly
  obtain ⟨d, hd, r, hr⟩ := clear_poly_denoms_int
    (aeval Q (MvPolynomial.map (algebraMap ℤ ℚ) f))
  refine ⟨d, hd, r, fun x => ?_⟩
  rw [← aeval_map_algebraMap ℚ, hr, _root_.map_mul, _root_.map_intCast,
    comp_aeval_apply, aeval_map_algebraMap]
  rw [funext (hQ x)]

lemma Motion.map (h : Motion G S ρ) (F : GL m ℂ → GL n ℂ)
    (hpoly : ∃ Q : n × n → MvPolynomial (m × m) ℚ,
      ∀ x i, aeval (glValues x) (Q i) = glValues (F x) i)
    (hdom : ∀ f : MvPolynomial (n × n) ℤ,
      (∃ g ∈ H, aeval (glValues g) f ≠ 0) → ∃ x ∈ G, aeval (glValues (F x)) f ≠ 0)
    (hlift : ∀ᶠ p : S in cofinite,
      ∀ x : GL m ℤ_[p.val.val], ∃ y : GL n ℤ_[p.val.val],
        GeneralLinearGroup.map (stdEmbInt _) y = F (GeneralLinearGroup.map (stdEmbInt _) x)) :
    Motion H S (F ∘ ρ) := by
  intro f hf
  obtain ⟨d, hd, r, hr⟩ := exists_pull_glValues F hpoly f
  obtain ⟨x, hx, hFx⟩ := hdom f hf
  have : aeval (glValues x) r ≠ 0 := by
    rw [hr]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hd) hFx
  obtain ⟨K, hK, hρ⟩ := h r ⟨x, hx, this⟩
  refine ⟨K, hK, ?_⟩
  filter_upwards [hlift, hρ] with p hlift hp σ
  obtain ⟨a, g, hg, hu⟩ := hp σ
  obtain ⟨y, hy⟩ := hlift g
  refine ⟨a, y, hy.trans (congrArg F hg), ?_⟩
  have heq : aeval (glValues g) r = d * aeval (glValues y) f := by
    apply stdEmbInt_injective
    rw [_root_.map_mul, _root_.map_intCast,
      ← aeval_glValues_map_int, ← aeval_glValues_map_int, hr, hy]
  exact isUnit_of_mul_isUnit_right (heq ▸ hu : IsUnit ((d : ℤ_[p.val.val]) * aeval (glValues y) f))

lemma Motion.pow_of_dominant (h : Motion G S ρ) (d : ℕ)
    (hdom : ∀ f : MvPolynomial (m × m) ℤ,
      (∃ x ∈ G, aeval (glValues x) f ≠ 0) → ∃ x ∈ G, aeval (glValues (x ^ d)) f ≠ 0) :
    Motion G S (fun t => ρ t ^ d) := by
  apply h.map (· ^ d) _ hdom
  · exact .of_forall fun _ x => ⟨x ^ d, _root_.map_pow _ _ _⟩
  · let Q := mvPolynomialX m m ℚ ^ d
    refine ⟨fun i => Q i.1 i.2, fun x i => ?_⟩
    have hQ : (aeval (glValues x)).mapMatrix Q = (x ^ d).val := by
      unfold Q glValues
      rw [_root_.map_pow, mvPolynomialX_mapMatrix_aeval, Units.val_pow_eq_pow_val]
    exact congrArg (fun z => z i.1 i.2) hQ


end OAI.NumberTheory.Transcendence.Groups
