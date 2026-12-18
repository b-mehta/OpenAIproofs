module

public import OAI.NumberTheory.Vojta.Geometry.JetCounting.TypicalMonomials
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import OAI.NumberTheory.Vojta.Geometry.JetCounting.Deviation
import OAI.NumberTheory.Vojta.Geometry.JetCounting.BoxComparison
import OAI.NumberTheory.Vojta.Geometry.JetCounting.CoefficientSpaces
import Mathlib.Tactic.FieldSimp

section
-- merged from OAI.NumberTheory.Vojta.Geometry.JetCounting.UniformConcentration

/-!
A slightly stronger version of `LongJets`, allowing the final common image
to have coefficients limited to expressions in **fewer generators** if
the cost-space dimensions compare uniformly (even allowing a bounded dilation
of cost). This will also imply the original.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

open Module

def AtScale' (I : Type) [Fintype I] (m p : ℕ) (D : ℝ) (L : ℕ) (H δ : ℝ) : Prop :=
  ∀ (k : Type) [Field k] {R : Type} [CommRing R] [Nontrivial R] [Algebra k R]
    (S : Finset R) (_ : S.card ≤ L)
    (S' : Finset R) (_ : S' ⊆ S)
    (_ : ∃ c ≤ L + 1, ∀ d : ℕ, finrank k (cost k S d) ≤
      (L + 1) * finrank k (cost k S' (c * d : ℕ)))
    {A : Type} [Fintype A] (_ : Fintype.card A ≤ L)
    (path : A → List (Module.End R (MvPolynomial (I × Fin m) R)))
    (_ : ∀ a, (path a).length ≤ L)
    (_ : ∀ a t, t ∈ path a → Move k S p D H t),
    ∃ f : MvPolynomial (I × Fin m) R, f ≠ 0 ∧ Typical k S' p D δ f ∧
      ∀ a, ∃ g, Typical k S p D δ g ∧ (path a).prod g = f

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

end

/-! From concentration to simultaneous small images. -/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

open MvPolynomial Module Real

variable {I : Type} [Fintype I] {m p : ℕ} {D E δ τ H : ℝ} {g : Finset (Exps I m)}
variable {k : Type} [Field k] {R : Type} [CommRing R] [Algebra k R] {S : Finset R}

lemma dev_le_err {e : Exps I m} (he : shiftEn p e ≤ E) :
    dev p D e ≤ err p D E e :=
  le_add_of_nonneg_right (sub_nonneg.mpr he)

lemma err_nonneg {e : Exps I m} (he : shiftEn p e ≤ E) : 0 ≤ err p D E e := by
  refine le_trans ?_ (dev_le_err he)
  unfold dev
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

-- Enlarge the coefficient box at each output coordinate to hold the
-- one-step image of typical inputs.
def bump (p : ℕ) (D E H τ : ℝ) (e : Exps I m) : ℕ :=
  ⌊H * (τ * D + err p D E e)⌋₊

variable {n : ℕ}

lemma move_maps {t : Module.End R (MvPolynomial (I × Fin m) R)}
    (ht : Move k S p D H t)
    (hg : ∀ e, e ∈ g ↔ shiftEn p e ≤ E) (hH : 0 ≤ H) :
    Set.MapsTo t
      (space (good g p D E τ) (fun _ => box k S n))
      (space g (fun f => box k S (n + bump p D E H τ f))) := by
  intro x hx
  rw [x.as_sum, map_sum]
  apply Submodule.sum_mem
  intro e he
  obtain ⟨heg, heτ⟩ := Finset.mem_filter.mp (hx.1 he)
  have heE := (hg e).mp heg
  have sm : monomial e (x.coeff e) = x.coeff e • (monomial e 1) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [sm, map_smul]
  constructor
  · intro f hf
    exact (hg f).mpr ((ht.energy e f (support_smul hf)).trans heE)
  · intro f
    beta_reduce
    rw [coeff_smul, smul_eq_mul, ← box_mul]
    apply Submodule.mul_mem_mul (hx.2 e)
    apply cost_le_box
    refine cost_mono ?_ (ht.coeff_mem e f)
    apply mul_le_mul_of_nonneg_left _ hH
    unfold err
    have h := (dev_le_err heE).trans heτ
    linear_combination h + heE

lemma space_typical (hg : ∀ e, e ∈ g ↔ shiftEn p e ≤ E)
    (hc : S.card * (n : ℝ) ≤ δ * D) (hw : τ * D ≤ δ * D)
    {x : MvPolynomial (I × Fin m) R}
    (hx : x ∈ space (good g p D E τ) (fun _ => box k S n)) :
    Typical k S p D δ x where
  wt e he i := by
    obtain ⟨heg, heτ⟩ := Finset.mem_filter.mp (hx.1 he)
    apply le_trans _ (heτ.trans hw)
    apply le_trans _ (dev_le_err ((hg e).mp heg))
    exact Finset.single_le_sum (f := fun i => |rowWt p i e - D|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  coeff_mem e := cost_mono hc (box_le_cost (hx.2 e))

variable {α b : ℝ} {L : ℕ}

lemma ratio (hD : 0 < D) (hτ : 0 < τ) (hH : 0 ≤ H) (hα : 0 < α)
    (hb : b = L * H / α) (hn : α * D ≤ n + 1) (hS : S.card ≤ L)
    {e : Exps I m} (he : shiftEn p e ≤ E) :
    (finrank k (box k S (n + bump p D E H τ e)) : ℝ) ≤
      exp (b * τ) * exp (b * (err p D E e / D)) * finrank k (box k S n) := by
  have hp := err_nonneg (D := D) he
  let y := H * (τ * D + err p D E e)
  have hy : 0 ≤ y := mul_nonneg hH (add_nonneg (mul_nonneg hτ.le hD.le) hp)
  apply le_trans (box_ratio (Nat.le_add_right _ _))
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have h : ((n : ℝ) + bump p D E H τ e + 1)/(n+1) ≤ exp (y/(α*D)) := by
    rw [add_right_comm, add_div, div_self (by positivity), add_comm]
    apply le_trans _ (add_one_le_exp _)
    gcongr
    exact Nat.floor_le hy
  rw [Nat.cast_add]
  apply le_trans (pow_le_pow_left₀ (by positivity) h _)
  rw [← exp_nat_mul, ← exp_add]
  apply exp_le_exp.mpr
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) (by positivity))
  rw [hb]
  unfold y
  exact le_of_eq (by field_simp)

def reserve (L : ℕ) := (L+1)^(2*L+1) * L^2

lemma atScale (hD : 0 < D) (hτ : 0 < τ) (hH : 0 ≤ H) (hα : 0 < α)
    (hτδ : τ ≤ δ) (hαδ : L * α ≤ δ)
    (hb : b = L * H / α)
    (conc : Concentrated I m p D b τ ((reserve L : ℝ) * exp (b * τ)) ((reserve L : ℝ) + 1)) :
    AtScale' I m p D L H δ := by
  obtain ⟨E, g, hg, hgap⟩ := conc
  intro k _ R _ _ _ S hS S' hS' hc A _ hA l hlen hl
  let n := ⌊α * D⌋₊
  have hn : α * D ≤ n + 1 := (Nat.lt_floor_add_one _).le
  have hcost : S.card * (n : ℝ) ≤ δ * D := calc
    _ ≤ L * (α * D) := by
      gcongr
      exact Nat.floor_le (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; gcongr
  let U := space (good g p D E τ) (fun _ => box k S n)
  let V := space g (fun e => box k S (n + bump p D E H τ e))
  have hUV : U ≤ V := fun _ hx =>
    ⟨hx.1.trans (Finset.filter_subset _ _),
      fun e => box_mono (Nat.le_add_right _ _) (hx.2 e)⟩
  have hUVgap : reserve L * finrank k V < (reserve L + 1) * finrank k U := by
    have hpos : 0 < (finrank k (box k S n) : ℝ) := by
      rw [Nat.cast_pos, finrank_pos_iff]
      exact ⟨⟨⟨1, Submodule.one_le.mp one_le_box⟩, 0,
        fun e => one_ne_zero (congrArg Subtype.val e)⟩⟩
    unfold V U
    rw [finrank_space, finrank_space, Finset.sum_const, smul_eq_mul]
    apply (Nat.cast_lt (α := ℝ)).mp
    push_cast
    have bound := Finset.sum_le_sum fun e he =>
      ratio (k := k) hD hτ hH hα hb hn hS ((hg e).mp he)
    rw [← Finset.sum_mul, ← Finset.mul_sum] at bound
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left bound (by positivity))
    simpa only [mul_assoc] using mul_lt_mul_of_pos_right hgap hpos
  let U' := space (good g p D E τ) (fun _ => box k S' n)
  have hU' : U' ≤ U := fun _ hx => ⟨hx.1, fun e => box_mono_gens hS' (hx.2 e)⟩
  have hsize : finrank k U ≤ (L+1)^(2*L+1) * finrank k U' := by
    unfold U U'
    rw [finrank_space, finrank_space, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    exact box_compare hS ((Finset.card_le_card hS').trans hS) hc
  obtain ⟨x, hx0, hx, hy⟩ := glue hUV hU' hsize hUVgap l hA hlen fun i t ht =>
    ⟨(hl _ _ ht).inj, move_maps (hl _ _ ht) hg hH⟩
  have typ : ∀ z ∈ U, Typical k S p D δ z := fun _ =>
    space_typical hg hcost (mul_le_mul_of_nonneg_right hτδ hD.le)
  refine ⟨x, hx0, space_typical hg ?_ (mul_le_mul_of_nonneg_right hτδ hD.le) hx, fun i => ?_⟩
  · apply le_trans _ hcost
    gcongr
  obtain ⟨y, hy, h⟩ := hy i
  exact ⟨y, typ y hy, h⟩

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
