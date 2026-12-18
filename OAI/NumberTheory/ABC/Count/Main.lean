module

public import OAI.NumberTheory.ABC.Count.Statement
import OAI.NumberTheory.ABC.Count.Encoding
import OAI.NumberTheory.ABC.Count.PullBounds
import OAI.NumberTheory.ABC.Count.Pull

section
-- merged from OAI.NumberTheory.ABC.Count.Recipe

/-!
# Number of vanishing conditions (lemma wit:count)

The theorem `recipe` selects a set of monomials to work in, along with a test set
of coefficient positions. For any linear coordinate substitution over the coefficient
ring, killing the coefficients at the test set suffices to meet both vanishing
objectives. Each test is a single linear equation over that ring.

This separates out the counting and filtration estimates from the linear algebra.
-/

noncomputable section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {p s : ℕ} [Fact p.Prime]
variable {R : Type*} [CommRing R] {f : WP (Fin 2) s R} {ε D L : ℝ}

/-! ### Effect of the power substitution

Weight-D homogeneity goes to weight-(eD) homogeneity with respect to `powWt`.
Energy bounds are preserved. For the X-weight, lower bounds are multiplied by e.
-/

lemma homog_pow (hf : Homog (wt p) D f) (e : ℕ) :
    Homog (powWt p e) (e * D) (powX p e f) := by
  have h0 : WHomog (powWt p e) 1
      (wx 0 : W p s (WP (Fin 2) s R)) := by
    intro j
    rw [one_mul, slot_wx]
    exact Homog.X (by simp [powWt, wt])
  refine (hf.scaled (e:ℝ)).waeval ?_
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · intro j
    simpa [wt] using h0.pow e j
  · intro j
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, slot_wx]
    exact Homog.X (by simp [powWt])

lemma low_pow (hf : Low (xWt p) D f) (e : ℕ) :
    Low (xWt p) (e * D) (powX p e f) := by
  have h0 : WLow (xWt p) 1
      (wx 0 : W p s (WP (Fin 2) s R)) := by
    intro j
    rw [one_mul, slot_wx]
    exact Low.X (by simp [xWt, wt])
  refine (hf.scaled (Nat.cast_nonneg e)).waeval ?_
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · intro j
    simpa [xWt, wt] using h0.pow e j
  · intro j
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, slot_wx]
    exact Low.X (by simp [xWt])

variable [CharP R p]

lemma energy_pow (hf : Deg (energy p) D f) (e : ℕ) :
    Deg (energy p) D (powX p e f) :=
  hf.waeval_energy (Fin.forall_fin_two.mpr ⟨WEnergy.wx.pow e, WEnergy.wx⟩)

variable [NeZero s]

omit [Fact p.Prime] in
lemma xBase_eq (m : Exps s) :
    Finsupp.weight xBase m = (m (0, 0) : ℝ) := by
  have hw : (xBase : Slot s → ℝ) = Pi.single (0, 0) 1 := by
    ext i; simp [xBase, Pi.single_apply]
  rw [hw, Finsupp.weight_single_index, nsmul_eq_mul, mul_one]

/-- Vanishing at all violations suffices. First the weight condition at e=1;
then use this to handle all higher powers. -/
lemma strong_of_vanish (hε : 0 < ε) (hD : 0 ≤ D)
    (hd : Homog (wt p) D f) (henergy : Deg (energy p) L f)
    (h : ∀ e m, Violation p ε D L e m → (powX p e f).coeff m = 0) :
    Strong p ε D f := by
  have hok (e) (he : 0 < e) (m) (hm : m ∈ (powX p e f).support) :
      ¬ (if e = 1 then Finsupp.weight (xWt p) m < target ε D
        else e * target ε D ≤ Finsupp.weight (xWt p) m ∧ (m (0, 0):ℝ) < charge ε D e) :=
    fun hbad => (mem_support_iff.mp hm) (h e m
      ⟨he, homog_pow hd e m hm, energy_pow henergy e m hm, hbad⟩)
  have hx : Low (xWt p) (target ε D) f := by
    intro m hm
    exact le_of_not_gt fun hbad => hok 1 zero_lt_one m (by simpa using hm) (by simpa using hbad)
  refine ⟨hx, fun e he m hm => ?_⟩
  change charge ε D e ≤ Finsupp.weight xBase m
  rw [xBase_eq]
  by_cases he' : e = 1
  · subst e
    apply le_trans _ (Nat.cast_nonneg _)
    simpa [charge] using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) hD
  · have := hok e he m hm
    rw [ite_eq_right he'] at this
    exact le_of_not_gt fun hbad => this ⟨low_pow hx e m hm, hbad⟩

universe u

/-- Count of tests needed per coordinate system. The ratio tests/unknowns is < 1/K;
the very same list of monomials and tests works for every system, over any characteristic
p coefficient ring. -/
public theorem recipe {K : ℝ} {T : ℕ}
    (hD : D = T * (p:ℝ)^(s-1)) (hscale : 120 * K ≤ (ε * Real.log s)^2)
    (hs : 2 ≤ s) (hT : s^6 ≤ T) (hε : 0 < ε) (hε' : ε ≤ 1/100) (hK : 1 ≤ K) :
    ∃ (U : Finset (Fin 2 × Fin s →₀ ℕ)) (B : Finset (ℕ × (Fin 2 × Fin s →₀ ℕ))),
      K * B.card < U.card ∧
      (∀ m ∈ U, Finsupp.weight (wt p) m = D) ∧
      ∀ {R : Type u} [CommRing R] [CharP R p] (f : WP (Fin 2) s R), f.support ⊆ U →
        ∀ c : Matrix (Fin 2) (Fin 2) (W p s R),
          (∀ q ∈ B, (powX p q.1 (pull c f)).coeff q.2 = 0) →
          Strong p ε D (pull c f) := by
  let d := T * p^(s-1)
  have hDd : D = (d:ℝ) := by simp [d, hD]
  rw [hDd]
  have hd : s^2 * p^(s-1) ≤ d := Nat.mul_le_mul_right _
    ((Nat.pow_le_pow_right (by omega : 0 < s) (by decide : 2 ≤ 6)).trans hT)
  obtain ⟨L, U, B, hcount, hU, hB⟩ := packing (Fact.out (p := p.Prime)).pos hs hε hε' hK hscale hd
  refine ⟨U, B, hcount, fun m hm => (hU m hm).1, ?_⟩
  intro R _ _ f hf c h
  apply strong_of_vanish (L:=L) hε (Nat.cast_nonneg _)
  · exact homog_pull c (fun m hm => (hU m (hf hm)).1)
  · exact energy_pull c (fun m hm => (hU m (hf hm)).2)
  · exact fun e m hbad => h (e, m) ((hB e m).mp hbad)

end OAI.NumberTheory.ABC.Count
end

end

/-!
# Auxiliary polynomial (first step in wit:target)

Apply the count `recipe` over a field, with several coordinate systems simultaneously.
The tests give a list of linear equations, fewer than the monomials we can use,
so a single nonzero polynomial can meet the stronger vanishing conditions for all
the systems.

## Guide to `ABC.Count`

We construct the initial auxiliary polynomial f₀ of §3. The task is simultaneous
vanishing for pairs of Witt variables, in several coordinate systems. For vanishing in
one system, write X and Y for the two Witt vectors *in that system*. In Lean we specify
each system by its matrix from (X,Y) back to original coordinates; `pull` is precomposition
with that matrix. We work entirely with formal polynomials. For the count, we don't even
need invertibility of the coordinate changes.

* `Statement`: `Strong` expresses the desired vanishing in a single system;
  `AuxBound` is the main existence statement in the form we need for abc, with a specific
  sufficient size hypothesis on s.
* `Tilt` and `Concentration`: find an energy cutoff, by a moments argument.
* `Encoding`: a packing argument bounding all violations of `Strong`.
* `Pull` and `PullBounds`: naturality, weight bounds.
* `Recipe`: result corresponding to `wit:count` (`recipe`).
* This file: obtains `auxBound` by linear algebra.

For the size hypothesis of `recipe`, K ≥ 1 stands for 1/ξ in `wit:count` (one only
needs ξ ≤ 1), and we use

  120 K ≤ (ε log s)^2.

For `AuxBound` take K equal to one plus the number of systems. The variance
estimate in `Concentration` gives the sufficient condition 4 + 8 K ≤ ε log s
used in `AuxBound` and `Vanishing.TargetLemma`. We retain exact homogeneity
for the exponent tests for coprime triples in the effective abc proof
(lines 919–1078 of the manuscript).

Though `AuxBound` for abc is stated over a field (not necessarily algebraically closed)
in universe 0, `recipe` allows systems over rings and is universe-polymorphic.

## Comparison with §3.1

As in the paper, the energy filtration is preserved by Witt substitutions, and we want
to impose some linear conditions (coefficient extractions upon certain substitutions)
at a cost that is low compared with the number of monomials to work with, below an energy
cutoff to be determined.

We make two simplifications within this setup:

1. Work with polynomials of *exact* homogeneous weight D. Then given the positive-slot
   part of a monomial there's a single parameter left for allocating both base exponents.
   (After substituting e-th powers for X, there's still homogeneity, with reweighting.)
   For each positive-part monomial of total weight w and deviation x of X-weight from
   its mean parameter M, we get
   * at least D − w choices of monomial for our ansatz,
   * at most 16 x²/(ε D) conditions per system (including all e together).

   Thus we only need a second moment estimate, not fourth.
2. Obtain the cutoff by averaging. Interpreting the above bounds as credits and charges,
   it's enough to be solvent in aggregate with a positive monotone discount factor
   depending on energy. We take this exponential, so the tilted exponents in different
   variables are independent geometric random variables. This lets us dispense with
   simplex integrals, using only a finite summation-by-parts calculation on a lattice box
   to bound the second moment. (We work truncated, with favorable boundary terms.)

As in the paper, the key to concentration is that we have harmonic divergence for the
center and summability of the squares for the variance. We set

  M ≈ (1/2 − ε/10) D,

the target used in the paper. For example, e=1 violations (X-weight < (1/2 − ε/4) D)
occur only if the positive-part X-weight is substantially *below* its center; for higher
powers, after the e=1 conditions, the full X-weight scales by e and we need to force most
excess into the base, so violations occur only if the positive-part X-weight (now in the
power-input variable) is substantially *above* its center.

## After f₀

The polynomial we've constructed need not be nonzero at any given target. But it meets
stronger-than-needed vanishing conditions so there's room for losses. A zero estimate and
a stability argument (the other parts of §3, formalized separately) will extract suitable
derivatives to give nonvanishing.
-/

public section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt MvPolynomial

/-- Solve fewer linear equations than the allowed monomials. -/
theorem solve {σ ι K : Type*} [Field K] [Fintype ι] {U : Finset (σ →₀ ℕ)}
    (h : Fintype.card ι < U.card) (ℓ : ι → MvPolynomial σ K →ₗ[K] K) :
    ∃ f, f ≠ 0 ∧ f.support ⊆ U ∧ ∀ i, ℓ i f = 0 := by
  let b : Module.Basis U K _ := basisRestrictSupport K (U : Set (σ →₀ ℕ))
  have := Module.Finite.of_basis b
  let T := (LinearMap.pi ℓ).domRestrict (restrictSupport K (U : Set (σ →₀ ℕ)))
  have hker : T.ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rwa [Module.finrank_fintype_fun_eq_card, Module.finrank_eq_card_basis b,
      Fintype.card_coe]
  obtain ⟨f, hf, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨f, fun he => hne (Subtype.ext he), f.property,
    fun i => congrFun (LinearMap.mem_ker.mp hf) i⟩

theorem auxBound : AuxBound := by
  intro p s T _ _ K _ _ ι _ ε D hD hscale hs hT hε hε' c
  have hsq : 120 * (1 + (Fintype.card ι : ℝ)) ≤ (ε * Real.log s)^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hscale 2)
    nlinarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  obtain ⟨U, B, hcard, hU, hB⟩ := recipe.{0} hD hsq hs hT hε hε'
    (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have h : Fintype.card (ι × B) < U.card := by
    rw [Fintype.card_prod, Fintype.card_coe]
    rw [add_mul] at hcard
    exact_mod_cast lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) hcard
  let ℓ : ι × B → WP (Fin 2) s K →ₗ[K] K := fun (i, q) =>
    ((lcoeff K q.val.2).comp (powX p q.val.1).toLinearMap).comp (pull (c i)).toLinearMap
  obtain ⟨f, hf, hsupp, hkill⟩ := solve h ℓ
  exact ⟨f, hf, fun m hm => hU m (hsupp hm),
    fun i => hB f hsupp (c i) fun q hq => hkill (i, ⟨q, hq⟩)⟩

end OAI.NumberTheory.ABC.Count
