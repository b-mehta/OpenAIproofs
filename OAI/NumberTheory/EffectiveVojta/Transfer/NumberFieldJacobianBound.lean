module

public import OAI.NumberTheory.EffectiveVojta.Transfer.NumberFieldJacobian
public import OAI.NumberTheory.EffectiveVojta.Transfer.PrimeMarkers
public import OAI.NumberTheory.EffectiveVojta.Transfer.GaloisAction
public import OAI.NumberTheory.EffectiveVojta.Transfer.ArithmeticLimitData
import OAI.NumberTheory.EffectiveVojta.Transfer.TensorValuation
import OAI.NumberTheory.EffectiveVojta.Transfer.GainBound
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldHomomorphism

/-!
# From globally valued fields to the number-field Jacobian inequality

The local valuation estimate on conjugate fields and the arithmetic
limit bound the mean gain by the root discriminant term.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Transfer
open ManySortedModel

universe u
variable {C : Type u}
open OAI.NumberTheory.Vojta.Geometry MeasureTheory
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian (tests)

variable (F : Fam C) [∀ c, Field (F c)] [∀ c, NumberField (F c)]
variable (N : Fam C) [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N]

variable {F N} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory F] [M.NumberFieldTheory N]
variable (S : Symmetry F N M)

section
variable {K I A : Type} [Field K] {H : M.R} (ev : K →+* M.ty F)
variable (W : Packet S.G K) (φ : W.E →+* M.ty N)
variable (hact : ∀ (g : S.G) x, φ (g • x) = g • φ x)
variable (heval : ∀ g x, φ (W.θ g x) = S.e g (ev x))

include hact heval in
/-- If z in E is fixed by the pointwise stabilizer of one of the copies
of K, then its image lands in the corresponding copy of `*F`. -/
private lemma lift (g : S.G) (z : W.E)
    (h : ∀ j : S.G, (∀ x, j • W.θ g x = W.θ g x) → j • z = z) :
    ∃ b, φ z = S.e g b := by
  refine (S.lift g (φ z) ?_).imp (fun _ => Eq.symm)
  intro j hj
  rw [← hact, h j]
  intro x
  apply φ.injective
  rw [hact, heval, hj]

variable (ℓ : Limit H φ)

include heval in
/-- In a valuation where some test has nonzero log in the limit,
some test also has nonzero log in N. -/
private lemma dirty (f : I → K) (v : ℓ.V)
    (h : ¬ ∀ a, Real.log (ℓ.G.abs v (tests (fun g i => W.θ g (f i)) a)) = 0) :
    ∃ a, M.logAbs (tests (fun g i => S.e g (ev (f i))) a) (ℓ.spot v) ≠ 0 := by
  obtain ⟨a, ha⟩ := not_forall.mp h
  have e : φ (tests (fun g i => W.θ g (f i)) a) =
      tests (fun g i => S.e g (ev (f i))) a := by
    rcases a with ⟨g, i⟩ | ⟨g, j, i⟩ <;> simp only [tests, map_sub, heval]
  exact ⟨a, fun hz => ha (by rw [← (ℓ.val v _).eq, e, hz, zero_div, st_zero])⟩

variable (F) in
/-- Clip ramification, to ensure density control, without clipping at marked places. -/
private def clipped (r : M.Q) : M.Cost F :=
  M.ram F ⊓ |M.logAbs (M.ratHom F r)|

private lemma clipped_nonneg (r : M.Q) : 0 ≤ clipped F r :=
  le_inf M.ram_nonneg (abs_nonneg _)

variable [M.NFHom F N] (r : M.Q) (t : W.L)
variable (ht : φ (algebraMap W.L W.E t) = M.ratHom N r)
variable [Fintype I]

include hact heval ht in
private lemma covers (g : S.G) (v : ℓ.V) (f : I → K) {p : ℝ}
    (marks : ∀ (w : M.Place N), 0 < w.logP →
      ∀ a, M.logAbs (tests (fun j i => S.e j (ev (f i))) a) w ≠ 0 →
        M.logAbs (M.ratHom N r) w = -w.logP)
    (price : ReadAt (ℓ.scale v)
      ((clipped F r) ((S.e g).comap (ℓ.spot v)) +
        penalty (ev ∘ f) ((S.e g).comap (ℓ.spot v))) p) :
    W.Covers (ℓ.G.abs v) (ℓ.τ v) g f p := by
  let w := ℓ.spot v
  let u := (S.e g).comap w
  have hzero := ReadAt.zero price.scale_pos
  refine ⟨hzero.mono price (add_nonneg (Cost.nonneg_iff.mp (clipped_nonneg r) u)
    (Cost.nonneg_iff.mp (penalty_nonneg (ev ∘ f)) u)), fun pos dirtyChart => ?_⟩
  obtain ⟨a, ha⟩ := dirty S ev W φ heval ℓ f v dirtyChart
  have step : ReadAt _ w.logP _ := ℓ.step v pos
  have marked := marks w (hzero.lt step pos) a ha
  -- No clipping.
  have P : u.logP = w.logP := (S.e g).logP_comap w
  have clip : clipped F r u = M.ram F u := by
    rw [clipped, Cost.inf_apply, Cost.abs_apply, (S.e g).logAbs_comap w, S.e_rat, marked,
      abs_neg, ← P, abs_of_nonneg u.logP_nonneg, inf_eq_left, ← M.ram_add_step]
    exact le_add_of_nonneg_right u.step_nonneg
  rw [clip] at price
  refine ⟨⟨t, ?_⟩, fun i hi => step.mono price ?_, fun z hz hlt => ?_⟩
  · -- Marker gives a uniformizer.
    rw [← (ℓ.val v _).eq, ht, marked, ← step.neg.eq]
  · -- Nonunit coordinate: total payment is a full logP.
    rw [penalty_apply, ite_eq_right fun hu => hi (by rw [← (ℓ.val v _).eq, heval,
      ← (S.e g).logAbs_comap w, ← Function.comp_apply (f := ev), hu i, zero_div, st_zero]),
      M.ram_add_step, P]
  · -- Round in F's value group.
    obtain ⟨b, hb⟩ := lift S ev W φ hact heval g z hz
    have read := ℓ.val v z
    rw [hb, ← (S.e g).logAbs_comap w] at read
    exact read.mono price ((u.logAbs_lt_round b ((read.lt step hlt).trans_eq P.symm)).trans
      (le_add_of_nonneg_right (Cost.nonneg_iff.mp (penalty_nonneg (ev ∘ f)) u)))

variable [CharZero K] [DecidableEq I] [Fintype A] [Nonempty A]

include hact heval ht in
private lemma bound
    (hs : (ArithmeticLimit.restrict ℓ.G (algebraMap W.L W.E)).Steps ℓ.τ)
    (hj : (ArithmeticLimit.restrict ℓ.G (algebraMap W.L W.E)).LogJac ℚ ℓ.τ)
    (b : Module.Basis I K Ω[K⁄ℚ]) (f : A → I → K) (J : A → K)
    (hf : ∀ a i, f a i ≠ 0)
    (hJ : ∀ a, J a = b.det (fun i => dlog ℚ (f a i)))
    (hn : ∀ a, J a ≠ 0)
    (hm : ∀ a (w : M.Place N), 0 < w.logP →
      ∀ k, M.logAbs (tests (fun j i => S.e j (ev (f a i))) k) w ≠ 0 →
        M.logAbs (M.ratHom N r) w = -w.logP) :
    Minor H (M.mean (gain (ev ∘ J) (fun a => ev ∘ f a)) - M.disc F) := by
  -- Cost on F, pulled over to N in one copy for each group element.
  have ctrl g : Controlled ℓ.scl
      ((S.e g).pull (clipped F r - gain (ev ∘ J) (fun a => ev ∘ f a))) := by
    rw [Hom.pull_sub]
    refine ((Hom.pull_abs (S.e g) _).symm ▸ (ℓ.ctrl_pull_logAbs (S.e g) ⟨_, ht.trans
      (S.e_rat g r).symm⟩).abs).of_le ?_ ((S.e g).pull_mono inf_le_right) |>.sub
      (ℓ.ctrl_pull_gain _ (fun a => ⟨_, heval g _⟩) (fun a i => ⟨_, heval g _⟩))
    exact (S.e g).pull_zero ▸ (S.e g).pull_mono (clipped_nonneg r)
  choose d hd using fun g => ℓ.exists_read (ctrl g)
  -- These costs suffice: choose a maximizing chart in each copy.
  have cover g v : ∃ a, W.Covers (ℓ.G.abs v) (ℓ.τ v) g (f a)
      (d g v + Real.log (ℓ.G.abs v (W.θ g (J a)))) := by
    obtain ⟨a, ha⟩ := exists_chart (ev ∘ J) (fun a => ev ∘ f a) ((S.e g).comap (ℓ.spot v))
    refine ⟨a, covers S ev W φ hact heval ℓ r t ht g v _ (hm a) ?_⟩
    have hp := (hd g v).add (ℓ.val v (W.θ g (J a)))
    rwa [heval, ← Hom.logAbs_comap, Hom.pull_apply, Cost.sub_apply, ha,
      Function.comp_apply, sub_sub_eq_add_sub, sub_add_cancel] at hp
  obtain ⟨g, hg⟩ := W.pay ℓ.G ℓ.τ ℓ.trivial_rat hs hj b f J hf hJ hn d
    (fun g => (ℓ.integral (ctrl g) (hd g)).1) cover
  -- Nonnegative integral hence nonnegative mean up to little-o.
  have hm := Hom.mean_pull (S.e g) _ ▸ (ℓ.integral (ctrl g) (hd g)).2.neg
  refine ((hm.modest.st_div_nonpos_iff ℓ.unlimited.pos).mp
    (hm.eq.trans_le (neg_nonpos.mpr hg))).of_le ?_
  simpa [mean_sub] using sub_le_sub_left ((M.mean_mono inf_le_left).trans M.mean_ram_le) _

end

variable [M.NumberFieldTheory .rat] [M.NFHom F N] [M.NFHom .rat N]

/-- Jacobian inequality assuming Symmetry, Markers and Limits.
The first two need only be supplied in case of bounded degree. -/
public theorem numberFieldJacobianBound_of_limits
    (h : (∃ n : ℕ, M.degree F ≤ n) → Nonempty (Symmetry F N M) ∧ Markers N M)
    (hl : HasLimits M N) : NumberFieldJacobianBound M F := by
  intro hdeg H hH K _ _ _ ev hht I _ _ b A _ _ f hf J hJ hn
  obtain ⟨⟨S⟩, marks⟩ := h hdeg
  let B := M.modestField N hH
  let θ (g) := (S.e g).map.comp ev
  have hb g x : θ g x ∈ B := show Modest H (M.height (S.e g (ev x))) from
    Hom.height_map (S.e g) (ev x) ▸ hht x
  have hk q (hq : q ∈ M.smallField .rat hH) : M.ratHom N q ∈ B := show Modest H (M.height _) from
    Hom.height_map (M.ratHom N) q ▸ Little.modest hq

  -- Mark places where any chart test fails.
  let y := fun z : A × _ => tests (fun g i => θ g (f z.1 i)) z.2
  have hy : ∀ z, y z ∈ B := by
    rintro ⟨a, ⟨g, i⟩ | ⟨g, j, i⟩⟩
    exacts [hb g _, B.sub_mem (hb g _) (hb j _)]
  obtain ⟨r, hr, marked⟩ := marks H y hy

  -- Take limit on a finitely generated, G-stable field containing
  -- marker and conjugates, with good algebraic independence.
  obtain ⟨W, φ, ψ, hφ, hact, heval, hψ, ⟨t, ht⟩, hai⟩ :=
    exists_packet (M.ratHom N).map S.fixed θ (fun g j x => S.smul_e g j (ev x)) B hb _ hk r hr
  obtain ⟨ℓ, jac⟩ := hl H φ hH hφ
  obtain ⟨hs, hj⟩ := jac (algebraMap W.L W.E) ψ (fun x => (hψ x).symm) (fun x => x.property) hai

  exact bound S ev W φ hact heval ℓ r t (ht ▸ (hψ t).symm) hs hj b f J hf hJ hn
    (fun a w hw z => marked w hw (a, z))

end OAI.NumberTheory.EffectiveVojta.Transfer
