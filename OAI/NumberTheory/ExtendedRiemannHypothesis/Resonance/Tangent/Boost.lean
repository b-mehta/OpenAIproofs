module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Psi
public import OAI.NumberTheory.Transcendence.Tensor.Price
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Tactic
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Depth
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Bins
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Sig
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Target
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Fraction
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Tree
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Circuit
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Derived
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Support
import Mathlib.FieldTheory.Finite.Basic
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Grades

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Split

/-!
# Local representatives

We use a fixed symbolic split per genuine vector and degree. The local part
`l.rep` obeys the graded bound when the vector is ready (has depth both
at the common wall and at the curved profile on the band). More precisely
it is tight on the zone, by `locate`. The `l.rem` remainder has high depth
on the wider strip.

Additionally, we arrange that both pieces preserve any bin wall bound
(of a particular form; there are only finitely many bins). This is used
in the multiplication argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}

/-- Interpret genuine vectors. -/
def lift (D : Depth q E) : Sig n E (ZMod q) →+* Vec D n :=
  D.ι.toRingHom.compLeft (Fin n)

/-- Degree in range, with wall and band bounds as needed for localization. -/
structure Ready (p : Params q) (D : Depth q E) (i : ℕ) (x : Sig n E (ZMod q)) : Prop where
  pos : 1 ≤ i
  le : i ≤ p.k
  profile : ∃ f, Deep p (lift D x) f ∧
    (∀ P : Plane, p.W * max 0 (-p.T * P 0 - P 1) ≤ f P) ∧
    ∀ P : Plane, P 0 / i ∈ Set.Icc (1 + p.eta / 2) (q - p.eta / 2) →
      i * p.psi (P 0 / i) ≤ f P

/-- Off sector and sufficiently far from zero, the bin wall gives high depth. -/
def off (b : p.Bin) : Set Plane :=
  {P | P ∉ b.sector ∧ p.B ^ 4 ≤ p.W * ‖P‖}

variable (l) {i : ℕ} {x : Sig n E (ZMod q)}

theorem penalty_isPL (i : ℕ) : IsPL (l.penalty i) := by
  have hx : IsPL (fun P => P 0) := by
    convert IsPL.pair ⟨PiLp.single 2 0 1, 0⟩ using 1
    ext
    simp [EuclideanSpace.inner_single_left]
  let t := (i : ℝ)⁻¹ • PL.mk _ hx - PL.const l.t0
  let f := (p.B ^ 20) • ((t ⊔ -t) - PL.const ((p.B ^ 3)⁻¹))
  convert f.isPL using 1
  ext
  simp [f, t, penalty, dev, div_eq_inv_mul, abs_eq_max_neg]

private theorem split {f : Plane → ℝ} (hx : Deep p (lift D x) f) (i : ℕ) :
    ∃ y, Deep p y (fun P => f P + max 0 (l.penalty i P)) ∧
         Deep p (lift D x - y) (fun P => f P + max 0 (-l.penalty i P)) := by
  let g := PL.mk _ (l.penalty_isPL i)
  let L := p.c • (0 ⊔ g)
  let R := p.c • (0 ⊔ -g)
  have h : ∀ P : Plane, min (L P) (R P) ≤ 0 := by
    intro P
    rcases le_total (g P) 0 with h | h
    · exact min_le_of_left_le (by simp [L, h])
    · exact min_le_of_right_le (by simp [R, h])
  choose y hy hy' using fun a => D.split (x := x a) (hx a) L R h
  exact ⟨y, fun a => (hy a).mono fun _ => (mul_add ..).le,
    fun a => (hy' a).mono fun _ => (mul_add ..).le⟩

private theorem combine (p : Params q) (x : Vec D n) :
    ∃ S, High p x S ∧ ∀ b : p.Bin, High p x (off b) → off b ⊆ S := by
  classical
  suffices ∀ s : Finset p.Bin, ∃ S, High p x S ∧ ∀ b ∈ s, High p x (off b) → off b ⊆ S from
    by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, Deep.bot.high (by simp), by simp⟩
  | @insert b s _ ih =>
    obtain ⟨S, hS, hb⟩ := ih
    by_cases h : High p x (off b)
    · refine ⟨_, h.union hS, fun b' hb' h' => ?_⟩
      rcases Finset.mem_insert.mp hb' with rfl | hb'
      · exact Set.subset_union_left
      · exact (hb b' hb' h').trans Set.subset_union_right
    · refine ⟨S, hS, fun b' hb' h' => ?_⟩
      rcases Finset.mem_insert.mp hb' with rfl | hb'
      · exact (h h').elim
      · exact hb b' hb' h'

private theorem exists_rep (D : Depth q E) (i : ℕ) (x : Sig n E (ZMod q)) :
    ∃ y, Ready p D i x →
      l.Tight i y (l.zone i) ∧
      High p (lift D x - y) (l.strip i) ∧
      ∀ b : p.Bin, High p (lift D x) (off b) → High p y (off b) := by
  by_cases hx : Ready p D i x
  swap
  · exact ⟨0, fun h => (hx h).elim⟩
  obtain ⟨f, hf, hwall, hband⟩ := hx.profile
  obtain ⟨S, hS, hall⟩ := combine p (lift D x)
  obtain ⟨y, hy, hy'⟩ := split l (hf.sup hS) i
  refine ⟨y, fun _ => ⟨hy.mono fun P => ?_, hy'.high fun P hP => ?_, fun b hb => ?_⟩⟩
  · refine le_trans ?_ (add_le_add (le_max_left ..) le_rfl)
    rcases lt_or_ge (f P + max 0 (l.penalty i P)) (l.aff i P + p.zeta) with h | h
    · obtain ⟨ha, hP⟩ := locate hx.pos hx.le (hwall P) (hband P) h
      exact (ask_on hP).le.trans ha
    · exact ask_le.trans h
  · apply (le_max_of_le_right (strip_penalty hP)).trans
    exact le_add_of_nonneg_left (le_max_of_le_right cap_nonneg)
  · exact hy.high fun P hP =>
      (le_max_of_le_right (cap_on (hall b hb hP)).ge).trans
        (le_add_of_nonneg_right (le_max_left ..))

variable (D)

/-- Local representative (term with a star in Lemma t:loc). -/
@[no_expose] def rep (i : ℕ) (x : Sig n E (ZMod q)) : Vec D n :=
  (exists_rep l D i x).choose

/-- Remainder of a signal at this degree. -/
def rem (i : ℕ) (x : Sig n E (ZMod q)) : Vec D n :=
  lift D x - l.rep D i x

variable {D}

namespace Ready

theorem tight (hx : Ready p D i x) : l.Tight i (l.rep D i x) (l.zone i) :=
  ((exists_rep l D i x).choose_spec hx).1

theorem rem_high (hx : Ready p D i x) : High p (l.rem D i x) (l.strip i) :=
  ((exists_rep l D i x).choose_spec hx).2.1

theorem high_off (hx : Ready p D i x) {b : p.Bin} (hoff : High p (lift D x) (off b)) :
    High p (l.rep D i x) (off b) :=
  ((exists_rep l D i x).choose_spec hx).2.2 b hoff

theorem rem_off (hx : Ready p D i x) {b : p.Bin} (hoff : High p (lift D x) (off b)) :
    High p (l.rem D i x) (off b) :=
  hoff.sub (hx.high_off l hoff)

/-- Tighten possible shallowness using the genuine vector's high depth on
an exceptional set. Only high depth within the zone matters. -/
theorem tighten (hx : Ready p D i x) {S : Set Plane}
    (h : High p (lift D x) (l.zone i \ S)) : l.Tight i (l.rep D i x) (l.zone i ∩ S) := by
  have hr := (hx.rem_high l).restrict (show l.zone i \ S ⊆ l.strip i from
    Set.sdiff_subset.trans zone_strip)
  have hs : High p (l.rep D i x) (l.zone i \ S) := by
    simpa only [rem, sub_sub_cancel] using h.sub hr
  exact (hx.tight l).cut hs fun P hP hne =>
    ⟨⟨hP, fun hm => hne ⟨hP, hm⟩⟩, zone_paid hx.pos hx.le hP⟩

end Ready

/-- Agreement near the tangent. These relations add even if intermediate
partial sums are not themselves known to be ready. -/
structure Models (i : ℕ) (x : Sig n E (ZMod q)) (y : Vec D n) : Prop where
  tight : l.Tight i y (l.zone i)
  high : High p (lift D x - y) (l.zone i)

theorem Ready.models (hx : Ready p D i x) : l.Models i x (l.rep D i x) :=
  ⟨hx.tight l, (hx.rem_high l).restrict zone_strip⟩

variable {l} {y : Vec D n}

theorem Models.sub {x' : Sig n E (ZMod q)} {y' : Vec D n}
    (h : l.Models i x y) (h' : l.Models i x' y') : l.Models i (x - x') (y - y') := by
  refine ⟨h.tight.sub h'.tight, ?_⟩
  rw [map_sub, sub_sub_sub_comm]
  exact h.high.sub h'.high

theorem Models.sum {ι : Type*} {s : Finset ι} {x : ι → Sig n E (ZMod q)}
    {y : ι → Vec D n} (h : ∀ a ∈ s, l.Models i (x a) (y a)) :
    l.Models i (∑ a ∈ s, x a) (∑ a ∈ s, y a) := by
  refine ⟨Tight.sum fun a ha => (h a ha).tight, ?_⟩
  rw [map_sum, ← Finset.sum_sub_distrib]
  exact Deep.sum fun a ha => (h a ha).high

/-- In particular, linear relations transfer to congruences on representatives. -/
theorem Ready.cong (hx : Ready p D i x) (h : l.Models i x y) :
    l.Cong i (l.rep D i x) y := by
  refine (hx.tight l).patch h.tight (fun _ => zone_paid hx.pos hx.le) ?_
  simpa only [sub_sub_sub_cancel_left] using h.high.sub (hx.models l).high

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end

end

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Action

/-!
# Controller operations

The permutation action respects congruences. Modulo the graded ideal,
it also commutes with taking representatives: here we match near the
tangent using a buffer to absorb the controller's small horizontal
perturbation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}

/-- Action of the genuine controller permutation on formal vectors. -/
def act (D : Depth q E) (π : E → Equiv.Perm (Fin n)) : Vec D n ≃+* Vec D n :=
  scrambleOver D.ι.toRingHom π

theorem act_inv (D : Depth q E) (π : E → Equiv.Perm (Fin n)) :
    act D π⁻¹ = (act D π).symm := scrambleOver_inv ..

theorem act_lift (π : E → Equiv.Perm (Fin n)) (x : Sig n E (ZMod q)) :
    act D π (lift D x) = lift D (scramble π x) :=
  (map_scramble ..).symm

/-- One column of the permuting matrix. -/
def col (D : Depth q E) (π : E → Equiv.Perm (Fin n)) (j : Fin n) : Vec D n :=
  fun a => D.ι (permEntry (ZMod q) π a j)

/-- Depth bound on controller entries. -/
def PermWall (p : Params q) (D : Depth q E) (π : E → Equiv.Perm (Fin n)) : Prop :=
  ∀ j, Deep p (col D π j) (ctrl p)

variable {π : E → Equiv.Perm (Fin n)} {i : ℕ} {x y : Vec D n}

namespace PermWall

theorem inv (h : PermWall p D π) : PermWall p D π⁻¹ := by
  intro j a
  unfold col
  rw [permEntry_inv]
  exact h a j

theorem tight (h : PermWall p D π) (j : Fin n) :
    l.Tight 0 (col D π j) (ctrlZone p) := by
  refine (h j).mono fun P => ?_
  by_cases hc : P ∈ ctrlZone p
  · rw [ask_on hc]
    exact ctrl_dominates
  · rw [ask_off hc]
    exact ctrl_dominates' hc

theorem high (h : PermWall p D π) (j : Fin n) : High p (col D π j) (ctrlZone p)ᶜ :=
  (h j).high fun _ hP => le_of_not_gt hP

end PermWall

private theorem act_eq :
    act D π x = ∑ j, col D π j * (fun _ => x j) := by
  funext a
  rw [Finset.sum_apply]
  exact scrambleOver_apply ..

theorem Tight.action {S T : Set Plane} (hx : l.Tight i x S)
    (h : PermWall p D π) (hadd : ∀ P ∈ ctrlZone p, ∀ Q ∈ S, P + Q ∈ T) :
    l.Tight i (act D π x) T := by
  rw [act_eq, ← zero_add i]
  exact Tight.sum fun j _ => (h.tight j).mul (fun _ => hx j) hadd

theorem Cong.action (hxy : l.Cong i x y) (h : PermWall p D π) :
    l.Cong i (act D π x) (act D π y) := by
  refine ⟨hxy.grade.action h (by simp), ?_⟩
  rw [← map_sub]
  exact hxy.err.action h (by simp)

private theorem high_buffer (hi : 1 ≤ i) (hx : High p x (l.strip i))
    (h : PermWall p D π) : High p (act D π x) (l.buffer i) := by
  rw [act_eq]
  refine Deep.sum fun j _ =>
    (h.high j).mul (T := l.strip i) (fun _ => hx j) fun P Q hm => ?_
  by_cases hc : P ∈ ctrlZone p
  · exact Or.inr (buffer_shift hi hc hm)
  · exact Or.inl hc

theorem Ready.action (l : Tangent p p.psi) {x : Sig n E (ZMod q)}
    (hx : Ready p D i x) (hy : Ready p D i (scramble π x)) (h : PermWall p D π) :
    l.Cong i (l.rep D i (scramble π x)) (act D π (l.rep D i x)) := by
  refine ((hy.tight l).enlarge (zone_buffer hx.pos hx.le)).patch
    ((hx.tight l).action h fun _ hc _ => ctrl_add_buffer hx.pos hx.le hc)
    (fun _ => buffer_paid) ?_
  simpa only [rem, map_sub, act_lift, sub_sub_sub_cancel_left] using
    (high_buffer hx.pos (hx.rem_high l) h).sub ((hy.rem_high l).restrict buffer_strip)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end

end

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Zones

/-!
# More estimates on tangent zones

In particular:
* Momenta within zones satisfy the fraction tolerance.
* Even the weaker pin error bound ensures a summand is in its wider strip.
* At contact points in the target, the precision margin covers the boost.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {q : ℕ} {p : Params q} (l : Tangent p p.psi)

variable {l} {i j : ℕ} {P Q : Plane}

theorem zone_pos (hi : 1 ≤ i) (h : P ∈ l.zone i) : 0 < P 0 :=
  lt_of_lt_of_le zero_lt_one (zone_one hi h)

theorem zone_upper (hi : 1 ≤ i) (hik : i ≤ p.k) (h : P ∈ l.zone i) : P 0 ≤ p.B ^ 2 := by
  have := (div_le_iff₀ (by positivity : 0 < (i : ℝ))).mp (zone_band h).2
  exact this.trans (by pulse_bound p [hik])

theorem zone_slope (hi : 1 ≤ i) (h : P ∈ l.zone i) : |slope P| < p.U := by
  have hp := zone_pos hi h
  rw [abs_lt, slope, lt_div_iff₀ hp, div_lt_iff₀ hp]
  exact ⟨lt_of_lt_of_le
    (mul_lt_mul_of_pos_right (neg_lt_neg (by pulse_bound p)) hp)
    h.2.1, h.2.2⟩

/-- The horizontal fraction test. -/
theorem zone_ratio (hi : 1 ≤ i) (hP : P ∈ l.zone i) (hQ : Q ∈ l.zone 1) :
    |Q 0 / P 0 - 1 / i| ≤ p.chi := by
  have hp := zone_pos hi hP
  have hp' := zone_one hi hP
  have ht : |Q 0 - P 0 / i| ≤ 2 * p.w0 := by
    have hq : |Q 0 - l.t0| ≤ p.w0 := by simpa [dev] using hQ.1.le
    have hpp : |l.t0 - P 0 / i| ≤ p.w0 := by rw [abs_sub_comm]; exact hP.1.le
    rw [two_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add hq hpp)
  calc
    _ = |(Q 0 - P 0 / i) / P 0| := by congr 1; field_simp
    _ ≤ 2 * p.w0 := by
      rw [abs_div, abs_of_pos hp]
      exact (div_le_self (abs_nonneg _) hp').trans ht
    _ ≤ _ := by pulse_bound p

theorem strip_of_pin (hP : P ∈ l.zone i)
    (h : |Q 0 / j - P 0 / i| ≤ (p.B ^ 8)⁻¹) : Q ∈ l.strip j := by
  apply le_trans (abs_sub_le _ (P 0 / i) _)
  exact le_trans (add_le_add h hP.1.le) (by pulse_bound p)

/-- Part of the target region where this particular tangent makes contact. -/
def contact (l : Tangent p p.psi) : Set Plane :=
  {P ∈ p.boostRegion | l.A * (P 0 / p.k) + l.C = p.psi (P 0 / p.k)}

theorem cover (p : Params q) :
    ∃ S : Finset (Tangent p p.psi), ∀ P ∈ p.boostRegion, ∃ l ∈ S, P ∈ l.contact := by
  obtain ⟨S, hS⟩ := p.psi_cover.2
  refine ⟨S, fun P hP => ?_⟩
  obtain ⟨l, hl, h⟩ := hS _ hP.1
  exact ⟨l, hl, hP, h⟩

theorem contact_zone : l.contact ⊆ l.zone p.k := by
  rintro P ⟨⟨⟨hl, hu⟩, hs⟩, he⟩
  have hin : P 0 / p.k ∈ Set.Icc 1 (q : ℝ) :=
    ⟨by linarith [p.eta_pos], by linarith [p.eta_pos]⟩
  have hp : 0 < P 0 := lt_of_lt_of_le zero_lt_one (hz_one p.k_pos hin.1)
  refine ⟨?_, ?_, ?_⟩
  · by_contra! h
    linarith [l.gap _ hin h, p.zeta_pos]
  · rw [← le_div_iff₀ hp]
    exact le_trans (by linarith [p.T_pos]) hs.1
  · rw [← div_lt_iff₀ hp]
    exact hs.2.trans_lt (by pulse_bound p)

theorem contact_strip_unit (h : P ∈ l.contact) : (p.k : ℝ)⁻¹ • P ∈ l.strip 1 := by
  have hs := zone_strip (contact_zone h)
  change |P 0 / p.k - l.t0| ≤ _ at hs
  simpa [strip, dev, div_eq_inv_mul] using hs

/-- Unscaled aspiration on the target. -/
def goal (p : Params q) (P : Plane) : ℝ := (1 + p.sigma) * p.k * p.psi (P 0 / p.k)

theorem goal_bound (h : P ∈ l.contact) : goal p P ≤ l.aff p.k P + p.zeta := by
  rw [slope_decomp p.k_pos, h.2]
  have hZ := contact_zone h
  have hx := zone_upper p.k_pos le_rfl hZ
  have hy : P 1 ≤ p.T * P 0 :=
    (div_le_iff₀ (zone_pos p.k_pos hZ)).mp h.1.2.2
  have hz : p.psi (P 0 / p.k) ≤ q := p.psi_cover.1 _ (zone_band hZ)
  have hsum :
      p.sigma * p.k * p.psi (P 0 / p.k) +
        p.kappa * (2 * p.T * P 0 + P 1) ≤ p.zeta := by
    pulse_bound p [hx, hy, hz]
  unfold goal
  linear_combination hsum

theorem goal_small (h : P ∈ l.contact) : goal p P ≤ p.B ^ 4 :=
  (goal_bound h).trans (zone_paid p.k_pos le_rfl (contact_zone h))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end

end

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Multiply

/-!
# The filtered multiplication identity

For a fixed pair of input bins the product of the representatives is
congruent to the sum of representatives over retained packets (the heart
of Lemma t:transfer).

We include even the pairs with an unaccepted input bin. The localization
argument handles all pairs uniformly; a pair of possible shallow points
automatically qualifies for acceptance, and moreover retention of an
output bin at their sum, by the zone fraction geometry.

This gives localization to a region where we can patch in an argument
using the exact genuine-vector identity. There we reason by high depth
rather than just affine depth plus precision. In particular we take
advantage of the wider strips for remainders.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}

/-- Downward slope set for possible shallowness in the first factor. -/
def down (p : Params q) : Set Plane := {P | slope P ≤ -(2 * p.g)}

/-- Upward slope set for possible shallowness in the second factor. -/
def up (p : Params q) : Set Plane := {P | 2 * p.g ≤ slope P}

/-- Region for patching: in the degree i+1 zone, with slope in at least
one retained closed bin. -/
def routed (l : Tangent p p.psi) (i : ℕ) (b c : p.Bin) : Set Plane :=
  {P ∈ l.zone (i + 1) | ∃ w, b.Retain c w (i + 1) ∧ slope P ∈ w.I}

open Params (Bin)

variable {i : ℕ} {b c w : p.Bin} {P Q : Plane}

theorem off_zone (hi : 1 ≤ i) (hz : P ∈ l.zone i) (h : P ∉ b.sector) : P ∈ off b := by
  have : 1 ≤ ‖P‖ :=
    (zone_one hi hz).trans ((le_abs_self _).trans (PiLp.norm_apply_le P 0))
  exact ⟨h, by pulse_bound p [this]⟩

theorem Ready.sector (l : Tangent p p.psi) {x : Sig n E (ZMod q)}
    (hx : Ready p D i x) (ho : High p (lift D x) (off b)) :
    l.Tight i (l.rep D i x) (l.zone i ∩ b.sector) :=
  hx.tighten l (ho.restrict fun _ h => off_zone hx.pos h.1 h.2)

private theorem add_routed (hi : 1 ≤ i)
    (hP : P ∈ (l.zone 1 ∩ b.sector) ∩ down p)
    (hQ : Q ∈ (l.zone i ∩ c.sector) ∩ up p) : P + Q ∈ l.routed i b c := by
  rcases hP with ⟨⟨hzP, hsP⟩, hd⟩
  rcases hQ with ⟨⟨hzQ, hsQ⟩, hu⟩
  have hz : P + Q ∈ l.zone (i + 1) := add_comm 1 i ▸ add_mem_zone le_rfl hi hzP hzQ
  have hp := zone_pos le_rfl hzP
  have hq := zone_pos hi hzQ
  have rb := Bin.reg_of_mem hsP hp (zone_slope le_rfl hzP).le
  have rc := Bin.reg_of_mem hsQ hq (zone_slope hi hzQ).le
  have hb := (rb.sector hsP).2
  have hc := (rc.sector hsQ).2
  exact ⟨hz, Bin.exists_retain (Bin.acceptX rb hb hd) (Bin.acceptY rc hc hu)
    hp hq rfl hb hc (zone_ratio (Nat.succ_pos _) hz hzP)⟩

private theorem sector_routed (h : b.Retain c w (i + 1)) :
    l.zone (i + 1) ∩ w.sector ⊆ l.routed i b c :=
  fun _ hp => ⟨hp.1, w, h, (h.regW.sector hp.2).2⟩

private theorem off_routed (h : ¬b.Retain c w (i + 1)) :
    l.routed i b c ⊆ off w := by
  rintro P ⟨hz, w', h', hs⟩
  have hi := Nat.succ_pos i
  refine off_zone hi hz fun hw => ?_
  have e : w = w' := p.fan.unique hw (h'.regW.cover (zone_pos hi hz) hs)
  exact h (e.symm ▸ h')

private theorem pin (hi : 1 ≤ i) (hik : i + 1 ≤ p.k)
    (h : P + Q ∈ l.routed i b c) (hp : P ∉ off b) (hq : Q ∉ off c) :
    P ∈ l.strip 1 ∧ Q ∈ l.strip i := by
  have near {u : p.Bin} {X : Plane} (hx : X ∉ off u) :
      X ∈ u.sector ∨ p.W * ‖X‖ ≤ p.B ^ 4 :=
    or_iff_not_imp_left.mpr fun hn => le_of_not_ge fun h' => hx ⟨hn, h'⟩
  rcases h with ⟨hz, w, hr, hs⟩
  have hi' := Nat.succ_pos i
  obtain ⟨hP, hQ⟩ := hr.pin_of_near hi (near hp) (near hq) rfl
    (zone_pos hi' hz) (zone_upper hi' hik hz) hs
  exact ⟨strip_of_pin hz (by simpa using hP), strip_of_pin hz hQ⟩

variable {x y : Sig n E (ZMod q)} {z : p.Bin → Sig n E (ZMod q)} {s : Finset p.Bin}

/-- On the routed region, the product of representatives agrees to high
depth with the genuine product. Here the split pieces need off-sector
depth globally (not just within the zone), so we can apply the pin. -/
private theorem product_high
    (hik : i + 1 ≤ p.k) (hx : Ready p D 1 x) (hy : Ready p D i y)
    (hb : High p (lift D x) (off b)) (hc : High p (lift D y) (off c)) :
    High p (lift D (x * y) - l.rep D 1 x * l.rep D i y) (l.routed i b c) := by
  rw [map_mul, show lift D x * lift D y - l.rep D 1 x * l.rep D i y =
    l.rem D 1 x * lift D y + l.rep D 1 x * l.rem D i y by
      unfold rem; rw [sub_mul, mul_sub, sub_add_sub_cancel]]
  refine Deep.add
    (((hx.rem_off l hb).union (hx.rem_high l)).mul hc fun P Q h => ?_)
    ((hx.high_off l hb).mul ((hy.rem_off l hc).union (hy.rem_high l)) fun P Q h => ?_)
  · by_cases hp : P ∈ off b
    · exact Or.inl (Or.inl hp)
    by_cases hq : Q ∈ off c
    · exact Or.inr hq
    exact Or.inl (Or.inr (pin hy.pos hik h hp hq).1)
  · by_cases hp : P ∈ off b
    · exact Or.inl hp
    by_cases hq : Q ∈ off c
    · exact Or.inr (Or.inl hq)
    exact Or.inr (Or.inr (pin hy.pos hik h hp hq).2)

/-- Also on the routed region, retained representatives agree with the
full genuine sum. Discarded packets need no localization, only the
genuine wall and exclusion even at a common boundary. -/
private theorem sum_high
    (hs : ∀ w, w ∈ s ↔ b.Retain c w (i + 1))
    (hz : ∀ w ∈ s, Ready p D (i + 1) (z w))
    (hw : ∀ w, High p (lift D (z w)) (off w)) :
    High p (lift D (∑ w, z w) - ∑ w ∈ s, l.rep D (i + 1) (z w)) (l.routed i b c) := by
  classical
  rw [map_sum, ← Finset.sum_sdiff (Finset.subset_univ s), add_sub_assoc,
    ← Finset.sum_sub_distrib]
  exact Deep.add
    (Deep.sum fun w h => (hw w).restrict (off_routed fun hr =>
      (Finset.mem_sdiff.mp h).2 ((hs w).mpr hr)))
    (Deep.sum fun w h => ((hz w h).rem_high l).restrict fun _ hp => zone_strip hp.1)

/-- **Filtered multiplication** (t:multiplication). -/
theorem multiply
    (hik : i + 1 ≤ p.k) (hx : Ready p D 1 x) (hy : Ready p D i y)
    (hb : High p (lift D x) (off b)) (hc : High p (lift D y) (off c))
    (hd : l.Tight 1 (l.rep D 1 x) (down p)) (hu : l.Tight i (l.rep D i y) (up p))
    (hs : ∀ w, w ∈ s ↔ b.Retain c w (i + 1))
    (hz : ∀ w ∈ s, Ready p D (i + 1) (z w))
    (hw : ∀ w, High p (lift D (z w)) (off w)) (he : ∑ w, z w = x * y) :
    l.Cong (i + 1) (∑ w ∈ s, l.rep D (i + 1) (z w)) (l.rep D 1 x * l.rep D i y) := by
  refine Tight.patch (S := l.routed i b c) ?_ ?_
    (fun _ hp => zone_paid (Nat.succ_pos _) hik hp.1) ?_
  · exact Tight.sum fun w h =>
      ((hz w h).sector l (hw w)).enlarge (sector_routed ((hs w).mp h))
  · rw [add_comm i 1]
    exact ((hx.sector l hb).inter hd).mul ((hy.sector l hc).inter hu) fun _ hp _ =>
      add_routed hy.pos hp
  · simpa only [he, sub_sub_sub_cancel_left] using
      (product_high (l := l) hik hx hy hb hc).sub (sum_high hs hz hw)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end

end

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Power

/-!
# Recovering the power

We apply filtered multiplication to each pair of bins, linearity across
the fans, and controller compatibility across the two branches. Then
cancel the lower packet in the graded quotient: we can even do this
locally, at each stage independently, because the product we compare
to is already made of two upward factors.

Thus in the quotient the pulse computes an ordinary power: the power
of a single representative.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ} {V : View Plane E} {s : Setup p V n (ZMod q)}

/-- Held vectors get their cell support; derived vectors at the relevant
degrees and heights are ready. -/
structure Context (s : Setup p V n (ZMod q)) (D : Depth q E) : Prop where
  cell : ∀ {U : Cell} {x : Sig n E (ZMod q)}, Held V U x → Deep p (lift D x) U.support
  ready : ∀ {i h : ℕ} {x}, Derived s i h x → i ≤ p.k → h ≤ 4 * p.k → Ready p D i x

variable {i h : ℕ} {x y : Sig n E (ZMod q)} {U : Cell}

namespace Context

variable (t : Context s D)

include t

theorem permWall : PermWall p D s.ctrl := by
  intro j
  let z := fun a => permEntry (ZMod q) s.ctrl a j
  have hz : Held V p.S z := fun a =>
    s.hctrl.map fun π => if j = π.symm a then 1 else 0
  exact (t.cell hz).mono p.S_lower

theorem wall_off {b : p.Bin} (hx : Held V (U ⊔ s.walls.poly b) x) :
    High p (lift D x) (off b) :=
  (t.cell (hx.mono le_sup_right)).high fun P h => h.2.trans (s.walls.wall b P h.1)

private theorem slope_tight (l : Tangent p p.psi) (hx : Ready p D i x)
    (hw : Held V U x) {S : Set Plane}
    (h : ∀ {P : Plane}, p.eta ≤ P 0 → U.support P ≤ p.B ^ 4 → P ∈ S) :
    l.Tight i (l.rep D i x) S := by
  refine (hx.tighten l ?_).enlarge Set.inter_subset_right
  refine (t.cell hw).high fun P hp => le_of_not_ge fun hs => hp.2 (h ?_ hs)
  exact le_trans (by pulse_bound p) (zone_one hx.pos hp.1)

theorem slope_up (l : Tangent p p.psi) (hx : Ready p D i x) (hw : Held V p.Kup x) :
    l.Tight i (l.rep D i x) (up p) :=
  t.slope_tight l hx hw fun h hs => (p.Kup_slope h hs).le

theorem slope_down (l : Tangent p p.psi) (hx : Ready p D i x) (hU : U = p.Kin ∨ U = p.Kdown)
    (hw : Held V U x) : l.Tight i (l.rep D i x) (down p) := by
  refine t.slope_tight l hx hw ?_
  rcases hU with rfl | rfl
  · exact fun h hs => (p.Kin_slope h hs).le
  · exact fun h hs => (p.Kdown_slope h hs).le

theorem upper (l : Tangent p p.psi) (hx : Ready p D i x) (hw : Held V p.Kup x) :
    l.Tight i (l.rep D i x) {P | 0 ≤ P 1} := by
  refine ((hx.tight l).inter (t.slope_up l hx hw)).enlarge ?_
  rintro P ⟨hz, hs⟩
  have := (le_div_iff₀ (zone_pos hx.pos hz)).mp
    (show 0 ≤ slope P from le_trans (by linarith [p.g_pos]) hs)
  rwa [zero_mul] at this

theorem lower (l : Tangent p p.psi) (hx : Ready p D i x) (hw : Held V p.Kdown x) :
    l.Tight i (l.rep D i x) {P | P 1 < 0} := by
  refine ((hx.tight l).inter (t.slope_down l hx (.inr rfl) hw)).enlarge ?_
  rintro P ⟨hz, hs⟩
  have hn : slope P < 0 := lt_of_le_of_lt hs (by linarith [p.g_pos])
  have := (div_lt_iff₀ (zone_pos hx.pos hz)).mp hn
  rwa [zero_mul] at this

/-- Branch output represents the product. -/
theorem branch (l : Tangent p p.psi) (hik : i + 1 ≤ p.k) (hh : h + 1 ≤ 4 * p.k)
    (hU : U = p.Kin ∨ U = p.Kdown) {g : Branch p n E (ZMod q)}
    (hg : g.Valid V s.walls U x y) (dx : Derived s 1 h x) (dy : Derived s i h y) :
    l.Cong (i + 1) (l.rep D (i + 1) (g.out (i + 1))) (l.rep D 1 x * l.rep D i y) := by
  have hcom : p.Kcom ≤ U := hU.elim (· ▸ p.Kcom_le_Kin) (· ▸ p.Kcom_le_Kdown)
  have rx := t.ready dx (by omega) (by omega)
  have ry := t.ready dy (by omega) (by omega)
  have rb b := t.ready (hg.derived_x hcom dx b) rx.le (by omega)
  have rc c := t.ready (hg.derived_y dy c) ry.le (by omega)
  have rw' b c w (hw : w ∈ retained (i + 1) b c) :=
    t.ready (hg.derived_w hcom dx dy (mem_retained.mp hw)) hik hh
  -- Expand both factors into packet representatives.
  have mx : l.Cong 1 (l.rep D 1 x) (∑ b, l.rep D 1 (g.x b)) :=
    rx.cong (hg.sum_x ▸ Models.sum fun b _ => (rb b).models l)
  have my : l.Cong i (l.rep D i y) (∑ c, l.rep D i (g.y c)) :=
    ry.cong (hg.sum_y ▸ Models.sum fun c _ => (rc c).models l)
  -- Expand the output similarly, and compare at each pair of bins.
  refine ((t.ready (hg.derived_out hcom dx dy) hik hh).cong (Models.sum fun b _ =>
    Models.sum fun c _ => Models.sum fun w hw => (rw' b c w hw).models l)).trans ?_
  have hm := mx.mul my
  simp_rw [add_comm 1 i, Finset.sum_mul, Finset.mul_sum] at hm
  refine (Cong.sum fun b _ => Cong.sum fun c _ => ?_).trans hm.symm
  exact multiply hik (rb b) (rc c)
    (t.wall_off (hg.held_x b)) (t.wall_off (hg.held_y c))
    (t.slope_down l (rb b) hU ((hg.held_x b).mono le_sup_left))
    (t.slope_up l (rc c) ((hg.held_y c).mono le_sup_left))
    (fun _ => mem_retained) (rw' b c)
    (fun w => t.wall_off (hg.held_w b c w)) (hg.sum_w b c)

variable {u a v : Sig n E (ZMod q)} {f : Fork p n E (ZMod q)}

theorem ready_u (hr : Run s u a i v) : Ready p D 1 u :=
  t.ready hr.derived_u p.k_pos (by have := p.k_pos; omega)

theorem ready_v (hr : Run s u a i v) (hik : i ≤ p.k) : Ready p D i v :=
  t.ready hr.derived hik (by omega)

/-- The two branches combine to one multiplication. -/
theorem fork (l : Tangent p p.psi) (hr : Run s u a i v)
    (hf : f.Valid s a v) (hik : i + 1 ≤ p.k) :
    l.Cong (i + 1) (l.rep D (i + 1) (f.raw s.ctrl (i + 1))) (l.rep D 1 u * l.rep D i v) := by
  -- Branch inputs, at height 3i+1.
  have dY : Derived s 1 (3 * i + 1) s.Y := Derived.input.mono (by omega)
  have dinv := hr.derived.perm s.hctrl_inv
  have da := hr.derived_a.mono (show 1 ≤ 3 * i + 1 by omega)
  have dv := hr.derived.mono (Nat.le_succ _)
  have rb := t.ready s.derived_b p.k_pos (by omega)
  have rv := t.ready_v hr (by omega)
  -- First branch, after permutation, represents b times v.
  have df := hf.fst.derived_out p.Kcom_le_Kin dY dinv
  have rp := t.ready (df.perm s.hctrl) hik (by omega)
  have first : l.Cong (i + 1) (l.rep D (i + 1) (scramble s.ctrl (f.fst.out (i + 1))))
      (l.rep D 1 s.b * l.rep D i v) := by
    refine ((t.ready df hik (by omega)).action l rp t.permWall).trans ?_
    refine ((t.branch l hik (by omega) (.inl rfl) hf.fst dY dinv).action t.permWall).trans ?_
    rw [map_mul, add_comm i 1]
    refine ((t.ready dY p.k_pos (by omega)).action l rb t.permWall).symm.mul ?_
    simpa only [act_inv, RingEquiv.apply_symm_apply] using
      (rv.action l (t.ready dinv rv.le (by omega)) t.permWall.inv).action t.permWall
  -- Second branch represents a times v. Combine.
  have rs := t.ready (hf.snd.derived_out p.Kcom_le_Kdown da dv) hik (by omega)
  refine ((t.ready (hr.derived_raw hf) hik (by omega)).cong ((rp.models l).sub (rs.models l))).trans
    ((first.sub (t.branch l hik (by omega) (.inr rfl) hf.snd da dv)).trans ?_)
  rw [← sub_mul, add_comm i 1]
  refine Cong.mul ((t.ready_u hr).cong ?_).symm (rv.tight l).reflCong
  simpa [← hr.initial.add_eq] using (rb.models l).sub ((t.ready da p.k_pos (by omega)).models l)

/-- The gap split of an already upper-localized result preserves it
modulo the ideal: possible shallowness of the difference would have to
be simultaneously upstairs and downstairs. -/
theorem gap {z : Sig n E (ZMod q)}
    (hz : Ready p D i z) (hx : Ready p D i x) (hy : Ready p D i y)
    (sp : Gap p V z x y) (h : l.Tight i (l.rep D i z) {P | 0 ≤ P 1}) :
    l.Cong i (l.rep D i x) (l.rep D i z) := by
  have hc : l.Cong i (l.rep D i y) (l.rep D i z - l.rep D i x) := by
    apply hy.cong
    rw [← show z - x = y by rw [← sp.add_eq, add_sub_cancel_left]]
    exact (hz.models l).sub (hx.models l)
  apply Cong.symm
  refine ⟨h.univ, ?_⟩
  exact ((hc.tight (t.lower l hy sp.held_down)).inter (h.sub (t.upper l hx sp.held_up))).enlarge
    (fun P hp => not_lt_of_ge (show 0 ≤ P 1 from hp.2) hp.1)

theorem step (l : Tangent p p.psi) (hr : Run s u a i v)
    (hf : f.Valid s a v) (hik : i + 1 ≤ p.k)
    (sp : Gap p V (f.raw s.ctrl (i + 1)) x y) :
    l.Cong (i + 1) (l.rep D (i + 1) x) (l.rep D 1 u * l.rep D i v) := by
  have dz := hr.derived_raw hf
  have rz := t.ready dz hik (by omega)
  have rx := t.ready (dz.gap sp) hik (by omega)
  have ry := t.ready (dz.gap_down sp) hik (by omega)
  have hf' := t.fork l hr hf hik
  refine (t.gap rz rx ry sp (hf'.symm.tight ?_)).trans hf'
  rw [add_comm i 1]
  exact (t.upper l (t.ready_u hr) hr.initial.held_up).mul
    (t.upper l (t.ready_v hr (by omega)) hr.held) fun P hp Q hq =>
      show 0 ≤ P 1 + Q 1 from add_nonneg hp hq

theorem run (l : Tangent p p.psi) (hr : Run s u a i v) (hik : i ≤ p.k) :
    l.Cong i (l.rep D i v) ((l.rep D 1 u) ^ i) := by
  induction hr with
  | start sp =>
    rw [pow_one]
    exact ((t.ready_u (.start sp)).tight l).reflCong
  | step prev hf sp ih =>
    refine (t.step l prev hf hik sp).trans ?_
    rw [pow_succ', Nat.add_comm _ 1]
    exact ((t.ready_u prev).tight l).reflCong.mul (ih (by omega))

theorem raw (l : Tangent p p.psi) (hr : Run s u a i v)
    (hf : f.Valid s a v) (hik : i + 1 ≤ p.k) :
    l.Cong (i + 1) (l.rep D (i + 1) (f.raw s.ctrl (i + 1))) ((l.rep D 1 u) ^ (i + 1)) := by
  refine (t.fork l hr hf hik).trans ?_
  rw [pow_succ', Nat.add_comm i 1]
  exact ((t.ready_u hr).tight l).reflCong.mul (t.run l hr (by omega))

/-- **Power in the graded quotient** (t:power, final degree). -/
theorem power (l : Tangent p p.psi) {o : Sig n E (ZMod q)} (ho : Pulse s o) :
    Ready p D p.k o ∧ ∃ u a, Gap p V s.b u a ∧ Ready p D 1 u ∧
      l.Cong p.k (l.rep D p.k o) ((l.rep D 1 u) ^ p.k) := by
  refine ⟨t.ready ho.derived le_rfl (by omega), ?_⟩
  rcases ho with ⟨_, ⟨u, a, _, hr, hf⟩, rfl⟩
  refine ⟨u, a, hr.initial, t.ready_u hr, ?_⟩
  have e := Nat.sub_add_cancel p.k_pos
  simpa only [e] using t.raw l hr hf e.le

end Context

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end

end

/-!
# Frobenius and the boost

The exponent in the power computation is a power of q, so *before*
passing to the quotient we have an exact identity: the power of a
representative plus that of the remainder recovers the genuine
signal. (No Frobenius fixed-point property on general
formal vectors is needed.) We check depth after this rewrite on the
contact set of the tangent, then take the finite maximum.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ} {V : View Plane E} {s : Setup p V n (ZMod q)}

variable {o u a : Sig n E (ZMod q)}

theorem Deep.pow_k {x : Vec D n} {f : Plane → ℝ} (hx : Deep p x f) :
    Deep p (x ^ p.k) (fun P => p.k * f ((p.k : ℝ)⁻¹ • P)) := by
  obtain ⟨j, hj⟩ := p.k_pow
  intro a
  simp only [hj, Pi.pow_apply, Nat.cast_pow]
  exact ((hx a).pow j).mono fun _ => (mul_left_comm ..).le

private theorem high_unit (l : Tangent p p.psi) (hu : Ready p D 1 u) :
    High p ((l.rem D 1 u) ^ p.k) l.contact := by
  refine (hu.rem_high l).pow_k.high fun _ hp => ?_
  rw [cap_on (contact_strip_unit hp)]
  exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast p.k_pos)

private theorem high_lower (l : Tangent p p.psi) (t : Context s D)
    (ha : Held V p.Kdown a) : High p (lift D a) l.contact := by
  refine (t.cell ha).high fun P hp => ?_
  have hz := contact_zone hp
  have h1 := zone_one p.k_pos hz
  refine le_trans ?_ (p.Kdown_lower (zone_pos p.k_pos hz)
    (le_trans (by linarith [p.g_pos]) hp.1.2.1))
  pulse_bound p [h1]

variable [Fact q.Prime]

/-- Frobenius fixes genuine vectors. -/
theorem pow_fix (p : Params q) (D : Depth q E) (u : Sig n E (ZMod q)) :
    (lift D u) ^ p.k = lift D u := by
  obtain ⟨j, hj⟩ := p.k_pow
  rw [← map_pow, hj]
  congr 1
  funext i e
  exact ZMod.pow_card_pow _

private theorem rem_pow :
    (l.rem D 1 u) ^ p.k = lift D u - (l.rep D 1 u) ^ p.k := by
  have hh (x y : Vec D n) : (x - y) ^ p.k = x ^ p.k - y ^ p.k := by
    obtain ⟨j, hj⟩ := p.k_pow
    rw [hj]
    funext i
    simp only [Pi.pow_apply, Pi.sub_apply]
    exact sub_pow_char_pow ..
  rw [rem, hh, pow_fix]

/-- Boost for one tangent, on its contact set. -/
theorem Context.local_boost (t : Context s D) (l : Tangent p p.psi) (ho : Pulse s o) :
    Deep p (lift D (o - s.b)) (l.contact.indicator (goal p)) := by
  obtain ⟨ro, u, a, sp, ru, hc⟩ := t.power l ho
  have h :
      lift D (o - s.b) = (l.rep D p.k o - (l.rep D 1 u) ^ p.k) +
        (l.rem D p.k o - (l.rem D 1 u) ^ p.k - lift D a) := by
    rw [rem_pow, rem, ← sp.add_eq, map_sub, map_add]
    abel
  rw [h]
  apply Deep.add
  · refine (hc.err.sup Deep.bot).mono fun P => ?_
    by_cases hp : P ∈ l.contact
    · rw [Set.indicator_of_mem hp, ask_off (Set.notMem_empty _)]
      exact le_max_of_le_left (goal_bound hp)
    · rw [Set.indicator_of_notMem hp]
      exact le_max_right _ _
  · have hout : High p (l.rem D p.k o) l.contact :=
      (ro.rem_high l).restrict (contact_zone.trans zone_strip)
    refine ((hout.sub (high_unit l ru)).sub (high_lower l t sp.held_down)).mono fun P => ?_
    by_cases hp : P ∈ l.contact
    · rw [Set.indicator_of_mem hp, cap_on hp]
      exact goal_small hp
    · rw [Set.indicator_of_notMem hp]
      exact cap_nonneg

theorem Context.boost (t : Context s D) (ho : Pulse s o) (j : Fin n) :
    D.Has (D.ι ((o - s.b) j)) p.boostDep := by
  obtain ⟨S, hS⟩ := cover p
  refine Depth.cover_finset (fun l (_ : l ∈ S) => t.local_boost l ho j) fun P h => ?_
  have hp : P ∈ p.boostRegion := by
    by_contra hn
    rw [Params.boostDep, Set.indicator_of_notMem hn] at h
    exact lt_irrefl _ h
  obtain ⟨l, hl, hm⟩ := hS P hp
  refine ⟨l, hl, ?_⟩
  rw [Params.boostDep, Set.indicator_of_mem hp, Set.indicator_of_mem hm]
  simp only [goal, mul_assoc, le_refl]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
