module

public import OAI.NumberTheory.Beal.Spectral
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import OAI.NumberTheory.Transcendence.Arith.Place.Padic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import OAI.NumberTheory.Beal.Band
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import OAI.NumberTheory.Transcendence.Arith.Place.Value
public import OAI.NumberTheory.Beal.Packet.Laws
public import OAI.NumberTheory.Beal.Angle
public import OAI.NumberTheory.Beal.Packet
public import OAI.NumberTheory.Beal.JetBounds.JetLaws
public import OAI.NumberTheory.Beal.ProbeCalculus.Residue
public import OAI.NumberTheory.Beal.Asymptotic
public import OAI.NumberTheory.Beal.Cone.Sector
public import OAI.NumberTheory.Beal.Cut
public import OAI.NumberTheory.Beal.ProbeCalculus.Definitions
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws
public import OAI.NumberTheory.Beal.Residue
public import OAI.NumberTheory.Beal.ScaledModel
public import OAI.NumberTheory.Beal.ScaledModel.Series
public import OAI.NumberTheory.Beal.SectorTap.Definitions
public import OAI.NumberTheory.Transcendence.Tensor.Price
public import OAI.NumberTheory.Beal.WindowPrice.Read
public import OAI.NumberTheory.Beal.Profile.Rules
import OAI.NumberTheory.Beal.Packet.Sees
import OAI.NumberTheory.Beal.WindowPrice.Local
import OAI.NumberTheory.Beal.Calibration.TaperCollect
public import OAI.NumberTheory.Beal.Calibration.Move
public import OAI.NumberTheory.Beal.Calibration.State
public import OAI.NumberTheory.Beal.Calibration.StateIdentities
public import OAI.NumberTheory.Beal.Cone.Environment
public import OAI.NumberTheory.Beal.ProbeCalculus.Series
public import OAI.NumberTheory.Beal.Profile.Band
public import OAI.NumberTheory.Beal.Profile.Radial
import OAI.NumberTheory.Beal.ScaledModel.ProfileClosure
public import OAI.NumberTheory.Beal.ScaledModel.ProfileRealization
import OAI.NumberTheory.Beal.WindowPrice.Sees
public import OAI.NumberTheory.Beal.WindowPrice.Test
public import Mathlib.Data.Multiset.Fintype
public import OAI.NumberTheory.Beal.Calibration.Primed
public import OAI.NumberTheory.Beal.SectorTap.Basic
import OAI.NumberTheory.Beal.ProbeCalculus.ResidueBound
import OAI.NumberTheory.Beal.Calibration.PrimedEval
import OAI.NumberTheory.Beal.WindowPrice.Standard
public import OAI.NumberTheory.Beal.Calibration.StateBounds
public import OAI.NumberTheory.Beal.WindowPrice.TestPrice

section
-- merged from OAI.NumberTheory.Beal.Calibration.TaperAuxPlace

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration.Taper

open NumberField Filter OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]

theorem radical_of_unramified {p : ℕ} (hp : p.Prime)
    (hu : ¬(p : ℤ) ∣ discr K) : IsRadical (p : 𝓞 K) := by
  have hun := (not_dvd_discr_iff_isUnramifiedIn K (𝓞 K)
    (Nat.prime_iff_prime_int.mp hp)).mp hu
  intro n x h
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  suffices ht : IsIntegral ℤ ((x : K) / p) by
    exact ⟨⟨_,ht⟩, RingOfIntegers.ext (by exact (mul_div_cancel₀ _ hp0).symm)⟩
  rw [FinPlace.isIntegral_iff]
  intro w
  rw [map_div₀, div_le_one (w.abv.pos hp0)]
  by_cases hw : w.resPrime.val = p
  · subst p
    have he : w.e = 1 := hun.ramificationIdx_eq_one ⟨w.under_int.symm⟩
    have hs : w.step = w.resPrime.val := by simpa only [he, pow_one] using w.step_pow_e
    have hx : x ∈ w.asIdeal := by
      apply Ideal.IsPrime.mem_of_pow_mem inferInstance n
      obtain ⟨y, hy⟩ := h
      rw [hy]
      exact Ideal.mul_mem_right _ _ w.resPrime_mem
    rw [w.abv_resPrime]
    simpa [hs] using (w.mem_pow_iff x 1).mp (by simpa)
  · have : w.abv p = 1 := by
      simpa using (w.abv_eq_one_iff (p : 𝓞 K)).mpr (by rwa [w.prime_mem_iff p hp])
    rw [this]
    exact w.abv_le_one x

structure Aux (s : Input K) (v : FinPlace K) (y : Fin 2) : Prop where
  unram : v.abv (discr K) = 1
  simple : s.band.hi ≤ v.resPrime.val * s.band.lo
  large : s.band.hi ≤ Real.log v.resPrime.val
  unit : v.abv (s.x y) = 1

theorem Aux.radical {s : Input K} {v : FinPlace K} {y : Fin 2} (h : Aux s v y) :
    IsRadical (v.resPrime.val : 𝓞 K) := by
  apply radical_of_unramified v.resPrime.property
  rw [← v.intCast_mem, ← v.abv_eq_one_iff]
  simpa using h.unram

theorem Aux.unit_slot {s : Input K} {v : FinPlace K} {y : Fin 2} (h : Aux s v y)
    (τ : Gal(K/ℚ)) : v.abv (τ⁻¹ ((s.L (s.slot τ) y) : K)) = 1 := by
  rw [s.slot_eq]
  simpa using h.unit

theorem exists_aux (s : Input K) : ∃ v y, Aux s v y := by
  obtain ⟨y,hy⟩ : ∃ y, s.x y ≠ 0 := by
    by_contra! h; exact s.x_ne_zero (funext h)
  -- Choose one place for each rational prime.
  have ex (p : Nat.Primes) : ∃ v : FinPlace K, v.resPrime.val = p.val := by
    have : Fact p.val.Prime := ⟨p.property⟩
    exact ⟨_,(Classical.ofNonempty : PPlace K p.val).property⟩
  choose v hv using ex
  have inj : Function.Injective v := fun p q e => Subtype.ext (by rw [← hv p, ← hv q, e])
  have good (x : K) (hx : x ≠ 0) : ∀ᶠ p in cofinite, (v p).abv x = 1 :=
    inj.tendsto_cofinite.eventually (Place.eventually_iff_fin.mp (Place.eventually_one hx))
  have large : Tendsto (fun p : Nat.Primes => (p.val : ℝ)) cofinite atTop :=
    tendsto_natCast_atTop_atTop.comp (by
      rw [← Nat.cofinite_eq_atTop]
      exact Subtype.val_injective.tendsto_cofinite)
  have discr_ne : (discr K : K) ≠ 0 := Int.cast_ne_zero.mpr (discr_ne_zero K)
  have x_ne : (s.x y : K) ≠ 0 := by exact_mod_cast hy
  suffices h : ∀ᶠ p in cofinite, Aux s (v p) y by
    obtain ⟨p,hp⟩ := h.exists
    exact ⟨_,_,hp⟩
  filter_upwards [good _ discr_ne, good _ x_ne,
    large.eventually (eventually_ge_atTop (s.band.hi / s.band.lo)),
    (Real.tendsto_log_atTop.comp large).eventually (eventually_ge_atTop s.band.hi)]
    with p hu hx hp he
  exact ⟨hu, by rw [hv]; exact (div_le_iff₀ s.band.pos).mp hp, by rw [hv]; exact he, hx⟩

end OAI.NumberTheory.Beal.Calibration.Taper
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Calibration.TaperRamp

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Calibration.Taper

variable {q : ℕ}

/-- Depth to try to reach for a leaf. -/
def ramp (H : ℝ) (i : Fin q) : ℝ := H - H / q * i.val

/-- Depth received in output first jet. -/
def top₁ (a : Angle) (H : ℝ) (i : Fin q) : ℝ :=
  (1-a.η) / 2 * (H + ramp H i)

/-- Depth received in output second jet. -/
def top₂ (a : Angle) (H : ℝ) (i : Fin q) : ℝ :=
  (1-a.η) / 2 * ramp H i

/-- Two-leaf charge at batch index i. -/
def charge (a : Angle) (D : Band) (e H M : ℝ) (i : Fin q) : ℝ :=
  e * 2 * (a.leaf D).len * max (ramp H i - M) 0

/-- Two-jet rebate at index i (conservatively: subtract both layer capacities
through depth d, even if reporting a negative rebate). -/
def rebate (a : Angle) (D : Band) (e H d : ℝ) (i : Fin q) : ℝ :=
  e * D.len * (top₁ a H i + top₂ a H i - 2 * d)

/-- Error bound for taper account. -/
def waste (a : Angle) (D : Band) (e H M : ℝ) (q : ℕ) : ℝ :=
  e * (D.len * (H / q / 2 + M^2 / H + 2 * a.η * H) + 6 * a.η * H)

variable {H : ℝ}

theorem ramp_nonneg (h : 0 < H) (i : Fin q) : 0 ≤ ramp H i := by
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (Fin.pos i)
  rw [ramp, sub_nonneg]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr i.isLt.le)
    (div_pos h hq).le).trans_eq (div_mul_cancel₀ H hq.ne')

theorem ramp_le (h : 0 < H) (i : Fin q) : ramp H i ≤ H := sub_le_self _ (by positivity)

theorem tops (a : Angle) (h : 0 < H) (i : Fin q) :
    0 ≤ top₂ a H i ∧ top₂ a H i ≤ top₁ a H i ∧ top₁ a H i ≤ H := by
  have hl := ramp_nonneg h i
  have hm : 0 ≤ 1 - a.η := by linarith [a.small]
  unfold top₁ top₂
  refine ⟨by positivity, mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h.le)
    (by positivity), ?_⟩
  linear_combination (ramp_le h i) / 2 + (H + ramp H i) * a.pos.le / 2

variable {i j k : Fin q}

theorem tops_feed (a : Angle) (h : 0 < H) (hk : i.val + j.val = k.val) :
    top₁ a H k ≤ (1-a.η) / 2 * (ramp H i + ramp H j) ∧
    top₂ a H k ≤ (1-a.η) / 2 * min (ramp H i) (ramp H j) := by
  have eq : ramp H i + ramp H j = H + ramp H k := by
    simp only [ramp, ← hk, Nat.cast_add]
    ring
  rw [top₁, eq]
  exact ⟨le_rfl, mul_le_mul_of_nonneg_left
    (le_min (by linarith [ramp_le h j]) (by linarith [ramp_le h i])) (by linarith [a.small])⟩

theorem tops_wrap (a : Angle) (hk : i.val + j.val = k.val + q) :
    top₂ a H k ≤ (1-a.η) / 2 * (ramp H i + ramp H j) := by
  have pq : 0 < (q : ℝ) := Nat.cast_pos.mpr (Fin.pos i)
  have eq : ramp H i + ramp H j = ramp H k := by
    have hk' : (i.val : ℝ) + j.val = (k.val : ℝ) + q := by exact_mod_cast hk
    unfold ramp
    linear_combination -(H / q) * hk' - div_mul_cancel₀ H pq.ne'
  rw [top₂, eq]

private def quad (H M z : ℝ) : ℝ :=
  z * (H-z) / 2 + max (M-z) 0 ^ 2

private theorem quad_step (M z : ℝ) {u : ℝ} (hu : 0 < u) :
    z - H / 2 + 2 * max (M-z) 0 ≤
      u/2 + (quad H M (z-u) - quad H M z) / u := by
  rw [← sub_le_iff_le_add', le_div_iff₀ hu]
  unfold quad
  rcases le_total (M-z) 0 with hx|hx
  · rw [max_eq_right hx]
    linear_combination sq_nonneg (max (M-(z-u)) 0)
  · rw [max_eq_left hx, max_eq_left (by linarith)]
    linear_combination sq_nonneg u

private theorem ramp_sum (h : 0 < H) (hq : 0 < q) {M : ℝ} (hM : 0 ≤ M) :
    ∑ i : Fin q, (ramp H i - H / 2 + 2 * max (M - ramp H i) 0) ≤
      q * (H / q / 2 + M^2 / H) := by
  let u := H / q
  let f (k : ℕ) := quad H M (H - u * k)
  have hu : 0 < u := by unfold u; positivity
  have hends : f q - f 0 ≤ M^2 := by
    have huq : u * q = H := div_mul_cancel₀ _ (by positivity)
    simp only [f, huq, sub_self, Nat.cast_zero, mul_zero, sub_zero, quad, zero_mul,
      zero_div, zero_add, max_eq_left hM]
    exact sub_le_self _ (sq_nonneg _)
  calc
    _ ≤ ∑ i : Fin q, (u/2 + (f (i.val + 1) - f i.val) / u) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hstep : f (i.val + 1) = quad H M (ramp H i - u) := by
        rw [show ramp H i = H - u * i.val from rfl, sub_sub]
        simp only [f, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      rw [hstep]
      exact quad_step M (ramp H i) hu
    _ = q * (u/2) + (f q - f 0) / u := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun k => f (k+1) - f k),
        Finset.sum_range_sub]
    _ ≤ q * (u/2) + M^2 / u := by gcongr
    _ = _ := by unfold u; rw [div_div_eq_mul_div]; ring

/-- Accounting for one packet index, all slots and all batch coordinates. -/
theorem ramp_account (a : Angle) (D : Band) (h : 0 < H) (hq : 0 < q) {M e : ℝ}
    (hM : 0 ≤ M) (he : 0 ≤ e) (d : ℝ) :
    ∑ i : Fin q, (charge a D e H M i - rebate a D e H d i) ≤
      q * (waste a D e H M q - 2 * e * D.len * (M - d)) := by
  have hη := a.pos
  have hD := D.len_pos
  let C := e * (D.len * (2 * a.η * H) + 6 * a.η * H) - 2 * e * D.len * (M-d)
  calc
    _ ≤ ∑ i : Fin q, (e * D.len * (ramp H i - H/2 + 2 * max (M-ramp H i) 0) + C) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have ht : max (ramp H i - M) 0 = ramp H i - M + max (M-ramp H i) 0 := by
        rw [add_max, sub_add_sub_cancel, sub_self, add_zero, max_comm]
      have hu : max (ramp H i - M) 0 ≤ H :=
        max_le ((sub_le_self _ hM).trans (ramp_le h i)) h.le
      have hv : 0 ≤ max (ramp H i - M) 0 := le_max_right ..
      have hr : top₁ a H i + top₂ a H i ≥ ramp H i + H/2 - 2 * a.η * H := by
        unfold top₁ top₂
        linear_combination a.η * (ramp_le h i) + a.η * h.le / 2
      unfold charge rebate C
      linear_combination
        (2 * e * max (ramp H i - M) 0) * (a.leaf_len_le D)
        + (2 * e * D.len) * ht + (6 * e * a.η) * hu + (e * D.len) * hr
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      unfold C waste
      linear_combination (e * D.len) * (ramp_sum h hq hM)

end OAI.NumberTheory.Beal.Calibration.Taper
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Calibration.TaperCrop

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration.Taper

open NumberField Filter OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]

open ProbeCalculus Cone

variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
  {q : ℕ} {a : Angle} {D : Band} {H : ℝ} {N : ℕ} [NeZero N]
  (J : L.TaperPack a D H N)

/-- The taper jet in slot τ at batch coordinate i. -/
def piece (i : Fin q) (τ : Gal(K/ℚ)) := J.jet τ (top₁ a H i) (top₂ a H i)

/-- Combine all slots and add floor d. -/
def crop (i : Fin q) (d : ℝ) :=
  (Finset.univ.sup' Finset.univ_nonempty (piece J i)) ⊔ Probe.tap (up d)

theorem piece_stable (h : 0 < H) (i : Fin q) (τ : Gal(K/ℚ)) :
    (piece J i τ).ScalarStable := by
  obtain ⟨h₁,h₂,h₃⟩ := tops a h i
  exact fun c => J.stable τ c h₁ h₂ h₃

theorem piece_le (h : 0 < H) (i : Fin q) (τ : Gal(K/ℚ)) :
    piece J i τ ≤ Probe.tap (up H) := by
  obtain ⟨h₁,h₂,h₃⟩ := tops a h i
  exact (J.ceil τ h₁ h₂ h₃).trans (Probe.tap_mono (by simp [h₃]))

variable {d : ℝ}

theorem crop_ge (i : Fin q) (d : ℝ) : Probe.tap (up d) ≤ crop J i d := le_sup_right

theorem crop_le (h : 0 < H) (i : Fin q) (hd : d ≤ H) :
    crop J i d ≤ Probe.tap (up H) :=
  sup_le ((Finset.sup'_le_iff _ _).mpr fun τ _ => piece_le J h i τ)
    (Probe.tap_mono (by simp [hd]))

theorem rebate_le [IsGalois ℚ K] (h : 0 < H) (i : Fin q) (hd : 0 ≤ d) :
    Asymptotic.const L.U (a.ω * rebate a D (Module.finrank ℚ K) H d i) ≤
      (crop J i d).cap (up d) := by
  change _ ≤ (Finset.univ.sup' Finset.univ_nonempty (piece J i)).defect (Probe.tap (up d))
  unfold piece
  rw [J.joint _ (fun _ => top₁ a H i) (fun _ => top₂ a H i) (fun _ _ => tops a h i) hd]
  rw [Asymptotic.const_le, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank, nsmul_eq_mul, rebate,
    show top₁ a H i + top₂ a H i - 2 * d = (top₁ a H i - d) + (top₂ a H i - d) by ring,
    mul_comm (Module.finrank ℚ K : ℝ) D.len, mul_assoc D.len, ← mul_assoc a.ω]
  have hω := a.omega_pos
  have hD := D.len_pos
  gcongr <;> exact le_max_left ..

variable {x : W.Val (fun _ => 𝓞 K)}

theorem has_piece_of_unit (h : 0 < H) (i : Fin q) (τ : Gal(K/ℚ)) (c : 𝓞 K)
    (hc : v.abv (τ⁻¹ (c:K)) = 1) (hx : W.HasTapMod a.cut d 0 x)
    (hx' : W.HasResidue ((piece J i τ).focus a.all 0) (c • x)) :
    W.HasResidue ((piece J i τ).focus a.all 0) x := by
  obtain ⟨h₁,h₂,h₃⟩ := tops a h i
  unfold piece World.HasResidue at *
  rw [← J.unit τ c hc h₁ h₂ h₃, ← Probe.pull_focus _ _ _ a.mid_le, World.has_pull]
  refine ⟨World.has_tap.mpr ⟨hx.typed.map _, hx.floor.map _⟩, ?_⟩
  simpa only [Pi.smul_apply, smul_eq_mul, map_mul] using! hx'

theorem has_crop (i : Fin q) (hx : W.HasTapMod a.cut d 0 x)
    (hx' : ∀ τ, W.HasResidue ((piece J i τ).focus a.all 0) x) :
    W.HasResidue ((crop J i d).focus a.all 0) x := by
  rw [World.HasResidue, crop, Probe.focus_sup _ _ _ a.mid_le,
    Finset.apply_sup'_eq_sup'_comp _ (fun P => Probe.focus P a.all 0)
      (fun P Q => Probe.focus_sup P Q 0 a.mid_le),
    World.has_sup, World.has_sup']
  exact ⟨fun τ _ => hx' τ, hx.hasResidue_exact le_rfl⟩

end OAI.NumberTheory.Beal.Calibration.Taper
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Calibration.TaperReadings

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration.Taper

open NumberField Filter OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]

open ProbeCalculus Cone WindowPrice
open scoped BigOperators

variable {s : Input K} {q : ℕ} {A : Type} [Fintype A]
  (S : State s q A)
  {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

open scoped Matrix

/-- Packet carrying slot τ at index x. -/
def packet (s : Input K) (x : A) (τ : Gal(K/ℚ)) : A × Letter s.m :=
  (x, .inl (.inl (s.slot τ)))

/-- Signal after transformation at the gate input. -/
def signal (j : A × Fin q) (τ : Gal(K/ℚ)) (b : Bool) (z : S.P.Assign) : 𝓞 K :=
  let i := packet s j.1 τ
  (S.P.stage.M *ᵥ ((S.P.leaf i).sig (z i b))) j.2

def tintWin (j : A × Fin q) (τ : Gal(K/ℚ)) (b : Bool) : Win K S.P.env :=
  Win.marker (S.P.angle.side b) (fun z => τ⁻¹ • signal S j τ b z)
    ((S.P.typed_proj (packet s j.1 τ) b).post
      (fun x => τ⁻¹ • (S.P.stage.M *ᵥ ((S.P.leaf _).sig x)) j.2))

/-- Read all transformed leaves through the ramp. -/
def tint (H : ℝ) : Read L.series (fun _ => S.P.env) :=
  Finset.univ.sup fun j => Finset.univ.sup fun τ => Finset.univ.sup fun b =>
    (tintWin S j τ b).read L (S.P.angle.leaf S.band) (ramp H j.2) 0

variable {L} {W : World L.series} {z : W.Val (fun _ => S.P.Assign)}

theorem realizesProfile_signal {H : ℝ} (ht : W.Sees (tint S L H) z)
    (j : A × Fin q) (τ : Gal(K/ℚ)) (b : Bool) :
    L.RealizesProfile W (.full (S.P.angle.side b))
      ((S.P.angle.leaf S.band).up 0 (ramp H j.2))
      (fun i w => τ⁻¹ • signal S j τ b (z i w)) := by
  simp only [tint, World.sees_finset_sup, Win.sees_read, Band.lid_zero, Finset.mem_univ,
    forall_true_left] at ht
  exact (((ht.2 j).2 τ).2 b).2

variable (L) [L.WindowLaws]

/-- The transformed readings at the original height cost nothing extra. -/
private theorem low_le (j : A × Fin q) (τ : Gal(K/ℚ)) (b : Bool) :
    (tintWin S j τ b).read L (S.P.angle.leaf S.band) S.top 0 ≤ S.newMarks.read L := by
  refine Read.le_iff.mpr fun W z hz => ?_
  rw [Win.sees_read, Band.lid_zero]
  refine ⟨hz.assigns, ?_⟩
  simp only [S.newMarks_eq_sum, Test.read_sum, World.sees_finset_sup,
    Packet.sees_marker, Finset.mem_univ, forall_true_left] at hz
  let x (k : Fin q) (i w) := τ⁻¹ • S.P.sig (packet s j.1 τ) b k (z i w)
  let D := S.P.angle.leaf S.band
  let c := Cut.full (S.P.angle.side b)
  have hx (k) : L.RealizesProfile W c (D.up 0 S.top) (x k) := ((hz.2 j.1).2 τ).2 b k
  have hs : L.RealizesProfile W c (D.up 0 S.top) (∑ k, (τ⁻¹ • S.P.stage.M j.2 k) • x k) :=
    .sum fun k _ => (hx k).smul (D.window_up ..).toRadial _
  refine hs.congr (.of_forall fun i => funext fun w => ?_)
  change _ = τ⁻¹ • signal S j τ b (z i w)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, signal, Matrix.mulVec,
    dotProduct, Finset.smul_sum, smul_mul']
  rfl

/-- Leaf charge to upgrade from today's markers. -/
theorem tint_ub [IsGalois ℚ K] (H : ℝ) :
    (tint S L H).UB (S.newMarks.read L)
      (Asymptotic.const L.U (∑ j : A × Fin q,
        S.P.angle.ω * charge S.P.angle S.band (Module.finrank ℚ K) H S.top j.2)) := by
  refine collect fun j => ?_
  rw [show S.P.angle.ω * charge S.P.angle S.band (Module.finrank ℚ K) H S.top j.2 =
      Fintype.card Gal(K/ℚ) * (Fintype.card Bool *
        (S.P.angle.ω * (S.P.angle.leaf S.band).len * max (ramp H j.2 - S.top) 0)) by
    rw [charge, Fintype.card_bool, ← IsGalois.card_aut_eq_finrank,
      Nat.card_eq_fintype_card]
    norm_num; ring]
  refine collect_const fun τ => collect_const fun b => ?_
  rw [show S.P.angle.ω = (tintWin S j τ b).cut.J.mass from (S.P.angle.mass_side b).symm]
  refine ((tintWin _ _ _ _).read_ub_top L (le_max_right ..) ?_).mono le_rfl
    (low_le S L j τ b)
  intro r _
  simpa only [zero_div, add_zero] using
    sub_le_iff_le_add'.mp (le_max_left (ramp H j.2 - S.top) 0)

end OAI.NumberTheory.Beal.Calibration.Taper
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Calibration.TaperHarvest

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration.Taper

open NumberField Filter OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]

open ProbeCalculus Cone WindowPrice
open scoped BigOperators

variable {s : Input K} {q : ℕ} {A : Type} [Fintype A]
  (S : State s q A)
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {H : ℝ} {N : ℕ} [NeZero N]
  (J : L.TaperPack S.P.angle S.band H N)

variable {W : World L.series} {z : W.Val (fun _ => S.P.Assign)}
variable (h : 0 < H) (hδ : (v.resPrime.val : 𝓞 K) ∣ S.P.stage.δ)
  (ht : W.Sees (tint S L H) z)
include h hδ ht

theorem out (x : A) (k : Fin q) (τ : Gal(K/ℚ)) :
    W.HasResidue ((piece J k τ).focus S.P.angle.all 0)
      (fun n w => S.P.out (packet s x τ) k (z n w)) := by
  obtain ⟨ha,hb,hc⟩ := tops S.P.angle h k
  let sig (i b n w) := signal S (x,i) τ b (z n w)
  have leaf (i : Fin q) (b : Bool) := realizesProfile_signal S ht (x,i) τ b
  unfold Packet.out Stage.gate Stage.mul
  apply World.hasResidue_pointwise_sum
  intro i _
  apply World.hasResidue_pointwise_sum
  intro j _
  split_ifs with he he'
  · have hh := J.supply τ 1 (x := sig i false) (y := sig j true)
      (leaf i false) (leaf j true) ha hb hc (ramp_nonneg h i) (ramp_nonneg h j)
      (.inl (tops_feed S.P.angle h he))
    simp only [one_mul] at hh
    exact hh
  · exact J.supply τ S.P.stage.δ (x := sig i false) (y := sig j true)
      (leaf i false) (leaf j true) ha hb hc (ramp_nonneg h i) (ramp_nonneg h j)
      (.inr ⟨hδ,tops_wrap S.P.angle he'⟩)
  · exact World.hasResidue_zero

theorem primed (j : A × Fin q) (τ : Gal(K/ℚ)) :
    W.HasResidue ((piece J j.2 τ).focus S.P.angle.all 0)
      (fun n w => S.X j (z n w) (.inl (s.slot τ))) := by
  have hp := (piece_stable J h j.2 τ).focus S.P.angle.mid_le
  unfold State.X State.primed
  apply World.hasResidue_pointwise_sum
  intro x _
  exact (out S J h hδ ht x j.2 τ).smul hp (S.B j.1 x)

/-- The reserve row to fill in last. -/
def endpoint (s : Input K) (y : Fin 2) : Letter s.m := .inl (.inr y)

variable {U t : ℝ}

omit [NeZero N] h hδ ht in
/-- Rearrange the cipher row to isolate the endpoint coefficient. -/
private theorem cipher_gap (j : A × Fin q) (y : Fin 2)
    (reserve : ∀ i, i ≠ endpoint s y →
      W.HasTapMod S.P.angle.cut H N
        (fun n w => S.resp (.pure s U t) j (z n w) i))
    (k : XCoord s.m) :
    W.HasTapMod S.P.angle.cut H N (fun n w =>
      S.X j (z n w) (.inl k) - s.L k y * S.X j (z n w) (.inr y)) := by
  have ck := reserve (.inl (.inl k)) (by simp [endpoint])
  simp only [S.resp_pure, Sum.elim_inl, cipherVal, smul_eq_mul] at ck
  have rest : W.HasTapMod S.P.angle.cut H N (fun n w =>
      ∑ l ∈ Finset.univ.erase y, s.L k l * S.X j (z n w) (.inr l)) := by
    apply World.hasTapMod_pointwise_sum
    intro l hl
    have rl := reserve (.inl (.inr l)) (by simpa [endpoint] using Finset.mem_erase.mp hl |>.1)
    simp only [S.resp_pure, Sum.elim_inl, Sum.elim_inr] at rl
    exact rl.mul_left (s.L k l)
  refine (ck.add rest).congr (.of_forall fun n => funext fun w => ?_)
  simp only [Pi.add_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y), ← sub_sub, sub_add_cancel]

/-- The endpoint response gets all taper jets. -/
theorem harvest (j : A × Fin q) {y : Fin 2} (hv : Aux s v y) {d : ℝ}
    (floor : W.HasTapMod S.P.angle.cut d 0
      (fun n w => S.resp (.pure s U t) j (z n w) (endpoint s y)))
    (reserve : ∀ i, i ≠ endpoint s y →
      W.HasTapMod S.P.angle.cut H N (fun n w => S.resp (.pure s U t) j (z n w) i)) :
    W.HasResidue ((crop J j.2 d).focus S.P.angle.all 0)
      (fun n w => S.resp (.pure s U t) j (z n w) (endpoint s y)) := by
  simp only [S.resp_pure, endpoint, Sum.elim_inl, Sum.elim_inr] at floor ⊢
  refine has_crop J _ floor fun τ => ?_
  refine has_piece_of_unit J h j.2 τ _ (hv.unit_slot τ) floor ?_
  let x (i : Coord s.m) (n w) := S.X j (z n w) i
  have hx : W.HasResidue ((piece J j.2 τ).focus S.P.angle.all 0)
      (x (.inl (s.slot τ)) - s.L (s.slot τ) y • x (.inr y)) :=
    (cipher_gap S j y reserve (s.slot τ)).hasResidue dvd_rfl (piece_le J h _ _)
  have hp : W.HasResidue ((piece J j.2 τ).focus S.P.angle.all 0) (x (.inl (s.slot τ))) :=
    primed S J h hδ ht j τ
  have hsub := hp.sub hx
  rw [sub_sub_cancel] at hsub
  exact hsub

end OAI.NumberTheory.Beal.Calibration.Taper
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Calibration.TaperReserve

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration.Taper

open NumberField Filter OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]

open ProbeCalculus Cone WindowPrice
open scoped BigOperators

variable {s : Input K} {q : ℕ} {A : Type} [Fintype A]
  (S : State s q A)
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {H : ℝ} {N : ℕ} [NeZero N]
  (J : L.TaperPack S.P.angle S.band H N)

private theorem read_ask {m : ℕ} {f : S.P.Assign → 𝓞 K} :
    (S.ask f H m).read L = Read.tapMod S.P.angle.cut H m f := by
  rw [State.ask, Test.read_tap]
  rfl

variable {y : Fin 2} {U t : ℝ}
include J

/-- After the move taps and taper requests, buying the reserve costs at
most nominal capacity minus the rebate. -/
theorem reserve_ub [IsGalois ℚ K]
    (h : 0 < H) (hv : Aux s v y) (hδ : (v.resPrime.val : 𝓞 K) ∣ S.P.stage.δ)
    (hd : ∀ x i, S.d x + (Act.pure s U t).h i ∈ Set.Icc 0 H) :
    let a := Act.pure s U t
    ((S.reserve a N H).read L).UB ((S.taps a).read L ⊔ tint S L H)
      (Asymptotic.const L.U (S.denom * S.resCost a N H -
        ∑ j : A × Fin q, S.P.angle.ω *
          rebate S.P.angle S.band (Module.finrank ℚ K) H (S.d j.1 + t) j.2)) := by
  intro a
  rw [S.reserve_eq, S.denom_mul_resCost, ← Finset.sum_sub_distrib]
  simp only [Test.read_sum]
  refine collect fun j => ?_
  let f (i) (z) := S.resp a j z i
  let c := S.P.angle.cut
  have cm : S.P.angle.ω = c.J.mass := S.P.angle.mass_mid.symm
  have ft (i) : S.P.env.Typed c.I (f i) := S.P.typed _
  let d i := S.d j.1 + a.h i
  have free (i) : Read.tapMod c (d i) N (f i) ≤ (S.taps a).read L ⊔ tint S L H := by
    refine le_sup_of_le_left (Read.le_iff.mpr fun W z hz => ?_)
    exact World.sees_tapMod_of (ft i) hz.assigns
      (((State.sees_taps.mp hz).2 j i).dvd (dvd_zero _))
  have dh (i) : d i ≤ H := (hd _ _).2
  let k := endpoint s y
  refine last_rebate k ?_ ?_
  · intro i
    rw [read_ask, cm, ← mul_assoc]
    exact (Read.tapMod_grow (ft i) (dh i) (NeZero.ne N)).mono le_rfl (free i)
  intro R hR hothers
  let Q := crop J j.2 (d k)
  have qfree : (Q.focus c.I 0).read (fun _ z => modO N (f k z)) ≤ R := by
    refine Read.le_iff.mpr fun W z hz => ?_
    rw [World.sees_read (by exact .of_forall fun _ => (ft k).post (modO N))]
    refine ⟨hz.assigns, ?_⟩
    obtain ⟨ht,hr⟩ := World.sees_sup.mp (hz.mono hR)
    exact harvest S J h hδ hr j hv ((State.sees_taps.mp ht).2 j k)
      (fun i hi => (State.sees_ask.mp (hz.mono (hothers i hi))).2)
  rw [read_ask, map_sub]
  refine ((Read.tapMod_upgrade_probe (Q := Q) (ft k) (dh k) (NeZero.ne N) dvd_rfl
    (crop_ge J _ _) (crop_le J h _ (dh k))).mono le_rfl
      (sup_le ((free k).trans hR) qfree)).weaken (sub_le_sub ?_ ?_)
  · rw [cm, mul_assoc]
  · exact rebate_le J h _ (hd j.1 k).1

end OAI.NumberTheory.Beal.Calibration.Taper
end
end

end

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration.Taper

open NumberField Filter OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]

open ProbeCalculus Cone WindowPrice
open scoped BigOperators

variable {s : Input K} {q : ℕ} {A : Type} [Fintype A]
  (S : State s q A)
  {v : FinPlace K}
  {H : ℝ}

/-- Total normalized rebate minus charge, conservatively. -/
def gain (H t : ℝ) : ℝ :=
  2 * Module.finrank ℚ K * s.band.len * (S.top - (𝔼 x, S.d x) - t) -
    waste S.P.angle s.band (Module.finrank ℚ K) H S.top q

variable [Nonempty A]

private theorem total (h : 0 < H) (hq : 0 < q) (hm : 0 ≤ S.top) (t : ℝ) :
    (∑ j : A × Fin q, S.P.angle.ω *
      charge S.P.angle S.band (Module.finrank ℚ K) H S.top j.2) -
    (∑ j : A × Fin q, S.P.angle.ω *
      rebate S.P.angle S.band (Module.finrank ℚ K) H (S.d j.1 + t) j.2)
    ≤ S.denom * (- gain S H t) := by
  let e : ℝ := Module.finrank ℚ K
  have eq : - gain S H t = 𝔼 x,
      (waste S.P.angle S.band e H S.top q - 2 * e * S.band.len * (S.top - (S.d x + t))) := by
    rw [gain, Finset.expect_sub_distrib, ← Finset.mul_expect, Finset.expect_sub_distrib,
      Finset.expect_add_distrib]
    simp only [waste, State.band, Band.len_scale, e, Finset.expect_const Finset.univ_nonempty]
    rw [neg_sub, sub_sub]
  rw [eq, ← S.sum_eq_denom, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun x _ => ?_
  simp only [← mul_sub, ← Finset.mul_sum]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (ramp_account S.P.angle S.band h hq hm (Nat.cast_nonneg _) (S.d x + t))
    S.P.angle.omega_pos.le

variable [IsGalois ℚ K] [JetAPI K] {y : Fin 2} {U t : ℝ}

omit [Fintype A] [Nonempty A] in
private theorem pack (L : ScaledModel v (H * S.κ)) (h : 0 < H) (hv : Aux s v y)
    {N : ℕ} [NeZero N] (hN : v.resPrime.val ^ 2 ∣ N) :
    Nonempty (L.TaperPack S.P.angle S.band H N) := by
  have hk := mul_pos h S.κ_pos
  refine JetAPI.taper L hk hv.unram S.P.angle S.band ?_ H h ?_ N hN
  · rw [State.band, Band.hi_scale, Band.lo_scale, mul_left_comm (v.resPrime.val : ℝ)]
    exact mul_le_mul_of_nonneg_left hv.simple S.κ_pos.le
  · rw [State.band, Band.hi_scale, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hv.large hk.le

theorem thermal (L : ScaledModel v (H * S.κ)) [L.WindowLaws]
    (h : 0 < H) (hq : 0 < q) (hm : 0 ≤ S.top) (hv : Aux s v y)
    (hδ : (v.resPrime.val : 𝓞 K) ∣ S.P.stage.δ)
    {N : ℕ} [NeZero N] (hN : v.resPrime.val ^ 2 ∣ N)
    (hd : ∀ x i, S.d x + (Act.pure s U t).h i ∈ Set.Icc 0 H) :
    let a := Act.pure s U t
    L.testPrice.cost (S.oldMarks + S.taps a + S.reserve a N H) ≤
      L.testPrice.cost (S.marks + S.taps a) + S.denom * (S.resCost a N H - gain S H t) := by
  intro a
  apply L.testPrice_le_of_ub
  obtain ⟨J⟩ := pack S L h hv hN
  let R := (S.oldMarks + S.taps a).read L
  rw [Test.read_add]
  refine ((Read.UB.trans (reserve_ub S J h hv hδ hd)
    ((tint_ub S L H).sup_left _)).sup_left R |>.mono le_rfl ?_).weaken ?_
  · simp only [State.marks, Test.read_add, R]
    exact sup_le
      (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
      (sup_le le_sup_right (le_sup_right.trans le_sup_left))
  · rw [← map_add, Asymptotic.const_le, sub_add, mul_sub]
    linear_combination total S h hq hm t

end OAI.NumberTheory.Beal.Calibration.Taper
