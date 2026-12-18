module

public import OAI.NumberTheory.Beal.JetBounds.Requests
public import OAI.NumberTheory.Beal.Band
public import OAI.NumberTheory.Beal.Cone.Sector
public import OAI.NumberTheory.Beal.Cut
public import OAI.NumberTheory.Beal.Frobenius
public import OAI.NumberTheory.Beal.JetBounds.Frame
public import OAI.NumberTheory.Beal.JetBounds.Bridge
public import OAI.NumberTheory.Beal.JetBounds.FullRank
public import OAI.NumberTheory.Beal.JetBounds.Jet
public import OAI.NumberTheory.Beal.JetBounds.JetLaws
public import OAI.NumberTheory.Beal.JetBounds.Lower
public import OAI.NumberTheory.Beal.JetBounds.Strip
public import OAI.NumberTheory.Beal.Jets.Prism
public import OAI.NumberTheory.Beal.Packet
public import OAI.NumberTheory.Beal.ProbeCalculus.Definitions
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws
public import OAI.NumberTheory.Beal.Profile.Band
public import OAI.NumberTheory.Beal.Profile.Radial
public import OAI.NumberTheory.Beal.Profile.Rules
public import OAI.NumberTheory.Beal.ScaledModel
public import OAI.NumberTheory.Beal.ScaledModel.ProfileRealization
public import OAI.NumberTheory.Beal.ScaledModel.Series
public import OAI.NumberTheory.Beal.SectorTap.Basic
public import OAI.NumberTheory.Beal.SectorTap.Definitions
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import OAI.NumberTheory.Transcendence.Arith.Place.FixedEmbedding
public import OAI.NumberTheory.Transcendence.Tensor.Price
public import OAI.NumberTheory.Beal.NeutralSubstitution.Denominators
public import OAI.NumberTheory.Beal.JetBounds.Separation
public import OAI.NumberTheory.Beal.JetBounds.Aligned
public import OAI.NumberTheory.Beal.Residue
public import OAI.NumberTheory.Beal.ScaledModel.ProfileClosure

section
-- merged from OAI.NumberTheory.Beal.JetBounds.Frobenius

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

open OAI.NumberTheory.Transcendence.Arith Profile

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame L.series P b} {x y : W.Val (fun _ => 𝓞 K)}

variable {c : Cut} {f : ℝ → ℝ}

theorem supply_of_cool {A B : BProbe L.series c.J T.X} {t : ℝ}
    (ht : 0 ≤ t) (basal : W.HasTapMod c t 0 x)
    (hx : W.Supplies c B (T.push W x)) (hle : A.cool t ≤ B.cool t) :
    W.Supplies c A (T.push W x) := by
  have h : A.raw ⊔ Probe.tap (up t) ≤ B.raw ⊔ Probe.tap (up t) := by
    rw [← shift_cool A ht, ← shift_cool B ht, Probe.shift_le_shift_iff]
    exact hle
  refine World.Has.mono ?_ (Probe.focus_mono c.le (le_sup_left.trans h))
  rw [Probe.focus_sup _ _ _ c.le, World.has_sup]
  exact ⟨hx, basal.send_exact (fun i => (T.global i).toAddMonoidHom)⟩

theorem frame_one (av : Available v P) (L : ScaledModel v κ) (hk : 0 < κ) (hf : Window 0 f) :
    ∃ (b : Budget v.resPrime) (T : Frame L.series P b) (g : Strip b),
      Ready T ∧ 1 ≤ b.shifts ∧ ∀ r, 0 < r → g r = f (freq v κ 1 * r) := by
  have w := hf.dilate (freq_pos (v := v) (m := 1) hk)
  obtain ⟨M, hM⟩ := w.bdd
  obtain ⟨_, u, hp, hu, high⟩ := w.band.compactRange
  obtain ⟨b, T, hr, he, hs, _⟩ := available av L hk (u*M) 1 0
  refine ⟨b, T, Strip.clip b _ w, hr, hs, fun r h => Strip.clip_of_low h ?_⟩
  by_cases hn : f (freq v κ 1 * r) = 0
  · rw [hn, mul_zero]
    exact b.pos.le
  exact (mul_le_mul (high ⟨h, hn⟩).2 (hM _ h) (w.le h) (hp.trans hu).le).trans he

theorem freq_step (v : FinPlace K) (κ r : ℝ) :
    v.resPrime.val * (freq v κ 0 * r) = freq v κ 1 * r := by
  simp only [freq, pow_one]
  ring

theorem step_threshold {r d C : ℝ} (hk : 0 < κ)
    (h : freq v κ 1 * r * d ≤ κ * C) : r * d ≤ C / v.resPrime.val := by
  rw [le_div_iff₀' (one_pos.trans (NeutralSubstitution.prime_one_lt _))]
  apply le_of_mul_le_mul_left _ hk
  rwa [freq, pow_one, mul_assoc, mul_assoc] at h

variable [IsGalois ℚ K]

/-- Twisting the slot to multiply frequency by p. -/
def twist (v : FinPlace K) (τ : Gal(K/ℚ)) : Gal(K/ℚ) :=
  τ * (frob v)⁻¹

theorem twist_spec (v : FinPlace K) (τ : Gal(K/ℚ)) (x : 𝓞 K) :
    ‖emb v (twist v τ) x - emb v τ x ^ v.resPrime.val‖ < 1 := by
  let y := τ⁻¹ • x
  let z := (frob v) y - (y:K)^v.resPrime.val
  have he : emb v (twist v τ) x - emb v τ x ^ v.resPrime.val = emb v 1 z := by
    rw [map_sub, map_pow]
    simp [twist, y, emb_apply]
    rfl
  rw [he, emb_norm, inv_one, AlgEquiv.one_apply]
  exact frob_spec v y

namespace Frame

variable (T)

/-- Contact with the next-shift slot moves its first jet inside
this slot's j-jet, under a j-fold energy bound. -/
theorem jet_twist (hu : v.abv (discr K) = 1) (hs : 1 ≤ b.shifts)
    (I : Sector) (τ : Gal(K/ℚ)) {j : ℕ} (hj : j ≤ 2) {g : Strip b}
    (low : g.Low (j * threshold v.resPrime 1)) :
    T.jet I (1,emb v (twist v τ)) 1 g ≤ T.jet I (0,emb v τ) j g := by
  let s : Slot v.resPrime K := (1,emb v (twist v τ))
  let t : Slot v.resPrime K := (0,emb v τ)
  have hw : P.w s (P.eta t) = threshold v.resPrime 1 := by
    have he : ‖P.ev s (P.eta t)‖ = ‖(v.resPrime.val : ℂ_[v.resPrime])‖ :=
      P.contact_frob ((discr_norm v).trans hu) 0 _ _ (twist_spec v τ)
    rw [Prism.w, he, cp_norm_p, Real.log_inv, neg_neg]
    rfl
  have hn : P.ev s (P.eta t ^ j) ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero _ (P.ev_eta_ne (by simp [s, t]))
  change T.jet I s 1 g ≤ T.jet I t j g
  rw [T.jet_eq_ker I (s := t) (Nat.zero_le _) hj]
  refine T.C.le_ker.mpr ⟨T.jet_le .., ?_⟩
  rw [T.one_scalar I (s := s) hs hn, P.w_pow, hw, Strip.tilt_eq_bot low, jet_bot]

end Frame

variable [Profiles]

omit [IsGalois ℚ K] in
theorem Ready.realizesProfile_iff (h : Ready T) {m : ℕ} (hm : m ≤ b.shifts) (τ : Gal(K/ℚ))
    (hf : Window 0 f) {g : Strip b} (eq : ∀ r, 0 < r → g r = f (freq v κ m * r)) :
    L.RealizesProfile W c f (τ⁻¹ • x) ↔ W.Typed c.I x ∧ W.At 0 x ∧
      W.Supplies c (T.jet c.J (m,emb v τ) 1 g) (T.push W x) :=
  ⟨fun hx => ⟨Ready.typed hx, Ready.floor hx,
    h.of_realizesProfile hm hx hf fun r hr => (eq r hr).le⟩,
    fun hx => h.realizesProfile hm hx.1 hx.2.1 hx.2.2 hf fun r hr => (eq r hr).ge⟩

theorem realizesProfile_frob_iff (lower : Lower K) (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    (hf : Window 0 f) (low : ∀ r, 0 < r → r * f r ≤ κ * Real.log v.resPrime.val) :
    L.RealizesProfile W c (fun r => f (v.resPrime.val * r)) x ↔ L.RealizesProfile W c f (frob v • x) := by
  obtain ⟨P, av⟩ := lower v
  obtain ⟨b, T, g, h, hs, hg⟩ := frame_one av L hk hf
  have he : T.jet c.J (1,emb v (twist v 1)) 1 g = T.jet c.J (0,emb v 1) 1 g := by
    refine eq_of_cap_le (T.jet_twist hu hs c.J 1 (by decide) ?_) ?_
    · intro r hr
      rw [hg _ hr, Nat.cast_one, one_mul, threshold, pow_one]
      exact step_threshold hk (low _ (mul_pos (freq_pos hk) hr))
    · rw [T.cap_one c.J (s := (0,_)) (Nat.zero_le _), T.cap_one c.J (s := (1,_)) hs]
  have h₀ := h.realizesProfile_iff (c := c) (x := x) (g := g) (Nat.zero_le _) 1
    (hf.dilate (one_pos.trans (NeutralSubstitution.prime_one_lt v.resPrime)))
    (by intro r hr; rw [freq_step, hg _ hr])
  rw [inv_one, one_smul] at h₀
  rw [show frob v = (twist v 1)⁻¹ by simp [twist],
    h₀, h.realizesProfile_iff hs (twist v 1) hf hg, he]

theorem feeds_frob (lower : Lower K) (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    (hf : Window 0 f) {s : OAI.NumberTheory.Beal.Slot K} {a t : ℝ} (ha : 0 ≤ a) (ht : a ≤ t)
    (low : ∀ r, 0 < r → r * (f r - a) ≤ κ * (2 * Real.log v.resPrime.val))
    (le : ∀ r, 0 < r → f (v.resPrime.val * r) ≤ s.band.up a t r)
    (hx : L.Feeds W c s t x) (basal : W.HasTapMod c a 0 x) :
    L.RealizesProfile W c f (frob v • s.σ⁻¹ • x) := by
  obtain ⟨P, av⟩ := lower v
  obtain ⟨b, T, g, h, hs, hg⟩ := frame_one av L hk hf
  have gl (r) (hr : 0 < r) : g r ≤ s.band.up a t (κ*r) := by
    rw [hg r hr, ← freq_step, freq_zero]
    exact le _ (mul_pos hk hr)
  let D := s.band.scale _ (inv_pos.mpr hk)
  have d (r) : r ∈ D ↔ κ*r ∈ s.band := by
    rw [Band.mem_scale, div_inv_eq_mul, mul_comm]
  have hw : (g.cut D).Wants (freq v κ 0) s.band t := by
    rw [freq_zero]
    refine ⟨fun r hr => ?_, fun r _ hd => g.cut_on D (mt (d r).mp hd)⟩
    by_cases hd : r ∈ D
    · rw [g.cut_of_mem hd]
      exact (gl r hr).trans_eq (by rw [s.band.up_of_mem _ _ ((d r).mp hd), max_eq_right ht])
    · rw [g.cut_on D hd]
      exact ha.trans ht
  have eq : (g.cut D).cool a = g.cool a := by
    refine Strip.ext_pos fun r hr => ?_
    rw [Strip.cool_apply _ ha, Strip.cool_apply _ ha]
    by_cases hd : r ∈ D
    · rw [g.cut_of_mem hd]
    · have := gl r hr
      rw [s.band.up_of_notMem _ _ (mt (d r).mpr hd)] at this
      rw [max_eq_left (sub_nonpos.mpr this), g.cut_on D hd, max_eq_left (sub_nonpos.mpr ha)]
  rw [← mul_smul, show frob v * s.σ⁻¹ = (twist v s.σ)⁻¹ by simp [twist],
    h.realizesProfile_iff hs _ hf hg]
  refine ⟨basal.typed, basal.floor,
    supply_of_cool ha basal (h.feeds (Nat.zero_le _) hx hw) ?_⟩
  rw [T.jet_cool _ _ _ _ ha, T.jet_cool _ _ _ _ ha, eq]
  refine T.jet_twist hu hs _ _ le_rfl ?_
  intro r hr
  rw [g.cool_apply ha, mul_max_of_nonneg _ _ hr.le, mul_zero, Nat.cast_ofNat]
  refine max_le (mul_pos (by norm_num) (threshold_pos ..)).le ?_
  rw [hg _ hr, threshold, pow_one, ← mul_div_assoc]
  exact step_threshold hk (low _ (mul_pos (freq_pos hk) hr))

end OAI.NumberTheory.Beal.Jets
end
end

end

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

open OAI.NumberTheory.Transcendence.Arith Profile

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame L.series P b} {x y : W.Val (fun _ => 𝓞 K)}

variable {c : Cut} {I : Sector}

variable [IsGalois ℚ K] [Profiles]

/-- All conjugates, at an iterated shift. -/
theorem realizesProfile_iter (lower : Lower K) (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    {f : ℝ → ℝ} (hf : Window 0 f) (low : ∀ r, 0 < r → r * f r ≤ κ * Real.log v.resPrime.val)
    (hx : ∀ σ : Gal(K/ℚ), L.RealizesProfile W c f (σ • x)) (n : ℕ) :
    ∀ σ : Gal(K/ℚ), L.RealizesProfile W c (fun r => f ((v.resPrime.val:ℝ)^n * r)) (σ • x) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    intro σ
    simp_rw [pow_succ, mul_assoc]
    have h := NeutralSubstitution.prime_one_lt v.resPrime
    have hp := pow_pos (one_pos.trans h) n
    apply (realizesProfile_frob_iff lower hk hu (hf.dilate hp) ?_).mpr
    · rw [← mul_smul]
      exact ih _
    · intro r hr
      refine le_trans ?_ (low _ (mul_pos hp hr))
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hr.le (one_le_pow₀ h.le))
        (hf.le (mul_pos hp hr))

variable {t : ℝ}

theorem period_at (lower : Lower K) (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    {D : Band} (hd : Period v.resPrime D) (ht : 0 ≤ t)
    (low : t * D.hi ≤ κ * Real.log v.resPrime.val)
    (hx : ∀ σ : Gal(K/ℚ), L.RealizesProfile W (.full I) (D.up 0 t) (σ • x)) :
    W.At (up t) (fun i w => modO v.resPrime.val (x i w)) := by
  obtain ⟨P, av⟩ := lower v
  obtain ⟨b, T, h, he, _, hb⟩ := available av L hk (Real.log v.resPrime.val) 0 1
  let R := D.scale _ (inv_pos.mpr hk)
  have hr : Period v.resPrime R := by
    rw [Period, Band.hi_scale, Band.lo_scale, hd, mul_left_comm]
  have rl : R.hi * t ≤ Real.log v.resPrime.val := by
    rwa [Band.hi_scale, mul_assoc, mul_comm D.hi, inv_mul_le_iff₀ hk]
  let g := Strip.rect b R t
  have hf : g.Flat R t := Strip.rect_flat ht (rl.trans he)
  have hw : g.Wants (freq v κ 0) D t := by
    rw [freq_zero]
    refine ⟨hf.ceil, fun r _ hn => hf.onBand ?_⟩
    rwa [Band.mem_scale, div_inv_eq_mul, mul_comm]
  have one τ := h.of_realizesProfile (Nat.zero_le _) (hx τ⁻¹) (D.window_up ..) hw.le
  have joint : W.Supplies (.full I) (T.block I 0 1 g) (T.push W x) := by
    rw [← T.joint_unram ((discr_norm v).trans hu) (Nat.zero_le _) le_rfl (by decide)]
    refine (World.supplies_finset_sup ((one 1).mono bot_le)).mpr ?_
    intro σ _
    obtain ⟨τ, rfl⟩ := emb_surj v σ
    exact one τ
  have h₀ : L.RealizesProfile W (.full I) (D.up 0 t) x := by simpa using hx 1
  have lit : W.Has ((T.block I 0 1 g).pull T.lit).raw (fun i w => modO _ (x i w)) :=
    World.supplies_full.mp (Frame.supply_lit h₀.typed h₀.floor joint)
  have lowg : g.Low (threshold v.resPrime 0) :=
    (hf.onBand.low hf.ceil).mono (by rwa [threshold_zero])
  rw [T.lit_block I hr hf lowg hb, has_pull, raw_tap ht] at lit
  have tap := (World.has_tap.mp lit.2).2
  simp only [down_modO] at tap
  rwa [pow_one] at tap

theorem covers (lower : Lower K) (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    {ι : Type} [Finite ι] {D : ι → Band} (ht : 0 ≤ t)
    (cover : ∀ r : ℝ, 0 < r → ∃ (i : ι) (n : ℤ), (v.resPrime.val : ℝ)^n * r ∈ D i)
    (low : ∀ i, t * (D i).hi ≤ κ * Real.log v.resPrime.val)
    (hx : ∀ (σ : Gal(K/ℚ)) i, L.RealizesProfile W (.full I) ((D i).up 0 t) (σ • x)) :
    W.At (up t) (fun i w => modO v.resPrime.val (x i w)) := by
  have : Nonempty ι := (cover 1 one_pos).nonempty
  let := Fintype.ofFinite ι
  obtain ⟨a, _, ha⟩ := Finset.univ.exists_min_image (fun i => (D i).lo) Finset.univ_nonempty
  obtain ⟨z, _, hz⟩ := Finset.univ.exists_max_image (fun i => (D i).hi) Finset.univ_nonempty
  have hp := NeutralSubstitution.prime_one_lt v.resPrime
  have pp := one_pos.trans hp
  let R := Strip.period v.resPrime _ (div_pos (D a).pos pp)
  have hi : R.hi = (D a).lo := mul_div_cancel₀ _ pp.ne'
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((D z).hi / R.lo) hp
  rw [div_lt_iff₀ R.pos] at hN
  refine period_at lower hk hu (D := R) (I := I) rfl ht ?_ ?_
  · rw [hi]
    exact (mul_le_mul_of_nonneg_left (D a).lt.le ht).trans (low a)
  intro σ
  let f (j : ι × Fin (N+1)) (r : ℝ) :=
    (D j.1).up 0 t ((v.resPrime.val:ℝ)^j.2.val * r)
  have hf j : Window 0 (f j) :=
    ((D j.1).window_up ..).dilate (pow_pos pp _)
  refine ScaledModel.RealizesProfile.of_cover (f := f) (s := Finset.univ) ?_
    (fun j _ => (hf j).toRadial) (R.window_up ..).toRadial ?_
  · rintro ⟨i, n⟩ _
    refine realizesProfile_iter lower hk hu ((D i).window_up ..) ?_ (fun τ => hx τ i) n.val σ
    intro r hr
    by_cases hd : r ∈ D i
    · rw [(D i).up_of_mem _ _ hd, max_eq_right ht, mul_comm]
      exact (mul_le_mul_of_nonneg_left hd.2.le ht).trans (low i)
    · rw [(D i).up_of_notMem _ _ hd, mul_zero]
      exact mul_nonneg hk.le (NeutralSubstitution.prime_log_pos _).le
  intro r hr
  by_cases hr' : r ∈ R
  · obtain ⟨i, n, hn⟩ := cover r hr
    have hn₀ : 0 ≤ n := by
      by_contra! h
      have lt : r < (D i).lo :=
        (hr'.2.trans_eq hi).trans_le (ha i (Finset.mem_univ _))
      exact lt.not_ge (hn.1.trans (mul_le_of_le_one_left hr.le
        (zpow_le_one_of_nonpos₀ hp.le h.le)))
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn₀
    rw [zpow_natCast] at hn
    have lt : n < N := by
      by_contra! ge
      exact hN.not_ge ((mul_le_mul (pow_le_pow_right₀ hp.le ge) hr'.1 R.pos.le
        (pow_pos pp _).le).trans (hn.2.le.trans (hz i (Finset.mem_univ _))))
    refine ⟨⟨i, n, lt.trans (Nat.lt_succ_self _)⟩, Finset.mem_univ _, ?_⟩
    rw [R.up_of_mem _ _ hr']
    exact ((D i).up_of_mem _ _ hn).ge
  · exact ⟨(a,0), Finset.mem_univ _,
      (R.up_of_notMem _ _ hr').trans_le ((hf _).le hr)⟩

end OAI.NumberTheory.Beal.Jets
