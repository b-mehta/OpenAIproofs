module

public import OAI.NumberTheory.Beal.NeutralSubstitution.RowRealization
public import OAI.NumberTheory.Beal.NeutralSubstitution.Cooling
public import OAI.NumberTheory.Beal.JetBounds.JetLaws
public import OAI.NumberTheory.Beal.Band
public import OAI.NumberTheory.Beal.Cut
public import OAI.NumberTheory.Beal.Frobenius
public import OAI.NumberTheory.Beal.NeutralSubstitution.Denominators
public import OAI.NumberTheory.Beal.NeutralSubstitution.LocalBoxes
public import OAI.NumberTheory.Beal.Packet
public import OAI.NumberTheory.Beal.ProbeCalculus.Definitions
public import OAI.NumberTheory.Beal.Profile.Band
public import OAI.NumberTheory.Beal.Profile.Radial
public import OAI.NumberTheory.Beal.Profile.Rules
public import OAI.NumberTheory.Beal.ScaledModel
public import OAI.NumberTheory.Beal.ScaledModel.ProfileClosure
public import OAI.NumberTheory.Beal.ScaledModel.ProfileRealization
public import OAI.NumberTheory.Beal.ScaledModel.Series
public import OAI.NumberTheory.Beal.SectorTap.Basic
public import OAI.NumberTheory.Beal.SectorTap.Definitions
public import OAI.NumberTheory.Beal.Spectral
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import OAI.NumberTheory.Beal.NeutralSubstitution.Rule
public import OAI.NumberTheory.Beal.Cone.Environment
public import OAI.NumberTheory.Beal.NeutralSubstitution.Star
public import OAI.NumberTheory.Beal.NeutralSubstitution.Syntax
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws
public import OAI.NumberTheory.Beal.ProbeCalculus.Series
public import OAI.NumberTheory.Beal.WindowPrice.Recession
public import OAI.NumberTheory.Beal.WindowPrice.Price
public import OAI.NumberTheory.Beal.WindowPrice.Read
public import OAI.NumberTheory.Beal.WindowPrice.Sees
public import OAI.NumberTheory.Beal.WindowPrice.System
public import OAI.NumberTheory.Beal.WindowPrice.Test
public import OAI.NumberTheory.Beal.WindowPrice.TestPrice
import OAI.NumberTheory.Beal.NeutralSubstitution.Tile
public import OAI.NumberTheory.Beal.NeutralSubstitution.Periods
public import OAI.NumberTheory.Transcendence.Arith.Place.Product
public import OAI.NumberTheory.Transcendence.Arith.Place.Value

section
-- merged from OAI.NumberTheory.Beal.NeutralSubstitution.Transmission

section
-- merged from OAI.NumberTheory.Beal.NeutralSubstitution.DenominatorCost

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open Cone ProbeCalculus WindowPrice Profile Spectral
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
  {c : Cut} {s : Input K} {D : Band}

/-- Shift a two-layer feed up the Frobenius ladder; obtain a boost
worth two denominators. -/
private lemma two_layer [IsGalois ℚ K] [JetAPI K]
    (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    {I : Band} (hp : v.resPrime ∈ denominators I D)
    {a t δ : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) (ha : a = cooling I δ v.resPrime)
    {τ : Gal(K/ℚ)} {x : W.Val (fun _ => 𝓞 K)}
    (hx : L.Feeds W c ⟨τ, I.scale κ hk⟩ (a*(t + δ)) x)
    (hb : W.HasTapMod c (a*t) 0 x) :
    L.RealizesProfile W c ((D.scale κ hk).lid 0 (a*t) (κ * (2 * log v.resPrime.val)))
      (frob v • τ⁻¹ • x) := by
  have ha0 : 0 < a := ha ▸ cooling_pos hδ
  have ht0 := mul_nonneg ha0.le ht
  have hp0 := prime_pos v.resPrime
  have hlow := mul_pos hk (mul_pos zero_lt_two (prime_log_pos v.resPrime))
  refine JetAPI.feeds_frob hk hu ((D.scale κ hk).window_lid ..) ht0
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hδ.le) ha0.le) ?_ ?_ hx hb
  · intro r hr
    by_cases h : r ∈ D.scale κ hk
    · rw [Band.lid_of_mem _ _ _ _ h, max_eq_right (add_nonneg ht0 (div_nonneg hlow.le hr.le)),
        add_sub_cancel_left, mul_div_cancel₀ _ hr.ne']
    · rw [Band.lid_of_notMem _ _ _ _ h]
      exact (mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr ht0)).trans hlow.le
  · intro r hr
    change _ ≤ (I.scale κ hk).up _ _ _
    by_cases h : (v.resPrime.val : ℝ) * r ∈ D.scale κ hk
    · have hm := (Band.mem_scale ..).mp h
      have hm' : r ∈ I.scale κ hk := by
        rw [Band.mem_scale, ← Band.mul_mem_scale _ _ hp0]
        exact denominators_band hp (by rwa [← mul_div_assoc])
      rw [Band.lid_of_mem _ _ _ _ h, Band.up_of_mem _ _ _ hm', mul_add]
      refine max_le_max ht0 (add_le_add le_rfl ?_)
      rw [ha]
      exact le_trans (by field_simp; exact le_rfl) (cooling_budget hδ hp hm)
    · rw [Band.lid_of_notMem _ _ _ _ h]
      exact ht0.trans (((I.scale κ hk).window_up ..).le hr)

lemma RealizesRow.of_loose [IsGalois ℚ K] [JetAPI K] [L.WindowLaws]
    (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    (hp : v.resPrime ∈ denominators s.band D)
    {a t δ : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) (ha : a = cooling s.band δ v.resPrime)
    (σ : Gal(K/ℚ)) {y : Fin 2 → W.Val (fun _ => 𝓞 K)}
    (hy : ∀ k, W.HasTapMod c (a*t) 0 (y k))
    (hx : ∀ τ, L.Feeds W c ⟨τ, s.band.scale κ hk⟩ (a*(t + δ))
      (fun j ω => ∑ i, s.L (s.slot τ) i * y i j ω))
    {χ : Row K} (h : Loose s frob v χ) :
    RealizesRow W c (D.scale κ hk) (a*t) χ (σ • y) := by
  let x : W.Val (fun _ => 𝓞 K) :=
    fun j ω => ∑ i, s.L (s.slot (frob v)) i * (σ • y) i j ω
  let g := (D.scale κ hk).lid 0 (a*t) (κ * (2 * log v.resPrime.val))
  have hwin : L.RealizesProfile W c g x := by
    let τ := σ⁻¹ * frob v
    have e : frob v * τ⁻¹ = σ := by simp [τ]
    have el (i) : σ • s.L (s.slot τ) i = s.L (s.slot (frob v)) i := by
      apply RingOfIntegers.ext
      change σ (s.L (s.slot τ) i) = _
      rw [s.slot_eq, s.slot_eq]
      simp [τ]
    have hgot := two_layer hk hu hp hδ ht ha (hx τ)
      (World.hasTapMod_pointwise_sum (fun i _ => (hy i).mul_left _))
    rw [← mul_smul, e] at hgot
    exact hgot.congr (.of_forall (fun j => funext (fun ω => by simp [x, el])))
  obtain ⟨b, e, hb, he, heq⟩ := h
  refine RealizesRow.of_linearCombination (ι := Option (Fin 2))
    (fun i => i.elim x (σ • y)) (fun i => i.elim b e)
    (fun i => i.elim g (fun _ => (D.scale κ hk).up 0 (a*t))) ?_ ?_ ?_ ?_
  · rintro (_ | i)
    · exact Band.window_lid ..
    · exact Band.window_up ..
  · rintro (_ | i)
    · exact hwin
    · exact ScaledModel.RealizesProfile.up_of_exact (tapped_conj σ (hy i)) _
  · intro j ω
    rw [Fintype.sum_option]
    simp [x, heq]
    ring!
  · rintro (_ | i) hi r hr
    · change _ + κ * log (v.abv b) ≤ g r * r
      have hr0 := (D.scale κ hk).pos.trans_le hr.1
      dsimp [g]
      rw [Band.lid_of_mem _ _ _ _ hr]
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) hr0.le)
      rw [add_mul, div_mul_cancel₀ _ hr0.ne']
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((log_le_iff_le_exp (v.abv.pos hi)).mpr hb) hk.le)
    · simp only [Option.elim, Band.up_of_mem _ _ _ hr]
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hk.le
        (log_nonpos (v.abv.nonneg _) (he i)))).trans
        (by gcongr; exact (D.scale κ hk).pos.le.trans hr.1; exact le_max_right ..)

end OAI.NumberTheory.Beal.NeutralSubstitution
end
end

end

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open Cone ProbeCalculus WindowPrice Profile Spectral
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {J : Type} [Fintype J] (Y : Signals K A J)

variable {s : Input K} {S : Finset (FinPlace K)} {d : ℝ} {p : Nat.Primes} {m : ℕ}
  (a : Aux s frob S d p m) (hd : 0 ≤ d) {κ : ℝ} (hk : 0 < κ)
  {v : FinPlace K}

section
variable {κ₀ : ℝ} {L : ScaledModel v κ₀} {W : World L.series} {x : W.Val (fun _ => X)}

@[expose] def signal (x : W.Val (fun _ => X)) (j : J) (k : Fin 2) : W.Val (fun _ => 𝓞 K) :=
  fun n ω => Y.y j (x n ω) k

private lemma sees_taps (ha : W.Assigns (fun _ => A) x) (d : ℝ) :
    W.Sees ((Y.taps d).read L) x ↔
      ∀ j k, W.HasTapMod Y.cut (Y.t j - d) 0 (signal Y x j k) := by
  simp only [Signals.taps, Test.read_sum, World.sees_finset_sup, Test.read_tap, Tap.sees_read,
    ha, true_and, Finset.mem_univ, forall_true_left]
  rfl

private lemma sees_taps_scale (ha : W.Assigns (fun _ => A) x) (r : ℝ) :
    W.Sees (((Y.taps 0).scale r).read L) x ↔
      ∀ j k, W.HasTapMod Y.cut (r * Y.t j) 0 (signal Y x j k) := by
  simp only [Signals.taps, map_sum, Test.tap, Test.scale_run, sub_zero, Test.read_sum,
    World.sees_finset_sup, Test.read_run, Cmd.read, Tap.sees_read,
    ha, true_and, Finset.mem_univ, forall_true_left]
  rfl

private lemma sees_flag (ha : W.Assigns (fun _ => A) x) (F : Flag) :
    W.Sees ((Y.flagTaps F).read L) x ↔
      ∀ j (i : Fin 2), W.HasTapMod Y.cut (Y.t j + if i = 0 then F.w / 2 else -(F.w / 2)) 0
        (fun n ω => ∑ k, (F.mat i k : 𝓞 K) * signal Y x j k n ω) := by
  simp only [Signals.flagTaps, Test.read_sum, World.sees_finset_sup, Test.read_tap,
    Tap.sees_read, ha, true_and, Finset.mem_univ, forall_true_left]
  rfl

private lemma sees_aux (ha : W.Assigns (fun _ => A) x) (t : J → ℝ) :
    W.Sees ((∑ i, ∑ k, ∑ j, ∑ σ, Test.win (Y.auxWin a hd i k j σ)
      ((a.D i).scale κ hk) (t j)).read L) x ↔
      ∀ i k j σ, RealizesRow W Y.cut ((a.D i).scale κ hk) (t j) (a.χ i k)
        ((σ : Gal(K/ℚ)) • signal Y x j) := by
  simp only [Test.read_sum, World.sees_finset_sup, Test.read_win, Win.sees_read, ha,
    true_and, Finset.mem_univ, forall_true_left]
  rfl

lemma sees_star (ha : W.Assigns (fun _ => A) x) :
    W.Sees ((Y.star a hd hk).read L) x ↔
      ∀ i k j σ, RealizesRow W Y.cut ((a.D i).scale κ hk) (Y.t j) (a.χ i k)
        ((σ : Gal(K/ℚ)) • signal Y x j) :=
  sees_aux Y a hd hk ha _

end

lemma extract {L : ScaledModel v 0} [L.WindowLaws] {W : World L.series} {x : W.Val (fun _ => X)}
    (hx : W.Sees ((Y.star a hd hk).read L) x)
    (i : Fin m) (j : J) (σ : Gal(K/ℚ)) (k : Fin 2) :
    L.RealizesProfile W Y.cut (((a.D i).scale κ hk).up 0 (Y.t j)) (σ • signal Y x j k) :=
  realizesProfile_of_basis rfl (a.χ i) (fun l => (sees_star Y a hd hk hx.assigns).mp hx i l j σ) k

variable [Profiles] (P : System K) (T : Test K A)

lemma discount (hT : T.Pure) :
    P.C.cost ((T + Y.star a hd hk).discount κ) ≤ P.C.cost (T + Y.taps d) := by
  rw [map_add, hT.discount, Y.star_discount]
  refine P.C_transfer.cost_le fun L => ?_
  rw [Test.read_add, Test.read_add]
  refine sup_le_sup le_rfl (Read.le_iff.mpr fun W x hx => ?_)
  exact (sees_aux Y a hd hk hx.assigns (fun j => Y.t j - d)).mpr fun _ _ j σ =>
    RealizesRow.of_taps σ ((sees_taps Y hx.assigns d).mp hx j) (.inl rfl)

lemma flagged (hv : v ∈ S) :
    (P.W v κ).cost (T + Y.star a hd hk) ≤ (P.W v κ).cost (T + Y.flagTaps (s.flag v)) := by
  refine (P.W_transfer v hk).cost_le fun L => ?_
  rw [Test.read_add, Test.read_add]
  refine sup_le_sup le_rfl (Read.le_iff.mpr fun W x hx => ?_)
  exact (sees_star Y a hd hk hx.assigns).mpr fun i k j σ =>
    RealizesRow.of_flag hk σ ((sees_flag Y hx.assigns _).mp hx j) (((a.admits i k).fin v).flag hv)

lemma plain (hv : v ∉ S) (hi : ∀ i, v.resPrime ∉ denominators s.band (a.D i)) :
    (P.W v κ).cost (T + Y.star a hd hk) ≤ (P.W v κ).cost (T + Y.taps 0) := by
  refine (P.W_transfer v hk).cost_le fun L => ?_
  rw [Test.read_add, Test.read_add]
  refine sup_le_sup le_rfl (Read.le_iff.mpr fun W x hx => ?_)
  have hy := (sees_taps Y hx.assigns 0).mp hx
  simp only [sub_zero] at hy
  exact (sees_star Y a hd hk hx.assigns).mpr fun i k j σ =>
    RealizesRow.of_taps σ (hy j) (.inr (((a.admits i k).fin v).integral hv (hi i)))

lemma cooled [IsGalois ℚ K] [JetAPI K]
    (hv : v ∉ S) (ht : ∀ j, 0 ≤ Y.t j) (hT : T.Pure)
    {δ r : ℝ} (hδ : 0 < δ) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : ∀ i, v.resPrime ∈ denominators s.band (a.D i) →
      (v.abv (discr K) = 1 ∧ Supply s Y T hk δ v) ∧ r = cooling s.band δ v.resPrime) :
    (P.W v κ).cost (T + Y.star a hd hk) ≤ r * P.C.cost (T + Y.taps 0) +
      (1-r) * P.C.cost (T + Y.star a hd hk) := by
  apply (P.recession_scale v hk hr.2 _).trans
  rw [← P.C_scale_nonneg hr.1]
  refine add_le_add ?_ le_rfl
  have hp : ((T + Y.taps 0).scale r).Pure := by
    rw [Test.Pure, Test.all_scale, Test.all_add]
    exact ⟨hT, (Y.only_taps 0).pure⟩
  apply le_trans _ (P.dom v hk hp)
  refine (P.W_transfer v hk).cost_le fun L => Read.le_iff.mpr fun W x hx => ?_
  have h := hx
  rw [map_add, Test.read_add, World.sees_sup] at h
  obtain ⟨h₁, h₂⟩ := h
  rw [map_add, Test.read_add]
  refine World.sees_sup.mpr ⟨h₁, ?_⟩
  simp only [Signals.star, map_sum, Test.win, Test.scale_run]
  refine (sees_aux Y a hd hk hx.assigns (fun j => r * Y.t j)).mpr fun i k j σ => ?_
  have hy := (sees_taps_scale Y hx.assigns r).mp h₂ j
  have hfin := (a.admits i k).fin v
  by_cases hi : v.resPrime ∈ denominators s.band (a.D i)
  · obtain ⟨⟨hu, hsupp⟩, he⟩ := hs i hi
    exact RealizesRow.of_loose hk hu hi hδ (ht j) he σ hy
      (hsupp r (he ▸ cooling_pos hδ) hr.2 L W x hx j) (hfin.loose hv)
  exact RealizesRow.of_taps σ hy (.inr (hfin.integral hv hi))

end OAI.NumberTheory.Beal.NeutralSubstitution
end
end

end

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open Cone ProbeCalculus WindowPrice Profile Spectral
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

lemma discr_unit : ∀ᶠ v : FinPlace K in cofinite, v.abv (discr K) = 1 :=
  Place.eventually_iff_fin.mp (Place.eventually_one (Int.cast_ne_zero.mpr (discr_ne_zero K)))

private lemma good_place :
    ∃ R : ℝ, ∀ p : Nat.Primes, R ≤ log p.val →
      ∃ v : FinPlace K, v.resPrime = p ∧ v.abv (discr K) = 1 := by
  obtain ⟨b, hb⟩ := ((eventually_cofinite.mp (discr_unit (K := K))).image
    (fun v => log v.resPrime.val)).bddAbove
  refine ⟨b+1, fun p hp => ?_⟩
  obtain ⟨_ | v, he⟩ := Place.base_surjective (K := K) (some p)
  · contradiction
  obtain rfl : v.resPrime = p := Option.some.inj he
  exact ⟨v, rfl, of_not_not fun hv => (lt_add_one b).not_ge (hp.trans (hb ⟨v, hv, rfl⟩))⟩

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {J : Type} [Fintype J] (Y : Signals K A J)

variable {s : Input K} {S : Finset (FinPlace K)} {d : ℝ} {p : Nat.Primes} {m : ℕ}
  (a : Aux s frob S d p m) (hd : 0 ≤ d) {κ : ℝ} (hk : 0 < κ)
  {v : FinPlace K}

omit [Finite X] [Nonempty X] in
private lemma tap_induction (Q : Test K A → Prop) (h0 : Q 0)
    (ht : ∀ j k, Q (Test.tap (Y.arg j k) (Y.t j)))
    (ha : ∀ x y, Q x → Q y → Q (x+y)) : Q (Y.taps 0) := by
  simp only [Signals.taps, sub_zero]
  exact Finset.sum_induction _ _ ha h0 fun j _ => Finset.sum_induction _ _ ha h0 fun k _ => ht j k

variable [Profiles] [IsGalois ℚ K] [JetAPI K]
  (s S) (P : System K)

private lemma total (ht : ∀ j, 0 ≤ Y.t j) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (p : Nat.Primes), R ≤ log p.val →
      ∀ {m} (a : Aux s frob S d p m) (T : Test K A),
      P.C.cost (T + Y.star a hd hk + Y.taps 0) ≤
        P.C.cost (T + Y.star a hd hk) + ε / log p.val := by
  refine tap_induction Y (fun t =>
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (p : Nat.Primes), R ≤ log p.val →
      ∀ {m} (a : Aux s frob S d p m) (T : Test K A),
      P.C.cost (T + Y.star a hd hk + t) ≤
        P.C.cost (T + Y.star a hd hk) + ε / log p.val) ?_ ?_ ?_
  · intro ε hε
    exact ⟨0, fun p _ _ a T => by
      rw [add_zero]; exact le_add_of_nonneg_right (div_nonneg hε.le (prime_log_pos p).le)⟩
  · intro j k ε hε
    obtain ⟨R, hR⟩ := increment Y.cut P (Y.arg j k).typed (ht j) hε
    obtain ⟨B, hB⟩ := good_place (K := K)
    refine ⟨max R B, fun p hp m a T => ?_⟩
    obtain ⟨v, rfl, hu⟩ := hB p (le_trans (le_max_right ..) hp)
    refine hR hu (le_trans (le_max_left ..) hp) (a.cover.scale hk) (T + Y.star a hd hk) ?_
    intro L W x hx σ i
    rw [Test.read_add, World.sees_sup] at hx
    exact extract Y a hd hk hx.2 i j σ k
  · intro x y hx hy ε hε
    obtain ⟨R, hx⟩ := hx _ (half_pos hε)
    obtain ⟨R', hy⟩ := hy _ (half_pos hε)
    refine ⟨max R R', fun p hp m a T => ?_⟩
    have h₁ := hx p (le_trans (le_max_left ..) hp) a T
    have h₂ := hy p (le_trans (le_max_right ..) hp) a (T+x)
    rw [add_right_comm T x] at h₂
    rw [← add_assoc]
    linear_combination h₁ + h₂

lemma gap (T : Test K A) (ht : ∀ j, 0 ≤ Y.t j) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ (p : Nat.Primes), R ≤ log p.val → ∀ {m} (a : Aux s frob S d p m),
      (P.C.cost (T + Y.taps 0) - P.C.cost (T + Y.star a hd hk)) * log p.val ≤ ε := by
  obtain ⟨R, hR⟩ := total Y s S hd hk P ht ε hε
  refine ⟨R, fun p hp m a => (le_div_iff₀ (prime_log_pos p)).mp ?_⟩
  rw [sub_le_iff_le_add']
  apply le_trans _ (hR p hp a T)
  exact P.C_transfer.cost_mono (by gcongr; exact le_self_add)

end OAI.NumberTheory.Beal.NeutralSubstitution
