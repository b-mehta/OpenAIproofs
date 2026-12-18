module

public import OAI.NumberTheory.Beal.JetBounds.Strip
public import OAI.NumberTheory.Beal.Band
public import OAI.NumberTheory.Beal.Profile.Band
public import OAI.NumberTheory.Beal.Profile.LogHaar
public import OAI.NumberTheory.Beal.Spectral
public import OAI.NumberTheory.Beal.NeutralSubstitution.Denominators
public import OAI.NumberTheory.Beal.JetBounds.Lower
public import OAI.NumberTheory.Beal.JetBounds.Frame
public import OAI.NumberTheory.Beal.Jets
public import OAI.NumberTheory.Beal.Jets.Prism
public import OAI.NumberTheory.Beal.ProbeCalculus.Series
public import OAI.NumberTheory.Beal.Spectral.Basic
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import OAI.NumberTheory.Transcendence.Arith.Place.FixedEmbedding
public import OAI.NumberTheory.Transcendence.Arith.Place.Value

section
-- merged from OAI.NumberTheory.Beal.JetBounds.Folding

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets

open Filter MeasureTheory Spectral Profile

variable {p : Nat.Primes} {I D : Band} {m : ℕ} {r : ℝ}

/-- Frequency shift factor. -/
def factor (p : Nat.Primes) (m : ℕ) : ℝ := p.val ^ m

theorem factor_pos (p : Nat.Primes) (m : ℕ) : 0 < factor p m := by
  exact pow_pos (zero_lt_one.trans (NeutralSubstitution.prime_one_lt p)) _

def tile (p : Nat.Primes) (D : Band) (m : ℕ) : Band := D.scale (factor p m) (factor_pos p m)

def base (p : Nat.Primes) (I : Band) : Band := Strip.period p I.lo I.pos

structure Fold (p : Nat.Primes) (I : Band) where
  parts : Finset Band
  sub : ∀ D ∈ parts, D ≤ base p I
  cover : ∀ r ∈ base p I, ∃ D ∈ parts, r ∈ D
  disjoint : (parts : Set Band).PairwiseDisjoint (fun D => (D : Set ℝ))
  shifts : Band → Finset ℕ
  iff_mem : ∀ D ∈ parts, ∀ r ∈ D, ∀ m, factor p m * r ∈ I ↔ m ∈ shifts D

namespace Fold

private theorem small (h : I.hi ≤ p.val * I.lo) : Nonempty (Fold p I) := by
  have le : I ≤ base p I := Band.le_iff.mpr ⟨le_rfl, h⟩
  have iff {r} (hr : r ∈ base p I) (m) : factor p m * r ∈ I ↔ m = 0 ∧ r ∈ I := by
    cases m with
    | zero => simp [factor]
    | succ m =>
      simp
      have low : (p.val : ℝ) ≤ factor p (m+1) :=
        le_self_pow₀ (NeutralSubstitution.prime_one_lt _).le (by simp)
      exact fun he => he.2.not_ge (h.trans (mul_le_mul low hr.1 I.pos.le (factor_pos ..).le))
  rcases h.eq_or_lt with h' | h'
  · have ge : base p I ≤ I := Band.le_iff.mpr ⟨le_rfl, h'.ge⟩
    exact ⟨⟨{I}, by simpa, fun _ hr => ⟨I, by simp, ge hr⟩, by simp, fun _ => {0}, by
      simp only [Finset.mem_singleton, forall_eq]
      intro r hr m
      rw [iff (le hr), and_iff_left hr]⟩⟩
  classical
  let J : Band := ⟨I.hi, _, I.hi_pos, h'⟩
  have sub : J ≤ base p I := Band.le_iff.mpr ⟨I.lt.le, le_rfl⟩
  have dis : Disjoint (I : Set ℝ) (J : Set ℝ) :=
    Set.disjoint_left.mpr fun _ hi hj => hi.2.not_ge hj.1
  have ne : J ≠ I := fun he => I.lt.ne' (congrArg Band.lo he)
  refine ⟨⟨{I, J}, by simp [le, sub], ?_, ?_, (fun D => if D = I then {0} else ∅), ?_⟩⟩
  · intro r hr
    rcases lt_or_ge r I.hi with hl | hl
    · exact ⟨I, by simp, hr.1, hl⟩
    · exact ⟨J, by simp, hl, hr.2⟩
  · simp [Set.pairwiseDisjoint_insert, dis]
  · simp
    exact ⟨fun r hr m => by rw [iff (le hr), and_iff_left hr],
      fun r hr m => by
        simp [iff (sub hr), show r ∉ I from Set.disjoint_right.mp dis hr, ne]⟩

theorem exists_fold (p : Nat.Primes) (I : Band) : Nonempty (Fold p I) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (I.hi / I.lo) (NeutralSubstitution.prime_one_lt p)
  rw [div_lt_iff₀ I.pos] at hn
  induction n generalizing I with
  | zero =>
    rw [pow_zero, one_mul] at hn
    exact (lt_asymm I.lt hn).elim
  | succ n ih =>
    rcases le_or_gt I.hi (p.val * I.lo) with h | h
    · exact small h
    have hp := zero_lt_one.trans (NeutralSubstitution.prime_one_lt p)
    let J : Band := ⟨I.lo, I.hi / p.val, I.pos, (lt_div_iff₀' hp).mpr h⟩
    obtain ⟨F⟩ := ih J ((div_lt_iff₀' hp).mpr (by rwa [pow_succ', mul_assoc] at hn))
    refine ⟨⟨_, F.sub, F.cover, F.disjoint, fun D => insert 0 ((F.shifts D).image Nat.succ), ?_⟩⟩
    intro D hd r hr m
    have he : r ∈ I := (F.sub D hd hr).imp_right (fun he => he.trans h)
    have low m : I.lo ≤ factor p m * r :=
      he.1.trans (le_mul_of_one_le_left (D.mem_pos hr).le (one_le_pow₀ (NeutralSubstitution.prime_one_lt p).le))
    cases m with
    | zero => simp [factor, he]
    | succ m =>
      simp
      rw [← F.iff_mem D hd r hr, Band.mem_iff, and_iff_right (low _), Band.mem_iff,
        and_iff_right (show J.lo ≤ _ from low _)]
      unfold factor
      rw [pow_succ', mul_assoc, ← lt_div_iff₀' hp]

variable (F : Fold p I)

theorem tile_le (hd : D ∈ F.parts) (hm : m ∈ F.shifts D) :
    tile p D m ≤ I := by
  intro r hr
  change r ∈ tile p D m at hr
  rw [tile, Band.mem_scale] at hr
  have := (F.iff_mem D hd _ hr m).mpr hm
  rwa [mul_div_cancel₀ _ (factor_pos ..).ne'] at this

theorem tile_cover (hr : r ∈ I) :
    ∃ D ∈ F.parts, ∃ m ∈ F.shifts D, r ∈ tile p D m := by
  obtain ⟨m, h, h'⟩ := exists_nat_pow_near ((one_le_div I.pos).mpr hr.1) (NeutralSubstitution.prime_one_lt p)
  have hp := factor_pos p m
  have he : r / factor p m ∈ base p I := by
    rw [le_div_iff₀ I.pos] at h
    rw [div_lt_iff₀ I.pos, pow_succ, mul_assoc] at h'
    exact ⟨(le_div_iff₀' hp).mpr h, (div_lt_iff₀' hp).mpr h'⟩
  obtain ⟨D, hd, hx⟩ := F.cover _ he
  refine ⟨D, hd, m, (F.iff_mem D hd _ hx m).mp ?_, (Band.mem_scale ..).mpr hx⟩
  rwa [mul_div_cancel₀ _ hp.ne']

theorem tile_unique {E : Band} {n : ℕ} (hd : D ∈ F.parts) (he : E ∈ F.parts)
    (h : r ∈ tile p D m) (k : r ∈ tile p E n) : D = E ∧ m = n := by
  rw [tile, Band.mem_scale] at h k
  have aux {m n} (x : r / factor p m ∈ base p I) (y : r / factor p n ∈ base p I) :
      n ≤ m := by
    by_contra! hl
    apply (div_lt_iff₀' (factor_pos ..)).mp x.2 |>.not_ge
    refine le_trans ?_ ((le_div_iff₀' (factor_pos ..)).mp y.1)
    change p.val ^ m * ((p.val : ℝ) * I.lo) ≤ p.val ^ n * I.lo
    rw [← mul_assoc, ← pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (NeutralSubstitution.prime_one_lt p).le hl) I.pos.le
  have x := F.sub D hd h
  have y := F.sub E he k
  obtain rfl := (aux y x).antisymm (aux x y)
  exact ⟨by_contra fun hn => Set.disjoint_left.mp (F.disjoint hd he hn) h k, rfl⟩

theorem sum_integral {f : ℝ → ℝ} (h : ∀ D : Band, IntegrableOn f D logHaar) :
    ∑ D ∈ F.parts, ∑ m ∈ F.shifts D, ∫ r in tile p D m, f r ∂logHaar =
      ∫ r in I, f r ∂logHaar := by
  have e : (I : Set ℝ) = ⋃ i ∈ F.parts.sigma F.shifts, (tile p i.1 i.2 : Set ℝ) := by
    ext r
    rw [Set.mem_iUnion₂]
    constructor
    · intro hr
      obtain ⟨D, hd, m, hm, hx⟩ := F.tile_cover hr
      exact ⟨⟨D, m⟩, Finset.mem_sigma.mpr ⟨hd, hm⟩, hx⟩
    · rintro ⟨i, hi, hx⟩
      obtain ⟨hd, hm⟩ := Finset.mem_sigma.mp hi
      exact F.tile_le hd hm hx
  rw [Finset.sum_sigma', e, integral_biUnion_finset _ (fun _ _ => Band.measurableSet _) ?_
      (fun _ _ => h _)]
  rintro ⟨D, m⟩ hi ⟨E, n⟩ hj hn
  refine Set.disjoint_left.mpr fun r x y => hn ?_
  have he : D = E ∧ m = n :=
    F.tile_unique (Finset.mem_sigma.mp hi).1 (Finset.mem_sigma.mp hj).1 x y
  rw [he.1, he.2]

theorem sum_len :
    ∑ D ∈ F.parts, ∑ m ∈ F.shifts D, (tile p D m).len = I.len := by
  simpa only [setIntegral_const, Band.logHaar_real, smul_eq_mul, mul_one] using
    F.sum_integral (f := fun _ => 1) (fun D => integrableOn_const D.logHaar_lt_top.ne)

theorem sum_len' :
    ∑ D ∈ F.parts, (F.shifts D).card * D.len = I.len := by
  simpa [tile] using F.sum_len

theorem sum_width :
    ∑ D ∈ F.parts, ∑ m ∈ F.shifts D, (tile p D m).width = I.width := by
  simpa only [Band.integral_inv] using F.sum_integral Band.integrable_inv

end Fold

def density (f : Flag) (u : ℝ) : ℝ :=
  min f.w (min (2 * f.c / u - f.w) (f.d / u))

theorem density_integrable (f : Flag) (D : Band) : IntegrableOn (density f) D logHaar := by
  have c (x : ℝ) : IntegrableOn (fun _ => x) D logHaar :=
    integrableOn_const D.logHaar_lt_top.ne
  unfold density
  simp only [div_eq_mul_inv]
  exact (c _).inf (((D.integrable_inv.const_mul _).sub (c _)).inf (D.integrable_inv.const_mul _))

theorem Fold.sum_psi (F : Fold p I) (f : Flag) :
    ∑ D ∈ F.parts, ∑ m ∈ F.shifts D, f.psi (tile p D m) = f.psi I :=
  F.sum_integral (density_integrable f)

theorem psi_scale (f : Flag) (D : Band) {q : ℝ} (hq : 0 < q) :
    f.psi (D.scale q hq) = ∫ r in D, density f (q*r) ∂logHaar := by
  change (∫ r in D.scale q hq, density f r ∂logHaar) = _
  conv_lhs => rw [← (logHaar_mul hq).map_eq, (mul_me hq).setIntegral_map]
  rw [show (fun r => q * r) ⁻¹' (D.scale q hq : Set ℝ) = D
    from Set.ext fun _ => D.mul_mem_scale ..]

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

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
open OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {P : Prism v.resPrime K} {s : Input K}
variable {b : Budget v.resPrime}

/-- Hot and cold coefficients in the row of the slot. -/
def hot (s : Input K) (v : FinPlace K) (τ : Gal(K/ℚ)) : 𝓞 K :=
  (s.flag v).pivot (s.L (s.slot τ))

def cold (s : Input K) (v : FinPlace K) (τ : Gal(K/ℚ)) : 𝓞 K :=
  (s.flag v).cross (s.L (s.slot τ))

/-- Slot in prism for frequency shift m. -/
def branch (v : FinPlace K) (m : ℕ) (τ : Gal(K/ℚ)) : Slot v.resPrime K :=
  (m, emb v τ)

def Prism.AtLeast {p : Nat.Primes} (P : Prism p K) (x : P.R) (c : ℝ) : Prop :=
  P.isTeich x ∧ (x ≠ 0 → ∀ i, c ≤ P.w i x)

structure Clearing (s : Input K) (v : FinPlace K) (P : Prism v.resPrime K) (m : ℕ) where
  Z : ℝ
  nonneg : 0 ≤ Z
  shift : 0 ≤ Z + (s.flag v).d
  /-- Common pivot coefficient, after clearing once. -/
  a : P.R
  a_ne σ : P.ev (m,σ) a ≠ 0
  a_w σ : P.w (m,σ) a = (Z + s.δ v) / factor v.resPrime m
  /-- Clearing Teichmüller representative. -/
  z : P.R
  teich : P.isTeich z
  ne : z ≠ 0
  w i : P.w i z = Z / factor v.resPrime m
  /-- Cleared slope jet t₀+ξ t₁. -/
  t₀ : P.R
  t₁ : P.R
  value : P.AtLeast t₀ ((Z + (s.flag v).c) / factor v.resPrime m)
  deriv : P.AtLeast t₁ ((Z + (s.flag v).d) / factor v.resPrime m)
  alpha τ : P.eta (branch v m τ) ^ 2 ∣ z^2 * P.of (hot s v τ) - a*z
  beta τ : P.eta (branch v m τ) ^ 2 ∣
    z^2 * P.of (cold s v τ) - a*(t₀ + P.xi m * t₁)

namespace Clearing
open Real

private def derivation {p : Nat.Primes} (P : Prism p K) : Jet p.val where
  D x := P.D x
  add x y := by
    rw [show ((x+y:PadicAlgCl p):ℂ_[p]) = _ from map_add (algebraMap _ ℂ_[p]) x y]
    simpa using! P.D_add x y
  mul x y := by
    rw [show ((x*y:PadicAlgCl p):ℂ_[p]) = _ from map_mul (algebraMap _ ℂ_[p]) x y]
    simpa using! P.D_mul x y

private theorem row (s : Input K) (v : FinPlace K) (P : Prism v.resPrime K) :
    ∃ r x : ℂ_[v.resPrime], r ≠ 0 ∧ ‖r‖ ≤ 1 ∧ -log ‖r‖ = s.δ v ∧
      ‖x‖ ≤ exp (-(s.flag v).c) ∧ ‖P.D x‖ ≤ exp (-(s.flag v).d) ∧
      (∀ τ, emb v τ (hot s v τ) = r) ∧
      ∀ τ, emb v τ (cold s v τ) = r*x := by
  let y : Fin 2 → K := fun i => s.x i
  let f := s.flag v
  let e := emb v 1
  have norm_e (x : K) : ‖e x‖ = v.abv x := by simp [e, emb_apply]
  have ne : f.pivot y ≠ 0 := (s.fits v).1
  have k (τ) (i) : emb v τ (s.L (s.slot τ) i) = e (y i) := by
    rw [s.slot_eq]
    simp [emb_apply, e, y]
  refine ⟨e (f.pivot y), e (f.slope y), (map_ne_zero e).mpr ne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_e]; exact (f.abv_pivot_le ..).trans
      (max_le (v.abv_le_one _) (v.abv_le_one _))
  · rw [norm_e]; exact (s.fits v).delta_eq.symm
  · rw [norm_e]; exact (s.fits v).abv_slope
  · exact (s.fits v).der_slope (derivation P)
  · intro τ
    simp [hot, Flag.pivot, k, f]
  · intro τ
    rw [← map_mul, Flag.slope, mul_div_cancel₀ _ ne]
    simp [cold, Flag.cross, k, f]

private theorem atLeast {p : Nat.Primes} (P : Prism p K) {t : P.R} (ht : P.isTeich t)
    (m : ℕ) (σ : K →+* ℂ_[p]) {c : ℝ} (h : ‖P.ev (m,σ) t‖ ≤ exp (-c)) :
    P.AtLeast t (c / factor p m) := by
  refine ⟨ht, fun hn i => ?_⟩
  rw [P.teich_w ht i (m,σ)]
  have he := Real.log_le_log (norm_pos_iff.mpr (P.teich_ne ht hn _)) h
  rw [log_exp, ← neg_le_neg_iff, neg_neg] at he
  exact div_le_div_of_nonneg_right he (factor_pos ..).le

theorem exists_clearing (s : Input K) (v : FinPlace K) (P : Prism v.resPrime K) (m : ℕ) :
    Nonempty (Clearing s v P m) := by
  obtain ⟨r, x, nr, hr, wr, hx, hdx, er, ex⟩ := row s v P
  have hx' : ‖x‖ ≤ 1 := hx.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (s.flag v).c_nonneg))
  obtain ⟨y, hp, hy⟩ := NormedField.exists_norm_lt ℂ_[v.resPrime]
    (lt_min (exp_pos (s.flag v).d) (one_div_pos.mpr (show 0 < 1 + ‖P.D r‖ from by positivity)))
  have ⟨hys, hyr⟩ := le_min_iff.mp hy.le
  let Z := -log ‖y‖
  have hy' : ‖y‖ ≤ 1 := hyr.trans (div_le_self zero_le_one (by simp))
  have ey : ‖y‖ = exp (-Z) := by rw [show -Z = log ‖y‖ from neg_neg _, exp_log hp]
  rw [ey, exp_le_exp] at hys
  have shift : 0 ≤ Z + (s.flag v).d := by linarith only [hys]
  have sm {a : ℂ_[v.resPrime]} {c : ℝ} (ha : ‖a‖ ≤ exp (-c)) :
      ‖y*a‖ ≤ exp (-(Z+c)) := by
    rw [norm_mul, neg_add, exp_add, ← ey]
    exact mul_le_mul_of_nonneg_left ha hp.le
  have hxy : ‖y * P.D x‖ ≤ 1 :=
    (sm hdx).trans (exp_le_one_iff.mpr (neg_nonpos.mpr shift))
  have hry : ‖y * P.D r‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hp.le).trans
      ((le_div_iff₀ (by positivity)).mp hyr)
  let z := P.teich m y
  have ez σ : P.ev (m,σ) z = y := P.ev_teich _ _ _ hy'
  let a := z * P.teich m r + P.xi m * P.teich m (y * P.D r)
  have ea σ : P.ev (m,σ) a = y*r := by
    have e : P.ev (m,σ) (P.xi m) = 0 := (P.ker ..).mpr (P.eta_dvd_xi _)
    unfold a
    rw [map_add, map_mul, map_mul, ez, P.ev_teich _ _ _ hr, e, zero_mul, add_zero]
  have dv τ : P.eta (branch v m τ)^2 ∣ z * P.of (hot s v τ) - a := by
    have he : emb v τ (hot s v τ) = emb v τ (1 : 𝓞 K) * r := by simp [er]
    have := P.clear (branch v m τ) 1 _ r y hr hy' hry he
    rw [map_one, one_mul] at this
    exact this
  let t₀ := z * P.teich m x
  let t₁ := P.teich m (y * P.D x)
  let σ := emb v 1
  have ny := norm_pos_iff.mp hp
  have tz := P.isTeich_teich m y
  refine ⟨⟨Z, neg_nonneg.mpr (log_nonpos hp.le hy'), shift, a,
    fun ρ => by rw [ea]; exact mul_ne_zero ny nr, ?_, z, tz, ?_, ?_, t₀, t₁, ?_, ?_, ?_, ?_⟩⟩
  · intro ρ
    rw [Prism.w, ea, norm_mul, log_mul hp.ne' (norm_ne_zero_iff.mpr nr), neg_add, wr]
    rfl
  · intro h0; exact ny (by rw [← ez σ, h0, map_zero])
  · intro i
    rw [P.teich_w tz i (m,σ), Prism.w, ez]
    rfl
  · refine atLeast _ (P.teich_mul tz (P.isTeich_teich ..)) m σ ?_
    rw [map_mul, ez, P.ev_teich _ _ _ hx']
    exact sm hx
  · refine atLeast _ (P.isTeich_teich ..) m σ ?_
    rw [P.ev_teich _ _ _ hxy]
    exact sm hdx
  · intro τ
    rw [sq z, mul_assoc, mul_comm a, ← mul_sub]
    exact dvd_mul_of_dvd_right (dv τ) _
  · intro τ
    let t := t₀ + P.xi m * t₁
    have h : P.eta (branch v m τ)^2 ∣ z * P.of (cold s v τ) - P.of (hot s v τ) * t :=
      P.clear _ _ _ x y hx' hy' hxy ((ex τ).trans (by rw [← er τ]; rfl))
    have := dvd_add (dvd_mul_of_dvd_right h z) (dvd_mul_of_dvd_left (dv τ) t)
    rw [mul_sub, sub_mul, mul_assoc z (P.of (hot s v τ)), sub_add_sub_cancel,
      ← mul_assoc, ← sq] at this
    exact this

end Clearing
end OAI.NumberTheory.Beal.Jets
