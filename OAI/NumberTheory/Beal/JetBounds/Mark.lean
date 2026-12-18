module

public import OAI.NumberTheory.Beal.JetBounds.Clear
public import OAI.NumberTheory.Beal.JetBounds.Aligned
public import OAI.NumberTheory.Beal.Band
public import OAI.NumberTheory.Beal.JetBounds.Frame
public import OAI.NumberTheory.Beal.JetBounds.Strip
public import OAI.NumberTheory.Beal.Profile.Band
public import OAI.NumberTheory.Beal.Profile.LogHaar
public import OAI.NumberTheory.Beal.Profile.Radial
public import OAI.NumberTheory.Beal.Spectral
public import OAI.NumberTheory.Beal.JetBounds.Separation
public import OAI.NumberTheory.Beal.JetBounds.Bridge
public import OAI.NumberTheory.Beal.Asymptotic
public import OAI.NumberTheory.Beal.Cone.Sector
public import OAI.NumberTheory.Beal.JetBounds.FullRank
public import OAI.NumberTheory.Beal.JetBounds.Jet
public import OAI.NumberTheory.Beal.Jets.Prism
public import OAI.NumberTheory.Beal.ProbeCalculus.Definitions
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws
public import OAI.NumberTheory.Beal.ProbeCalculus.Series
public import OAI.NumberTheory.Beal.Residue
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import OAI.NumberTheory.Transcendence.Arith.Place.FixedEmbedding
public import OAI.NumberTheory.Transcendence.Tensor.Price

section
-- merged from OAI.NumberTheory.Beal.JetBounds.Optimization

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open Filter MeasureTheory Spectral Profile

variable {p : Nat.Primes} {D : Band}

structure Design (b : Budget p) (D : Band) (m : ℕ) (f : Flag) (A U Z H B : ℝ) where
  /-- Hot profile. -/
  g : Strip b
  h₁ : Strip b
  h₂ : Strip b
  /-- Extra profile on β. -/
  extra : Strip b
  /-- Its free part. -/
  free : Strip b
  high : g.High D H
  target : Strip.rect b D U ≤ g.tilt (2*Z / factor p m)
  order : h₂ ≤ h₁
  shorter : h₁ ≤ g.tilt B
  free_le : free ≤ extra
  cold : free.Ceil (A - f.w/2)
  alpha : (h₁.tilt (Z / factor p m)).Ceil (A + f.w/2)
  beta₁ : h₁.tilt ((Z+f.c) / factor p m) ≤ extra
  beta₂ : (h₂.tilt ((Z+f.c) / factor p m)).Ceil (A - f.w/2)
  deriv : h₂.tilt ((Z+f.d) / factor p m) ≤ extra
  net : 2*g.area - (h₁.area+h₂.area) + (extra.area-free.area) =
    2*(U-A)*D.len + 2*Z / factor p m * D.width - f.psi (tile p D m)

namespace Strip
open scoped Classical

variable {b : Budget p} {g h : Strip b} {t : ℝ}

theorem On.le (hg : g.On D) (hle : ∀ r ∈ D, g r ≤ h r) : g ≤ h :=
  fun r => if hr : r ∈ D then hle r hr else (hg hr).trans_le (h.nonneg _)

theorem On.ceil' (hg : g.On D) (ht : 0 ≤ t) (hle : ∀ r ∈ D, g r ≤ t) : g.Ceil t :=
  fun r _ => if hr : r ∈ D then hle r hr else (hg hr).trans_le ht

theorem On.tilt_le (hg : g.On D) (ht : 0 ≤ t) (hle : ∀ r ∈ D, g r ≤ h r + t/r) :
    g.tilt t ≤ h :=
  (hg.of_le (g.tilt_le t)).le fun r hr => by
    rw [tilt_apply g ht (D.mem_pos hr)]
    exact max_le (h.nonneg _) (sub_le_iff_le_add.mpr (hle r hr))

theorem On.le_tilt (hg : g.On D) (ht : 0 ≤ t) (hle : ∀ r ∈ D, g r ≤ h r - t/r) :
    g ≤ h.tilt t :=
  hg.le fun r hr => by
    rw [tilt_apply h ht (D.mem_pos hr)]
    exact le_max_of_le_right (hle r hr)

theorem On.ceil_tilt (hg : g.On D) (ht : 0 ≤ t) {v} (hv : 0 ≤ v)
    (hle : ∀ r ∈ D, g r ≤ v + t/r) : (g.tilt t).Ceil v := by
  apply (hg.of_le (g.tilt_le t)).ceil' hv
  intro r hr
  rw [tilt_apply g ht (D.mem_pos hr)]
  exact max_le hv (sub_le_iff_le_add.mpr (hle r hr))

theorem exists_band (φ : ℝ → ℝ) (hm : Measurable φ) (hn : ∀ r ∈ D, 0 ≤ φ r)
    (he : ∀ r ∈ D, r * φ r ≤ b.energy) :
    ∃ g : Strip b, g.On D ∧ ∀ r ∈ D, g r = φ r := by
  let x := (D : Set ℝ).indicator φ
  have inD {r} (hr : r ∈ D) : x r = φ r := Set.indicator_of_mem hr _
  have outD {r} (hr : r ∉ D) : x r = 0 := Set.indicator_of_notMem hr _
  refine ⟨⟨x, ?_, ?_, fun hr => outD (fun hd => (D.mem_pos hd).not_ge hr)⟩,
    (fun _ => outD), fun _ => inD⟩
  · refine D.isBand.window (hm.indicator D.measurableSet) (fun _ _ => outD)
      (fun r hr => (hn r hr).trans_eq (inD hr).symm) (b.energy / D.lo) ?_
    intro r hr
    rw [inD hr, le_div_iff₀' D.pos]
    exact (mul_le_mul_of_nonneg_right hr.1 (hn r hr)).trans (he r hr)
  · intro r _
    by_cases hr : r ∈ D
    · rw [inD hr]; exact he _ hr
    · rw [outD hr, mul_zero]; exact b.pos.le

end Strip

/-- Filter of sufficiently large budgets. -/
def ample (p : Nat.Primes) : Filter (Budget p) :=
  .comap (fun b => (b.energy, b.shifts, b.n)) atTop

theorem ample_ge (p : Nat.Primes) (E : ℝ) (m n : ℕ) :
    ∀ᶠ b in ample p, E ≤ b.energy ∧ m ≤ b.shifts ∧ n ≤ b.n :=
  ⟨_, eventually_ge_atTop (E,m,n), le_rfl⟩

theorem ample_energy (p : Nat.Primes) (E : ℝ) :
    ∀ᶠ b in ample p, E ≤ b.energy := (ample_ge p E 0 0).mono fun _ h => h.1

theorem ample_shifts (p : Nat.Primes) (m : ℕ) :
    ∀ᶠ b in ample p, m ≤ b.shifts := (ample_ge p 0 m 0).mono fun _ h => h.2.1

theorem ample_rect (p : Nat.Primes) (D : Band) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ b in ample p, (Strip.rect b D t).Flat D t :=
  (ample_energy p _).mono (fun _ => Strip.rect_flat ht)

namespace Design

/-- Pointwise optimization: second-layer profile fitting under all
three constraints. After the extra first-layer profile has been paid
for, it contributes exactly the spectral gain density plus a shift. -/
private theorem optimum {a w c d z : ℝ} (hw : 0 ≤ w) (ha : w/2 ≤ a)
    (hc : 0 ≤ c) (hz : 0 ≤ z) (hd : 0 ≤ z+d) :
    let l := a - w/2
    let h := a + w/2
    let u := max l (h-c)
    let v := u + z + min w (min (2*c-w) d)
    0 ≤ v ∧ v ≤ h + z ∧ v ≤ l + (z+c) ∧ v ≤ u + (z+d) := by
  intro l h u v
  have : l = a-w/2 := rfl
  have : h = a+w/2 := rfl
  have hw' := min_le_left w (min (2*c-w) d)
  have hd' := (min_le_right w _).trans (min_le_right (2*c-w) d)
  have hc' := (min_le_right w _).trans (min_le_left (2*c-w) d)
  refine ⟨?_, ?_, ?_, by unfold v; linarith only [hd']⟩
  · have hl : l ≤ u := le_max_left ..
    have hh : h-c ≤ u := le_max_right ..
    unfold v
    rw [← sub_le_iff_le_add', le_min_iff, le_min_iff]
    constructor
    · linarith
    constructor <;> linarith
  · unfold v u
    rw [← le_sub_iff_add_le, ← le_sub_iff_add_le, max_le_iff]
    constructor <;> linarith
  · unfold v u
    rw [← le_sub_iff_add_le, ← le_sub_iff_add_le, max_le_iff]
    constructor <;> linarith

private theorem integrate {b : Budget p} {g h k u w : Strip b}
    (og : g.On D) (oh : h.On D) (ok : k.On D) (ou : u.On D) (ow : w.On D)
    (f : Flag) {q : ℝ} (hq : 0 < q) {a c : ℝ}
    (eq : ∀ r ∈ D, a + c*r⁻¹ - (2*g r - (h r + k r) + (u r-w r)) =
      density f (q*r)) :
    2*g.area - (h.area+k.area) + (u.area-w.area) =
      a*D.len + c*D.width - f.psi (D.scale q hq) := by
  let F : ℝ → ℝ := fun r => 2*g r - (h r + k r) + (u r-w r)
  have h₂ := (g.integral.const_mul 2).sub (h.integral.add k.integral)
  have h₃ := u.integral.sub w.integral
  have hF : IntegrableOn F D logHaar := (h₂.add h₃).integrableOn
  have he : 2*g.area - (h.area+k.area) + (u.area-w.area) = ∫ r in D, F r ∂logHaar := by
    erw [og.area_eq, oh.area_eq, ok.area_eq, ou.area_eq, ow.area_eq,
      ← integral_const_mul,
      ← integral_add h.integral.integrableOn k.integral.integrableOn,
      ← integral_sub (g.integral.const_mul 2).integrableOn
        (h.integral.add k.integral).integrableOn,
      ← integral_sub u.integral.integrableOn w.integral.integrableOn,
      ← integral_add h₂.integrableOn h₃.integrableOn]
    rfl
  have ha : IntegrableOn (fun _ => a) D logHaar := integrableOn_const D.logHaar_lt_top.ne
  have hc := D.integrable_inv.const_mul c
  have hnet : (∫ r in D, a + c*r⁻¹ - F r ∂logHaar) = f.psi (D.scale q hq) :=
    (setIntegral_congr_fun D.measurableSet eq).trans (psi_scale ..).symm
  rw [he, ← hnet]
  have hi : IntegrableOn (fun r => a + c*r⁻¹) D logHaar := ha.add hc
  rw [integral_sub hi hF, integral_add ha hc, setIntegral_const, D.logHaar_real, smul_eq_mul,
    integral_const_mul, D.integral_inv, mul_comm D.len, sub_sub_cancel]

theorem eventually (p : Nat.Primes) (D : Band) (m : ℕ) (f : Flag)
    {A Z : ℝ} (hA : f.w/2 ≤ A) (hz : 0 ≤ Z) (hd : 0 ≤ Z+f.d) (H : ℝ) {B} (hB : 0 ≤ B) :
    ∀ᶠ U in atTop, ∀ᶠ b in ample p, Nonempty (Design b D m f A U Z H B) := by
  let lo := A-f.w/2
  let hi := A+f.w/2
  have hlo : 0 ≤ lo := sub_nonneg.mpr hA
  have hlh : lo ≤ hi := by unfold lo hi; linarith only [f.w_nonneg]
  have hhi := hlo.trans hlh
  let q := factor p m
  have hq : 0 < q := factor_pos ..
  filter_upwards [eventually_ge_atTop (H / D.lo), eventually_ge_atTop (hi + B/D.lo)]
    with U hU hgap
  have le : hi ≤ U :=
    (le_add_of_nonneg_right (div_nonneg hB D.pos.le)).trans hgap
  have pos := hhi.trans le
  let c := 2*Z/q
  have hc : 0 ≤ c := by unfold c; positivity
  filter_upwards [ample_energy p (D.hi*U+c), ample_rect p D pos, ample_rect p D hlo]
    with b he ht hfree
  let hot (r : ℝ) := U + c/r
  have peak {r} (hr : r ∈ D) : U ≤ hot r :=
    le_add_of_nonneg_right (div_nonneg hc (D.mem_pos hr).le)
  have create (φ : ℝ → ℝ) (hm : Measurable φ) (hn : ∀ r ∈ D, 0 ≤ φ r)
      (hle : ∀ r ∈ D, φ r ≤ hot r) :=
    Strip.exists_band (b := b) φ hm hn fun r hr => by
      have hp := D.mem_pos hr
      refine (mul_le_mul_of_nonneg_left (hle r hr) hp.le).trans (le_trans ?_ he)
      unfold hot; rw [mul_add, mul_div_cancel₀ _ hp.ne']
      exact add_le_add (mul_le_mul_of_nonneg_right hr.2.le pos) le_rfl
  obtain ⟨g, og, vg⟩ := create hot (by unfold hot; fun_prop)
    (fun _ hr => pos.trans (peak hr)) (fun _ _ => le_rfl)
  let first r := hi + Z/q/r
  have gap {r} (hr : r ∈ D) : first r ≤ hot r - B/r := by
    have h₁ : hi ≤ U - B/r :=
      le_sub_iff_add_le.mpr ((add_le_add le_rfl
        (div_le_div_of_nonneg_left hB D.pos hr.1)).trans hgap)
    unfold hot; rw [add_sub_right_comm]
    refine add_le_add h₁ ?_
    have hr' := D.mem_pos hr
    unfold c
    gcongr
    linarith only [hz]
  have first_le {r} (hr : r ∈ D) : first r ≤ hot r :=
    (gap hr).trans (sub_le_self _ (div_nonneg hB (D.mem_pos hr).le))
  obtain ⟨h, oh, vh⟩ := create first (by unfold first; fun_prop)
    (fun _ hr => by unfold first; have := D.mem_pos hr; positivity)
    (fun _ => first_le)
  let ask r := max lo (hi - f.c/q/r)
  have mq : Measurable ask := by unfold ask; fun_prop
  have fc {r} (hr : r ∈ D) : 0 ≤ f.c/q/r :=
    div_nonneg (div_nonneg f.c_nonneg hq.le) (D.mem_pos hr).le
  obtain ⟨u, ou, vu⟩ := create ask mq (fun _ _ => le_max_of_le_left hlo)
    (fun _ hr => (max_le hlh (sub_le_self _ (fc hr))).trans (le.trans (peak hr)))
  let last r := ask r + Z/q/r + density f (q*r)
  have ok {r} (hr : r ∈ D) :
      0 ≤ last r ∧ last r ≤ first r ∧ last r ≤ lo + ((Z+f.c)/q/r) ∧
        last r ≤ ask r + ((Z+f.d)/q/r) := by
    simp only [last, density, div_mul_eq_div_div, mul_div_assoc, add_div]
    have hp := D.mem_pos hr
    exact optimum f.w_nonneg hA (fc hr) (z := Z/q/r) (d := f.d/q/r) (by positivity)
      (by rw [← add_div, ← add_div]; positivity)
  obtain ⟨k, ok', vk⟩ := create last (by unfold last density; fun_prop)
    (fun _ hr => (ok hr).1) (fun _ hr => (ok hr).2.1.trans (first_le hr))
  have cz := div_nonneg (add_nonneg hz f.c_nonneg) hq.le
  refine ⟨⟨g, h, k, u, _, ⟨og, ?_⟩, ?_, ?_, ?_, ?_, hfree.ceil, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro r hr
    rw [vg _ hr]
    exact ((div_le_iff₀' D.pos).mp hU).trans (mul_le_mul hr.1 (peak hr) pos (D.mem_pos hr).le)
  · apply ht.onBand.le_tilt hc
    intro r hr
    rw [ht.of_mem hr, vg _ hr]; exact (add_sub_cancel_right ..).ge
  · apply ok'.le; intro r hr
    rw [vk _ hr, vh _ hr]; exact (ok hr).2.1
  · apply oh.le_tilt hB; intro r hr
    rw [vh _ hr, vg _ hr]; exact gap hr
  · apply hfree.onBand.le; intro r hr
    rw [hfree.of_mem hr, vu _ hr]; exact le_max_left ..
  · exact oh.ceil_tilt (div_nonneg hz hq.le) hhi (fun _ hr => (vh _ hr).le)
  · apply oh.tilt_le cz; intro r hr
    rw [vh _ hr, vu _ hr]
    change hi + Z/q/r ≤ ask r + (Z+f.c)/q/r
    rw [add_div Z, add_div, add_comm (Z/q/r), ← add_assoc, add_le_add_iff_right]
    exact sub_le_iff_le_add.mp (le_max_right ..)
  · exact ok'.ceil_tilt cz hlo (fun _ hr => (vk _ hr).trans_le (ok hr).2.2.1)
  · apply ok'.tilt_le (div_nonneg hd hq.le); intro r hr
    rw [vk _ hr, vu _ hr]; exact (ok hr).2.2.2
  · apply integrate og oh ok' ou hfree.onBand f hq
    intro r hr
    rw [vg _ hr, vh _ hr, vk _ hr, vu _ hr, hfree.of_mem hr]
    unfold hot first last hi lo c q
    ring

end Design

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

/-! ## Preliminaries -/

instance ample_neBot (p : Nat.Primes) : (ample p).NeBot :=
  comap_neBot fun _ h => by
    obtain ⟨⟨E, m, n⟩, h⟩ := mem_atTop_sets.mp h
    obtain ⟨b, hb⟩ := exists_budget p E m n
    exact ⟨b, h _ hb⟩

theorem double_finset {α β γ : Type*} {l : Filter α} {l' : Filter β} {d : Finset γ}
    {R : α → β → γ → Prop}
    (h : ∀ i ∈ d, ∀ᶠ a in l, ∀ᶠ b in l', R a b i) :
    ∀ᶠ a in l, ∀ᶠ b in l', ∀ i ∈ d, R a b i := by
  simpa only [eventually_all_finset]

variable {I : Sector}

theorem cap_tuple {α X : Type} [Fintype α] [AddCommGroup X] [Finite X]
    (Q : α → BProbe L I (fun _ => X)) :
    (Finset.univ.sup (fun i => (Q i).pull
      (fun _ => Pi.evalAddMonoidHom (fun _ => X) i))).cap =
      ∑ i, (Q i).cap := by
  apply le_antisymm ((cap_finset_sup_le ..).trans (Finset.sum_le_sum fun _ _ => cap_pull_le ..))
  rw [← scale_le u I, map_sum, scale_cap]
  simp_rw [scale_cap]
  rw [← Probe.len_pi (X := fun (_ : α) _ => X)]
  apply Probe.len_mono
  refine Probe.le_iff.mpr fun W x hx => World.has_pi.mpr fun i => ?_
  exact (has_pull.mp (hx.mono (raw_mono (Finset.le_sup
    (f := fun i => (Q i).pull (fun _ => Pi.evalAddMonoidHom (fun _ => X) i))
    (Finset.mem_univ i))))).2

abbrev Budget.alphabet {p : Nat.Primes} (b : Budget p) (K : Type) [Field K] :=
  ModO K (p.val ^ b.n)

variable (F : Fold v.resPrime s.band)

/-! ## Marker -/

namespace Frame

variable (T : Frame L P b)

def entry (i : s.Rows) (k) : (s.Rows → b.alphabet K) →+ T.X k :=
  (T.lit k).comp (Pi.evalAddMonoidHom _ i)

/-- Marker of depth j. A profile for each folded piece. -/
def mark (I : Sector) (j : ℕ) (g : Band → Strip b) :
    BProbe L I (fun _ => s.Rows → b.alphabet K) :=
  F.parts.sup fun D =>
    (F.shifts D).sup fun m =>
      Finset.univ.sup fun τ =>
        (T.jet I (branch v m τ) j (g D)).pull (T.entry (s.slot τ))

theorem mark_le {j : ℕ} {g : Band → Strip b} {Q} :
    T.mark F I j g ≤ Q ↔
      ∀ D ∈ F.parts, ∀ m ∈ F.shifts D, ∀ τ,
        (T.jet I (branch v m τ) j (g D)).pull (T.entry (s.slot τ)) ≤ Q := by
  simp [mark, Finset.sup_le_iff]

end Frame

/-! ## Regrouping by rows -/

namespace Fold

/-- Channels occupying a row on a folded piece. -/
def group (D : Band) (i : s.Rows) : Finset (ℕ × Gal(K/ℚ)) :=
  ((F.shifts D) ×ˢ Finset.univ).filter fun k => s.slot k.2 = i

theorem group_mem {D : Band} {i : s.Rows} {k} :
    k ∈ F.group D i ↔ k.1 ∈ F.shifts D ∧ s.slot k.2 = i := by simp [group]

theorem group_card [IsGalois ℚ K] (D : Band) :
    ∑ i, ((F.group D i).card : ℝ) =
      (F.shifts D).card * (Module.finrank ℚ K : ℝ) := by
  simpa [group, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank] using
    Finset.sum_fiberwise ((F.shifts D) ×ˢ Finset.univ)
      (fun k => s.slot k.2) (fun _ => (1:ℝ))

def channel (v : FinPlace K) (k : ℕ × Gal(K/ℚ)) : Slot v.resPrime K :=
  branch v k.1 k.2

theorem channel_inj (v : FinPlace K) : Function.Injective (channel v) :=
  fun _ _ he =>
    let h := congrArg Prod.fst he
    Prod.ext h (emb_inj v (congrArg Prod.snd he))

def collisions (P : Prism v.resPrime K) (D : Band) (i : s.Rows) : ℝ :=
  letI : LinearOrder (ℕ × Gal(K/ℚ)) := IsWellOrder.linearOrder WellOrderingRel
  P.contacts (F.group D i) (channel v)

/-- Contact loss at scale 1, depth 1. -/
def loss (P : Prism v.resPrime K) : ℝ :=
  ∑ D ∈ F.parts, D.width * ∑ i, F.collisions P D i

theorem loss_nonneg (P : Prism v.resPrime K) : 0 ≤ F.loss P := by
  let : LinearOrder (ℕ × Gal(K/ℚ)) := IsWellOrder.linearOrder WellOrderingRel
  exact Finset.sum_nonneg fun D _ => mul_nonneg D.width_pos.le
    (Finset.sum_nonneg fun i _ => P.contacts_nonneg (F.group D i) (channel v))

end Fold

namespace Frame

variable (T : Frame L P b)

def batch (I : Sector) (j : ℕ) (g : Band → Strip b) (D : Band) (i : s.Rows) :
    BProbe L I T.X :=
  T.joint I j (F.group D i) (Fold.channel v) (g D)

theorem regroup (I : Sector) (j : ℕ) (g : Band → Strip b) :
    T.mark F I j g =
      Finset.univ.sup fun i =>
        ((F.parts.sup (fun D => T.batch F I j g D i)).pull T.lit).pull
          (fun _ => Pi.evalAddMonoidHom _ i) := by
  apply eq_of_forall_ge_iff
  intro Q
  simp only [mark_le, pull_pull, batch, joint, pull_finset_sup, Finset.sup_le_iff,
    Finset.mem_univ, true_implies, F.group_mem]
  constructor
  · rintro h _ D hd ⟨m,τ⟩ ⟨hm, rfl⟩
    exact h D hd m hm τ
  · exact fun h D hd m hm τ => h _ D hd (m, τ) ⟨hm, rfl⟩

end Frame

/-! ## Height and budget thresholds -/

namespace Fold

structure Active (P : Prism v.resPrime K) (j : ℕ) (g : Band → Strip b)
    (t x : ℝ) (hx : 0 < x) : Prop where
  pos : 0 ≤ t
  shifts_ok D : D ∈ F.parts → ∀ m ∈ F.shifts D, m ≤ b.shifts
  flat D : D ∈ F.parts → (g D).Flat (D.scale x hx) t
  high D : D ∈ F.parts → ∀ i, (g D).High (D.scale x hx) ((j:ℝ)^2 * F.collisions P D i)

theorem eventually_active (P : Prism v.resPrime K) (j : ℕ) (x : ℝ) (hx : 0 < x) :
    ∀ᶠ t in atTop, ∀ᶠ b in ample v.resPrime,
      F.Active P j (fun D => Strip.rect b (D.scale x hx) t) t x hx := by
  have h : ∀ᶠ t in atTop, ∀ D ∈ F.parts, ∀ i,
      (j:ℝ)^2 * F.collisions P D i / (D.scale x hx).lo ≤ t := by
    simp only [eventually_all_finset]
    exact fun _ _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop 0, h] with t ht h
  have flat : ∀ᶠ b in ample v.resPrime, ∀ D ∈ F.parts,
      (Strip.rect b (D.scale x hx) t).Flat (D.scale x hx) t :=
    (eventually_all_finset _).mpr fun _ _ => ample_rect _ _ ht
  have sh : ∀ᶠ b in ample v.resPrime, ∀ D ∈ F.parts, ∀ m ∈ F.shifts D, m ≤ b.shifts := by
    simp only [eventually_all_finset]
    exact fun _ _ _ _ => ample_shifts ..
  filter_upwards [sh, flat] with b hsh hf
  refine ⟨ht, hsh, hf, fun D hd i => ⟨(hf D hd).onBand, fun r hr => ?_⟩⟩
  rw [(hf D hd).of_mem hr]
  exact ((div_le_iff₀' (D.scale x hx).pos).mp (h D hd i)).trans
    (mul_le_mul_of_nonneg_right hr.1 ht)

end Fold

variable {F} {j : ℕ} {g : Band → Strip b} {t x : ℝ} {hx : 0 < x}

namespace Fold.Active
variable (a : F.Active P j g t x hx)
include a

theorem separated : (F.parts : Set Band).Pairwise fun D E => Disjoint (g D) (g E) :=
  fun D hd E he ne =>
    (a.flat D hd).onBand.disjoint (a.flat E he).onBand
      (Set.disjoint_left.mpr fun _ hr hr' =>
        Set.disjoint_left.mp (F.disjoint hd he ne)
          ((D.mem_scale _ _).mp hr) ((E.mem_scale _ _).mp hr'))

theorem bound (D) (hd : D ∈ F.parts) :
    g D ≤ Strip.rect b ((base v.resPrime s.band).scale x hx) t := by
  refine (Strip.le_rect a.pos).mpr ⟨(a.flat D hd).onBand.mono ?_, (a.flat D hd).ceil⟩
  exact fun _ hr => (Band.mem_scale ..).mpr (F.sub D hd ((D.mem_scale ..).mp hr))

theorem simple : (F.parts.sup g).Simple := by
  refine ⟨(base v.resPrime s.band).scale x hx, ?_,
    ((Strip.le_rect a.pos).mp (Finset.sup_le a.bound)).1⟩
  exact mul_left_comm ..

end Fold.Active

/-! ## Capacity -/

namespace Frame

variable (T : Frame L P b)
variable (a : F.Active P j g t x hx)
include a

theorem sum_batch (I : Sector) :
    (T.mark F I j g).cap = ∑ D ∈ F.parts, ∑ i, (T.batch F I j g D i).cap := by
  rw [regroup, cap_tuple, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have le (D) (_ : D ∈ F.parts) : T.batch F I j g D i ≤ T.F I (g D) :=
    T.joint_le ..
  rw [T.cap_lit a.simple (T.le_F_sup _ _ le)]
  exact T.additive_split _ _ le a.separated

theorem cap_batch (I : Sector) (hj₀ : 1 ≤ j) (hj : j ≤ 2)
    (D) (hd : D ∈ F.parts) (i : s.Rows) :
    (T.batch F I j g D i).cap =
      (j:ℝ) * (F.group D i).card * (D.len * t : ℝ)
      - ((j:ℝ)^2 / x) * (D.width * F.collisions P D i) := by
  let : LinearOrder (ℕ × Gal(K/ℚ)) := IsWellOrder.linearOrder WellOrderingRel
  have high : (g D).High (D.scale x hx)
      ((j:ℝ)^2 * P.contacts (F.group D i) (Fold.channel v)) :=
    a.high D hd i
  rw [batch, T.cap_joint I
      (fun k hk => a.shifts_ok D hd _ ((F.group_mem).mp hk).1)
      (Fold.channel_inj v).injOn hj₀ hj high,
    (a.flat D hd).area, Band.len_scale, Band.width_scale, Fold.collisions]
  ring

theorem cap_mark [IsGalois ℚ K] (I : Sector) (hj₀ : 1 ≤ j) (hj : j ≤ 2) :
    (T.mark F I j g).cap =
      (j:ℝ) * Module.finrank ℚ K * s.band.len * t - ((j:ℝ)^2 / x) * F.loss P := by
  rw [T.sum_batch a, ← F.sum_len', Finset.mul_sum, Finset.sum_mul, Fold.loss,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun D hd => ?_
  simp_rw [T.cap_batch a I hj₀ hj D hd]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, F.group_card,
    ← Finset.mul_sum, ← Finset.mul_sum]
  ring

end Frame
end OAI.NumberTheory.Beal.Jets
