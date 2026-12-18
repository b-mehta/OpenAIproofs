module

public import OAI.NumberTheory.Beal.JetBounds.Jet
public import OAI.NumberTheory.Beal.Asymptotic
public import OAI.NumberTheory.Beal.Band
public import OAI.NumberTheory.Beal.Cone.Environment
public import OAI.NumberTheory.Beal.Cone.Sector
public import OAI.NumberTheory.Beal.JetBounds.Frame
public import OAI.NumberTheory.Beal.JetBounds.FullRank
public import OAI.NumberTheory.Beal.JetBounds.Strip
public import OAI.NumberTheory.Beal.Jets.Prism
public import OAI.NumberTheory.Beal.ProbeCalculus.Definitions
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws
public import OAI.NumberTheory.Beal.ProbeCalculus.Series
public import OAI.NumberTheory.Beal.Profile.Band
public import OAI.NumberTheory.Beal.Residue
public import OAI.NumberTheory.Transcendence.Tensor.Price
public import OAI.NumberTheory.Beal.JetBounds.Requests
public import OAI.NumberTheory.Beal.JetBounds.Separation
public import OAI.NumberTheory.Beal.Cut
public import OAI.NumberTheory.Beal.JetBounds.Bridge
public import OAI.NumberTheory.Beal.JetBounds.JetLaws
public import OAI.NumberTheory.Beal.JetBounds.Lower
public import OAI.NumberTheory.Beal.JetBounds.MarkerReadings
public import OAI.NumberTheory.Beal.Packet
public import OAI.NumberTheory.Beal.Profile.Rules
public import OAI.NumberTheory.Beal.ScaledModel
public import OAI.NumberTheory.Beal.ScaledModel.Series
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import OAI.NumberTheory.Transcendence.Arith.Place.FixedEmbedding
public import OAI.NumberTheory.Beal.JetBounds.Lowering
public import OAI.NumberTheory.Beal.Angle
public import OAI.NumberTheory.Beal.ScaledModel.ProfileRealization

section
-- merged from OAI.NumberTheory.Beal.JetBounds.Sweep

section
-- merged from OAI.NumberTheory.Beal.JetBounds.Tile

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K]

variable {I : Sector} {t : ℝ}

namespace ProbeCalculus.BProbe

variable {X Y : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
variable (g : ∀ i, Y i → X i)

theorem read_bot : (⊥ : BProbe L I X).read g = ⊥ := by
  rw [read, raw_bot, Probe.read_tap atom_typed, Read.tap_zero]

theorem read_sup (P Q : BProbe L I X) : (P ⊔ Q).read g = P.read g ⊔ Q.read g :=
  Probe.read_sup atom_typed ..

theorem read_finset_sup {α : Type*} (S : Finset α) (p : α → BProbe L I X) :
    (S.sup p).read g = S.sup (fun i => (p i).read g) :=
  through_sup (fun p => read p g) (read_sup g) (read_bot g) ..

theorem cost_read_sub (P Q : BProbe L I X) :
    (P.read g).cost - (Q.read g).cost ≤ scale u I (P.defect Q) := by
  rw [sub_le_iff_le_add', scale_defect]
  exact (Probe.read_ub atom_typed ..).cost

theorem cost_read_le (P : BProbe L I X) : (P.read g).cost ≤ scale u I P.cap := by
  simpa only [read_bot, Read.cost_bot, sub_zero, defect_bot] using cost_read_sub g P ⊥

theorem cost_read_eq_of_le {P Q : BProbe L I X} (h : P ≤ Q)
    (he : (Q.read g).cost = scale u I Q.cap) :
    (P.read g).cost = scale u I P.cap :=
  (cost_read_le ..).antisymm (by
    simpa only [he, defect_of_ge h, map_sub, sub_le_sub_iff_left] using cost_read_sub g Q P)

/-- Paying above a tap floor is equivalent to paying for the cooled probe. -/
theorem raise_cool (P : BProbe L I X) (ht : 0 ≤ t) :
    ((P.cool t).read g).raise t =
      (Read.tap (up t) (fun _ => id)) ⊔ P.read g := by
  refine Read.ext fun W y hy => ?_
  have yt := (World.assigns_atom.mp hy).1
  rw [World.sees_sup, World.sees_tap, sees_read, and_iff_right hy, and_iff_right hy,
    World.sees_raise ht, sees_read, World.assigns_atom, World.shift_typed,
    and_iff_right yt, World.shift_at, zero_sub, neg_neg, raw_cool P ht, World.has_sup,
    World.has_shift, World.has_tap, World.shift_typed, World.shift_at, zero_sub, neg_neg]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, yt.map g, h.1.map g⟩⟩

end ProbeCalculus.BProbe

namespace Jets

variable {b : Budget p}

/-- Read cost saturation extends from tiny rectangles. -/
theorem Curved.cost_sat {X Y : ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)] {A : Strip b → BProbe L I X}
    (h : Curved A) (c : ℝ) (hc : ∀ g, (A g).cap = c * g.area)
    (y : ∀ i, Y i → X i)
    {E : ℝ} (hE : 0 < E)
    (tiny : ∀ (g : Strip b) {D t}, Period p D → g.Flat D t → g.Low E →
      ((A g).read y).cost = scale u I (A g).cap)
    {g : Strip b} (hs : g.Simple) : ((A g).read y).cost = scale u I (A g).cap := by
  obtain ⟨D, hd, ho⟩ := hs
  obtain ⟨f, k, t, _, _, ht, chord, hf, hl⟩ := Strip.reflect ho hE
  have eq : ((A k).read y).cost =
      (1-t) • scale u I (A f).cap + t • scale u I (A g).cap := by
    rw [tiny k hd hf hl, hc, hc, hc, ← map_smul, ← map_smul, ← map_add,
      chord.area, smul_eq_mul, smul_eq_mul]
    congr 1
    ring
  apply (cost_read_le ..).antisymm
  by_contra! lt
  exact lt_irrefl _ <| calc
    ((A k).read y).cost ≤
        (1-t) • ((A f).read y).cost + t • ((A g).read y).cost :=
      (h chord y).cost chord.1
    _ < ((A k).read y).cost := by
      rw [eq]
      exact add_lt_add_of_le_of_lt
        (smul_le_smul_of_nonneg_left (cost_read_le ..) (sub_nonneg.mpr chord.1.2))
        (smul_lt_smul_of_pos_left lt ht)

namespace Frame

variable [NumberField K] {P : Prism p K} (T : Frame L P b)
variable {m j : ℕ} {g : Strip b}

/-- Saturation on lifted tiles. -/
theorem cost_tile (hm : m ≤ b.shifts) (hj : j ≤ 2)
    (y : ModO K (p.val ^ j) → 𝓞 K) (hy : ∀ x, modO _ (y x) = x)
    (hs : g.Simple) {A : BProbe L I T.X} (ha : A ≤ T.block I m j g) :
    ((A.pull T.lit).read (fun _ x => modO _ (y x))).cost = scale u I A.cap := by
  rw [read_pull]
  refine cost_read_eq_of_le _ ha ?_
  have curved : Curved (T.block I m j) := Curved.pull (T.interp_F I) _
  refine Curved.cost_sat curved (j * Module.finrank ℚ K)
    (fun f => (T.cap_block I hm hj f).trans (mul_assoc ..).symm)
    _ (threshold_pos p m) ?_ hs
  intro f D t hd hf hl
  have jb : j ≤ b.n := by have := b.big; omega
  have e (i : ι) : (fun x => down (pow_dvd_pow p.val jb) i (modO _ (y x))) = id :=
    funext fun x => (down_modO ..).trans (hy x)
  rw [← read_pull, T.lit_block I hd hf hl jb, read_pull, funext e,
    cost_read_id, cap_tap_prime K p j hf.1, T.cap_block I hm hj,
    hf.area, hd.len]

end Frame
end Jets
end OAI.NumberTheory.Beal
end
end

end

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

section

variable {p : Nat.Primes}

/-! ## Rectangles -/

variable {κ : ℝ} {D B : Band} {t u H : ℝ}
variable {b : Budget p} {g : Strip b}

theorem Strip.Flat.cool (hf : g.Flat D t) {d : ℝ} (hd : 0 ≤ d) :
    (g.cool d).Flat D (max (t-d) 0) := by
  refine ⟨le_max_right .., fun r _ => ?_⟩
  rw [g.cool_apply hd]
  by_cases hr : r ∈ D
  · rw [hf.of_mem hr, D.up_of_mem _ _ hr, max_eq_right (le_max_right ..), max_comm]
  · rw [hf.onBand hr, D.up_of_notMem _ _ hr, max_eq_left (sub_nonpos.mpr hd)]

theorem Strip.cool_mono {f g : Strip b} (h : f ≤ g) {d : ℝ} (hd : 0 ≤ d) :
    f.cool d ≤ g.cool d := by
  intro r
  rw [f.cool_apply hd, g.cool_apply hd]
  exact max_le_max le_rfl (sub_le_sub_right (h r) _)

/-- Energy requirement for height H on an absolute band. -/
def need (κ : ℝ) (B : Band) (H : ℝ) := κ⁻¹ * B.hi * H

/-- Chart for taking rectangles in a simple absolute band. -/
structure Chart (b : Budget p) (κ : ℝ) (B : Band) (H : ℝ) : Prop where
  pos : 0 < κ
  short : B.hi ≤ p.val * B.lo
  height : 0 ≤ H
  room : need κ B H ≤ b.energy

namespace Chart
variable (C : Chart b κ B H)

def rel (C : Chart b κ B H) (D : Band) : Band := D.scale _ (inv_pos.mpr C.pos)

theorem mem {r : ℝ} : r ∈ C.rel D ↔ κ*r ∈ D := by
  rw [rel, Band.mem_scale, div_inv_eq_mul, mul_comm]

theorem rel_mono : Monotone C.rel :=
  fun _ _ h _ hr => C.mem.mpr (h (C.mem.mp hr))

theorem simple (h : g.On (C.rel B)) : g.Simple :=
  h.simple (by
    rw [rel, Band.hi_scale, Band.lo_scale, mul_left_comm (p.val:ℝ)]
    exact mul_le_mul_of_nonneg_left C.short (inv_pos.mpr C.pos).le)

@[simp] theorem len : (C.rel D).len = D.len := Band.len_scale ..

def rect (C : Chart b κ B H) (D : Band) (t : ℝ) : Strip b :=
  Strip.rect b (C.rel D) t

theorem flat (hd : D ≤ B) (ht : 0 ≤ t) (ht' : t ≤ H) :
    (C.rect D t).Flat (C.rel D) t :=
  Strip.rect_flat ht ((mul_le_mul (Band.le_iff.mp (C.rel_mono hd)).2 ht' ht
    (C.rel B).hi_pos.le).trans C.room)

theorem full : (C.rect B H).Simple :=
  C.simple (C.flat le_rfl C.height le_rfl).onBand

theorem mono {D' : Band} (h : D ≤ D') (ht : 0 ≤ t) (hle : t ≤ u) :
    C.rect D t ≤ C.rect D' u :=
  let ⟨ho, hc⟩ := (Strip.le_rect ht).mp (le_refl (C.rect D t))
  (Strip.le_rect (ht.trans hle)).mpr ⟨ho.mono (C.rel_mono h), hc.mono hle⟩

theorem wants (ht : 0 ≤ t) : (C.rect D t).Wants κ D t :=
  let ⟨ho, hc⟩ := (Strip.le_rect ht).mp (le_refl (C.rect D t))
  ⟨hc, fun _ _ hn => ho (mt C.mem.mp hn)⟩

theorem area (hd : D ≤ B) (ht : 0 ≤ t) (ht' : t ≤ H) :
    (C.rect D t).area = D.len * t := by rw [(C.flat hd ht ht').area, C.len]

theorem area_cool (hd : D ≤ B) (ht : 0 ≤ t) (ht' : t ≤ H)
    {d : ℝ} (hd' : 0 ≤ d) :
    ((C.rect D t).cool d).area = D.len * max (t-d) 0 := by
  rw [((C.flat hd ht ht').cool hd').area, C.len]

end Chart

end

/-! ## Sweep pack -/

open OAI.NumberTheory.Transcendence.Arith

namespace Sweep

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable (T : Frame L.series P b) {x y : W.Val (fun _ => 𝓞 K)}

variable {B : Band} {H : ℝ} (C : Chart b κ B H) (c : Cut)
variable {i : OAI.NumberTheory.Beal.Slot K} {t d : ℝ}

def jet (i : OAI.NumberTheory.Beal.Slot K) (t : ℝ) : BProbe L.series c.J T.X :=
  T.jet c.J (0,emb v i.σ) 2 (C.rect i.band t)

/-- On literals. -/
def probe (i : OAI.NumberTheory.Beal.Slot K) (t : ℝ) := (jet T C c i t).pull T.lit

theorem cap (hi : i.band ≤ B) (ht : 0 ≤ t) (ht' : t ≤ H) :
    (probe T C c i t).cap = 2 * (i.band.len * t) := by
  rw [probe, T.cap_lit C.full, jet, T.cap_two _ (s := (0,_)) (Nat.zero_le _),
    C.area hi ht ht']
  exact (T.jet_le ..).trans (T.F_mono _ (C.mono hi ht ht'))

theorem defect (hi : i.band ≤ B) (hd : 0 ≤ d) (ht : d ≤ t) (ht' : t ≤ H) :
    (probe T C c i t).defect (probe T C c i d) = 2 * (i.band.len * (t-d)) := by
  rw [defect_of_ge, cap T C c hi (hd.trans ht) ht', cap T C c hi hd (ht.trans ht'),
    mul_sub, mul_sub]
  exact pull_mono _ (T.jet_mono _ _ _ (C.mono le_rfl hd ht))

variable {s : Finset (OAI.NumberTheory.Beal.Slot K)}

def cooled (s : Finset (OAI.NumberTheory.Beal.Slot K)) (d : ℝ) : BProbe L.series c.J T.X :=
  s.sup fun i => (jet T C c i H).cool d

theorem cooled_le (inB : ∀ i ∈ s, i.band ≤ B) (d : ℝ) :
    cooled T C c s d ≤ T.block c.J 0 2 (C.rect B H) :=
  Finset.sup_le fun i hi => (cool_le ..).trans <|
    (T.jet_le_block ..).trans (T.block_mono _ _ _ (C.mono (inB i hi) C.height le_rfl))

section
variable (hu : v.abv (discr K) = 1)
variable (inB : ∀ i ∈ s, i.band ≤ B)
variable (apart : (s : Set (OAI.NumberTheory.Beal.Slot K)).Pairwise fun i j => i.σ = j.σ →
  Disjoint (i.band : Set ℝ) (j.band : Set ℝ))
variable (hd : 0 ≤ d) (hd' : d ≤ H)
include hu inB apart hd hd'

theorem cap_cooled :
    (cooled T C c s d).cap = 2 * ((∑ i ∈ s, i.band.len) * (H-d)) := by
  rw [cooled, T.additive_slots ((discr_norm v).trans hu) (Nat.zero_le _)
    (by decide : 1 ≤ 2) le_rfl (fun i => emb v i.σ) (fun i => C.rect i.band H)]
  · rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [jet, T.jet_cool _ _ _ _ hd, T.cap_two _ (s := (0,_)) (Nat.zero_le _),
      C.area_cool (inB i hi) C.height le_rfl hd, max_eq_left (sub_nonneg.mpr hd')]
  · exact fun _ _ => cool_le ..
  · intro i hi j hj h eq
    exact (C.flat (inB i hi) C.height le_rfl).onBand.disjoint
      (C.flat (inB j hj) C.height le_rfl).onBand
      (Set.disjoint_left.mpr fun _ h₁ h₂ =>
        Set.disjoint_left.mp (apart hi hj h (emb_inj v eq))
          (C.mem.mp h₁) (C.mem.mp h₂))

theorem joint (y : ScaledModel.sweepTile v → 𝓞 K) (hy : ∀ z, modO _ (y z) = z) :
    let tap : Read L.series (fun _ => Env.atom c.J (ScaledModel.sweepTile v)) :=
      Read.tap (up d) (fun _ => id)
    (tap ⊔ s.sup (fun i => (probe T C c i H).read (fun _ z => modO _ (y z)))).cost =
      tap.cost + Asymptotic.const L.U (c.J.mass * 2 * (∑ i ∈ s, i.band.len) * (H-d)) := by
  have he : ((s.sup (fun i => probe T C c i H)).cool d) =
      (cooled T C c s d).pull T.lit := by
    simp only [probe, cooled, cool_finset_sup, cool_pull, pull_finset_sup]
  dsimp only
  rw [← read_finset_sup, ← raise_cool _ _ hd, Read.cost_raise _ hd, he,
    T.cost_tile (Nat.zero_le _) le_rfl y hy C.full (cooled_le T C c inB d),
    cap_cooled T C c hu inB apart hd hd', add_comm, scale_apply]
  simp only [mul_assoc]

end

theorem stable (i : OAI.NumberTheory.Beal.Slot K) (t : ℝ) : (probe T C c i t).Stable :=
  (T.stable_jet _ _ _ _).pull T.literal

def pack [Profiles] (C : Chart b κ B H) (c : Cut) (h : Ready T)
    (hu : v.abv (discr K) = 1) : L.SweepPack c B H where
  N := v.resPrime.val ^ b.n
  jet i t := (probe T C c i t).raw
  floor _ _ _ _ _ := floor _
  ceil _ _ _ ht _ := (T.ceil_jet _ _ _ (C.wants ht).1).pull ht _
  stable i _ a _ _ _ := stable T C c i _ (fun _ => a)
  supply _ _ _ hx _ ht _ :=
    Frame.supply_lit (c := c) hx.typed hx.floor
      (h.feeds (Nat.zero_le _) hx (by rw [freq_zero]; exact C.wants ht))
  defect i _ _ hi hd ht ht' := by
    rw [defect_raw, defect T C c hi hd ht ht']
    simp only [mul_assoc]
  joint y hy inB apart hd hd' := joint T C c hu inB apart hd hd' y hy

end Sweep

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}

theorem sweep [Profiles] (lower : Lower K) (L : ScaledModel v κ) (hk : 0 < κ)
    (hu : v.abv (discr K) = 1)
    (c : Cut) (B : Band) (simple : B.hi ≤ v.resPrime.val * B.lo)
    (H : ℝ) (pos : 0 < H) :
    Nonempty (L.SweepPack c B H) := by
  obtain ⟨P, av⟩ := lower v
  obtain ⟨b, T, h, room, _, _⟩ := available av L hk (need κ B H) 0 0
  exact ⟨Sweep.pack T ⟨hk, simple, pos.le, room⟩ c h hu⟩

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

-- Kept abstract to help kernel replay performance.
private theorem Coeff.star_merge {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {R : Type} [CommRing R] {X : ι → Type} [∀ i, CommRing (X i)] [∀ i, Finite (X i)]
    {I : Sector} (C : Coeff u R X) {m x y z : BProbe L I X} {a : R}
    (hm : m = x ⊔ y) (hx : C.star a x = ⊥) (hy : C.star a y = z) :
    C.star a m ≤ z := by apply le_of_eq; rw [hm, C.star_sup, hx, hy, bot_sup_eq]

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame L.series P b} {x y : W.Val (fun _ => 𝓞 K)}

structure Taper (T : Frame L.series P b) (a : Angle) (D : Band) (H : ℝ) (N : ℕ) : Prop where
  ready : Ready T
  C : Chart b κ D H
  low : H * D.hi ≤ κ * Real.log v.resPrime.val
  dvd : v.resPrime.val ^ 2 ∣ N
  good : v.abv (discr K) = 1

namespace Taper

variable {a : Angle} {D : Band} {H : ℝ} {N : ℕ}
variable (S : Taper T a D H N)
variable (τ : Gal(K/ℚ)) {t u : ℝ}

abbrev Fits (H t u : ℝ) := 0 ≤ u ∧ u ≤ t ∧ t ≤ H

def layer (j : ℕ) (t : ℝ) :=
  T.jet a.mid (0,emb v τ) j (S.C.rect D t)

/-- Request height t in the first jet, u in both. -/
def mixed (t u : ℝ) : BProbe L.series a.mid T.X :=
  S.layer τ 1 t ⊔ S.layer τ 2 u

theorem stable (t u : ℝ) : (S.mixed τ t u).Stable :=
  (T.stable_jet _ _ _ _).sup (T.stable_jet _ _ _ _)

theorem mixed_le (fit : Fits H t u) : S.mixed τ t u ≤ S.layer τ 2 H :=
  sup_le
    ((T.one_le_two ..).trans (T.jet_mono _ _ _
      (S.C.mono le_rfl (fit.1.trans fit.2.1) fit.2.2)))
    (T.jet_mono _ _ _ (S.C.mono le_rfl fit.1 (fit.2.1.trans fit.2.2)))

theorem ceiling (fit : Fits H t u) : (S.mixed τ t u).Ceil t :=
  (T.ceil_jet _ _ _ (S.C.wants (fit.1.trans fit.2.1)).1).sup
    (T.ceil_jet _ _ _ ((S.C.wants fit.1).1.mono fit.2.1))

theorem full_low : (S.C.rect D H).Low (threshold v.resPrime 0) := by
  have hf := S.C.flat le_rfl S.C.height le_rfl
  refine (hf.onBand.low hf.ceil).mono ?_
  rw [Chart.rel, Band.hi_scale, threshold_zero, mul_assoc, inv_mul_le_iff₀ S.C.pos, mul_comm]
  exact S.low

theorem wrap (fit : Fits H t u) :
    T.C.star v.resPrime.val (S.mixed τ t u) ≤ S.layer τ 1 u := by
  rw [T.star_p _ S.full_low ((S.mixed_le τ fit).trans (T.jet_le ..))]
  refine (T.C.star_anti (S.stable τ _ _) (P.eta_dvd_xi (0,emb v τ))).trans ?_
  exact T.C.star_merge rfl (T.kill_one _ (s := (0,_)) (Nat.zero_le _) _) (T.cancel ..)

theorem killed (fit : Fits H t u) :
    T.C.star ((v.resPrime.val : P.R)^2) (S.mixed τ t u) = ⊥ := by
  rw [sq, Coeff.star_mul]
  refine T.C.kill_down (S.wrap τ fit) ?_
  have h : S.layer τ 1 u ≤ S.layer τ 2 H :=
    (T.one_le_two ..).trans (le_sup_right.trans (S.mixed_le τ fit))
  rw [T.star_p _ S.full_low (h.trans (T.jet_le ..))]
  exact T.C.kill_dvd (T.kill_one _ (s := (0,_)) (Nat.zero_le _) _) (P.eta_dvd_xi (0,emb v τ))

theorem unit (c : 𝓞 K) (hc : v.abv (τ⁻¹ (c:K)) = 1) (t u : ℝ) :
    T.C.star (P.of c) (S.mixed τ t u) = S.mixed τ t u := by
  have he : ‖P.ev (0,emb v τ) (P.of c)‖ = 1 := by
    rw [P.ev_of]
    exact (emb_norm v τ _).trans hc
  rw [mixed, layer, layer, Coeff.star_sup, T.jet_unit _ _ _ he, T.jet_unit _ _ _ he]
  all_goals first | exact Nat.zero_le _ | decide

/-! ## Lowering precision -/

theorem two_dvd (v : FinPlace K) (b : Budget v.resPrime) :
    v.resPrime.val ^ 2 ∣ v.resPrime.val ^ b.n :=
  pow_dvd_pow _ (le_trans (by decide) b.big)

def lowProbe (t u : ℝ) : BProbe L.series a.mid (fun _ => ModO K (v.resPrime.val^2)) :=
  Classical.epsilon fun Q =>
    Q.pull (down (two_dvd v b)) = (S.mixed τ t u).pull T.lit ∧ Q.Ceil t

theorem low_spec (fit : Fits H t u) :
    (S.lowProbe τ t u).pull (down (two_dvd v b)) = (S.mixed τ t u).pull T.lit ∧
      (S.lowProbe τ t u).Ceil t :=
  Classical.epsilon_spec <| Frame.lower (two_dvd v b) (S.ceiling τ fit) (fit.1.trans fit.2.1)
    (by rw [Nat.cast_pow]; exact S.killed τ fit)

variable [NeZero N]

def probe (t u : ℝ) := (S.lowProbe τ t u).pull (down S.dvd)

theorem ceil_probe (fit : Fits H t u) : (S.probe τ t u).Ceil t :=
  (S.low_spec τ fit).2.pull (fit.1.trans fit.2.1) _

theorem stable_probe (fit : Fits H t u) (c : 𝓞 K) :
    (S.probe τ t u).pull (mulBy c) ≤ S.probe τ t u := by
  rw [probe, down_mulBy]
  apply pull_mono
  rw [← pull_le_iff _ (surj_down (two_dvd v b)), ← down_mulBy, (S.low_spec τ fit).1,
    Frame.lit_mulBy]
  exact pull_mono _ (T.C.star_le (S.stable τ _ _) _)

theorem unit_probe (fit : Fits H t u) (c : 𝓞 K) (hc : v.abv (τ⁻¹ (c:K)) = 1) :
    (S.probe τ t u).pull (mulBy c) = S.probe τ t u := by
  rw [probe, down_mulBy, pull_inj _ (surj_down S.dvd),
    ← pull_inj _ (surj_down (two_dvd v b)), ← down_mulBy,
    (S.low_spec τ fit).1, Frame.lit_mulBy, S.unit τ c hc]

theorem supply_probe (fit : Fits H t u) (ht : W.Typed a.all x) (hf : W.At 0 x)
    (hx : W.Supplies a.cut (S.mixed τ t u) (T.push W x)) :
    W.Supplies a.cut (S.probe τ t u) (fun i w => modO N (x i w)) := by
  have hi : W.Supplies a.cut ((S.lowProbe τ t u).pull (down (two_dvd v b)))
      (fun i w => modO _ (x i w)) := by
    rw [(S.low_spec τ fit).1]
    exact Frame.supply_lit ht hf hx
  have lo := hi.image
  refine World.supplies_pull.mpr ?_
  rw [World.supplies_bot]
  simp only [down_modO] at lo ⊢
  exact ⟨World.has_tap.mpr ⟨ht.map _, hf.map _⟩, lo⟩

/-! ## Gate supply -/

theorem supply [Profiles] {l r : ℝ} (c : 𝓞 K)
    (hx : L.RealizesProfile W (.full a.left) ((a.leaf D).up 0 l) (τ⁻¹ • x))
    (hy : L.RealizesProfile W (.full a.right) ((a.leaf D).up 0 r) (τ⁻¹ • y))
    (fit : Fits H t u) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (gate : (t ≤ (1-a.η)/2 * (l+r) ∧ u ≤ (1-a.η)/2 * min l r) ∨
      ((v.resPrime.val : 𝓞 K) ∣ c ∧ u ≤ (1-a.η)/2 * (l+r))) :
    W.Supplies a.cut (S.probe τ t u) (fun i w => modO N ((c • (x*y)) i w)) := by
  refine S.supply_probe τ fit ?_ ?_ ?_
  · exact (((Ready.typed hx).mono a.left_le).mul
      ((Ready.typed hy).mono a.right_le)).map (fun _ z => c*z)
  · exact ((Ready.floor hx).mul (Ready.floor hy)).map (fun _ z => c*z)
  have hw (s : ℝ) (hs : 0 ≤ s) :
      (S.C.rect D s).Wants (freq v κ 0) D s := by rw [freq_zero]; exact S.C.wants hs
  rcases gate with gate | gate
  · refine Frame.supply_smul (S.stable τ t u) ?_ c
    exact World.supplies_sup.mpr
      ⟨S.ready.mul_one (Nat.zero_le _) hx hy hl hr (hw t (fit.1.trans fit.2.1)) gate.1,
       S.ready.mul_two (Nat.zero_le _) hx hy hl hr (hw u fit.1) gate.2⟩
  · refine Frame.supply_star ((S.ready.mul_one (Nat.zero_le _) hx hy hl hr
      (hw u fit.1) gate.2).mono ?_)
    exact (T.C.star_anti (S.stable τ t u) (by
      simpa using map_dvd P.of gate.1)).trans (S.wrap τ fit)

/-! ## Joint capacities -/

variable {s : Finset Gal(K/ℚ)} {d : ℝ}

omit [NeZero N] in
theorem cap_cool (fit : Fits H t u) (hd : 0 ≤ d) :
    ((S.mixed τ t u).cool d).cap = D.len * (max (t-d) 0 + max (u-d) 0) := by
  rw [mixed, cool_sup, layer, layer, T.jet_cool _ _ _ _ hd, T.jet_cool _ _ _ _ hd,
    T.cap_mixed _ (s := (0,_)) (Nat.zero_le _),
    S.C.area_cool le_rfl (fit.1.trans fit.2.1) fit.2.2 hd,
    S.C.area_cool le_rfl fit.1 (fit.2.1.trans fit.2.2) hd, mul_add]
  exact Strip.cool_mono (S.C.mono le_rfl fit.1 fit.2.1) hd

theorem cap_joint (t u : Gal(K/ℚ) → ℝ) (fit : ∀ τ ∈ s, Fits H (t τ) (u τ))
    (hd : 0 ≤ d) :
    ((s.sup (fun τ => S.probe τ (t τ) (u τ))).cool d).cap =
      D.len * ∑ τ ∈ s, (max (t τ - d) 0 + max (u τ - d) 0) := by
  have he : (s.sup fun τ => S.lowProbe τ (t τ) (u τ)).pull (down (two_dvd v b)) =
      (s.sup fun τ => S.mixed τ (t τ) (u τ)).pull T.lit := by
    rw [pull_finset_sup, pull_finset_sup]
    exact Finset.sup_congr rfl fun τ h => (S.low_spec τ (fit τ h)).1
  unfold probe
  rw [← pull_finset_sup, cool_pull, cap_pull _ _ (surj_down S.dvd),
    ← cap_pull _ _ (surj_down (two_dvd v b)),
    ← cool_pull, he, cool_pull, cool_finset_sup, T.cap_lit S.C.full,
    T.additive_slots ((discr_norm v).trans S.good) (Nat.zero_le _) (by decide : 1 ≤ 2)
      le_rfl (emb v) (fun _ => S.C.rect D H),
    Finset.mul_sum]
  · exact Finset.sum_congr rfl fun τ h => S.cap_cool τ (fit τ h) hd
  · exact fun τ h => (cool_le ..).trans (S.mixed_le τ (fit τ h))
  · exact fun _ _ _ _ h eq => False.elim (h (emb_inj v eq))
  · exact Finset.sup_le fun τ h => (cool_le ..).trans
      ((S.mixed_le τ (fit τ h)).trans (T.jet_le ..))

def pack [Profiles] (S : Taper T a D H N) : L.TaperPack a D H N where
  jet τ t u := (S.probe τ t u).raw
  floor _ _ _ _ _ _ := floor _
  ceil τ _ _ hu h ht := S.ceil_probe τ ⟨hu, h, ht⟩
  stable τ _ _ c hu h ht := by
    obtain ⟨c, rfl⟩ := modO_surjective c
    exact S.stable_probe τ ⟨hu, h, ht⟩ c
  unit τ _ _ c hc hu h ht := congrArg raw (S.unit_probe τ ⟨hu, h, ht⟩ c hc)
  supply τ _ _ _ _ c _ _ hx hy hu h ht hl hr gate :=
    S.supply τ c hx hy ⟨hu, h, ht⟩ hl hr gate
  joint hne t u _ fit hd := by
    rw [← raw_finset_sup hne, defect_up _ hd, S.cap_joint t u fit hd, scale_apply,
      Angle.mass_mid, mul_assoc]

end Taper

theorem taper [Profiles] (lower : Lower K) (L : ScaledModel v κ) (hk : 0 < κ)
    (hu : v.abv (discr K) = 1)
    (a : Angle) (D : Band) (simple : D.hi ≤ v.resPrime.val * D.lo)
    (H : ℝ) (pos : 0 < H) (low : H * D.hi ≤ κ * Real.log v.resPrime.val)
    (N : ℕ) [NeZero N] (dvd : v.resPrime.val ^ 2 ∣ N) :
    Nonempty (L.TaperPack a D H N) := by
  obtain ⟨P, av⟩ := lower v
  obtain ⟨b, T, h, room, _, _⟩ := available av L hk (need κ D H) 0 0
  exact ⟨Taper.pack (T := T) ⟨h, ⟨hk, simple, pos.le, room⟩, low, dvd, hu⟩⟩

end OAI.NumberTheory.Beal.Jets
