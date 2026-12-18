module

public import OAI.NumberTheory.Beal.Width.Gradient
public import OAI.NumberTheory.Beal.SectorTap.Basic
public import OAI.NumberTheory.Beal.Angle
public import OAI.NumberTheory.Beal.Cone.Sector
public import OAI.NumberTheory.Beal.Packet
public import OAI.NumberTheory.Beal.ProbeCalculus.Definitions
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws
public import OAI.NumberTheory.Beal.ProbeCalculus.Series
public import OAI.NumberTheory.Beal.SectorTap.Definitions
public import OAI.NumberTheory.Transcendence.Tensor.Price
public import OAI.NumberTheory.Beal.Cone.Environment
public import OAI.NumberTheory.Beal.Segre.Coefficients
public import OAI.NumberTheory.Beal.Width.Shape
public import OAI.NumberTheory.Beal.Packet.Sees
public import OAI.NumberTheory.Beal.ScaledModel.ProfileClosure
import OAI.NumberTheory.Beal.ProbeCalculus.TapMatrix
public import OAI.NumberTheory.Beal.Band
public import OAI.NumberTheory.Beal.Cut
public import OAI.NumberTheory.Beal.Profile.Band
public import OAI.NumberTheory.Beal.Profile.Radial
public import OAI.NumberTheory.Beal.Profile.Rules
public import OAI.NumberTheory.Beal.ScaledModel
public import OAI.NumberTheory.Beal.ScaledModel.ProfileRealization
public import OAI.NumberTheory.Beal.ScaledModel.Series
public import OAI.NumberTheory.Beal.WindowPrice.Read
public import OAI.NumberTheory.Beal.WindowPrice.Test
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs

section
-- merged from OAI.NumberTheory.Beal.Width.Cross

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width
open ProbeCalculus Cone

private theorem weight_lb (g : Angle) {x y r : ℝ}
    (hx : x ∈ g.left) (hy : y ∈ g.right) (hr : r ∈ g.mid) :
    (1 - g.η) / 2 ≤ (y-r)/(y-x) ∧ (1 - g.η) / 2 ≤ (r-x)/(y-x) := by
  have hxy : 0 < y - x := sub_pos.mpr <| hx.2.trans_lt (g.left_lt_right.trans_le hy.1)
  have e := g.radii (r₁ := (y-r)/(y-x)) (r₂ := (r-x)/(y-x))
    hx hy hr zero_le_one (by field_simp; ring) (by field_simp; ring)
  rw [mul_one] at e
  exact ⟨e.1.1, e.2.1⟩

theorem exists_site (g : Angle) {s t h : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hh : 2 * h ≤ s + t) :
    ∃ a : Plane,
      (∀ r ∈ g.left, temp r a ≤ widen g s) ∧
      (∀ r ∈ g.right, temp r a ≤ widen g t) ∧
      ∀ r ∈ g.mid, h ≤ temp r a := by
  let X := g.right.lo - g.left.lo
  let Y := g.right.hi - g.left.hi
  have hx : 0 < X := sub_pos.mpr (g.left.lt.trans g.left_lt_right)
  have hy : 0 < Y := sub_pos.mpr (g.left_lt_right.trans g.right.lt)
  let u : Plane := WithLp.toLp 2 ![-1/X, g.right.lo/X]
  let v : Plane := WithLp.toLp 2 ![1/Y, -g.left.hi/Y]
  let a := widen g s • u + widen g t • v
  have hws := hs.trans (le_widen g hs)
  have hwt := ht.trans (le_widen g ht)
  have e (r) : temp r a =
      widen g s * ((g.right.lo - r) / X) + widen g t * ((r - g.left.hi) / Y) := by
    simp [a, temp, u, v]
    ring
  refine ⟨a, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · rw [e]
    have hp := mul_nonpos_of_nonneg_of_nonpos hwt
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr.2) hy.le)
    exact (add_le_of_nonpos_right hp).trans (mul_le_of_le_one_right hws
      ((div_le_one hx).mpr (sub_le_sub_left hr.1 _)))
  · rw [e]
    have hp := mul_nonpos_of_nonneg_of_nonpos hws
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr.1) hx.le)
    exact (add_le_of_nonpos_left hp).trans (mul_le_of_le_one_right hwt
      ((div_le_one hy).mpr (sub_le_sub_right hr.2 _)))
  · rw [e]
    have hs' := mul_le_mul_of_nonneg_left
      (weight_lb g g.left.lo_mem g.right.lo_mem hr).1 hws
    have ht' := mul_le_mul_of_nonneg_left
      (weight_lb g g.left.hi_mem g.right.hi_mem hr).2 hwt
    refine le_trans ?_ (add_le_add hs' ht')
    linarith only [hh, widen_compensates g hs, widen_compensates g ht]

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {X Y : Type}

/-- Side value tapped at widened height. -/
structure Side (W : World L) (g : Angle) (b : Bool) (s : ℝ)
    (x : W.Val (fun _ => X)) : Prop where
  nonneg : 0 ≤ s
  typed : W.Typed (g.side b) x
  high : W.At (up (widen g s)) x

namespace Side

variable {W : World L} {g : Angle} {b : Bool} {s t h : ℝ}
  {x : W.Val (fun _ => X)} {y : W.Val (fun _ => Y)}

theorem lower (hx : Side W g b s x) (ht : 0 ≤ t) (hle : t ≤ s) : Side W g b t x :=
  ⟨ht, hx.typed, hx.high.cool (by simpa using widen_mono g hle)⟩

theorem floor (hx : Side W g b s x) : W.At 0 x := by
  simpa using (hx.lower le_rfl hx.nonneg).high

theorem all (hx : Side W g b s x) : W.Typed g.all x := hx.typed.mono (g.side_le b)

theorem combine (hx : Side W g false s x) (hy : Side W g true t y)
    (hh : 2 * h ≤ s + t) {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    (f : ∀ i, X → Y → G i) :
    W.Has (Probe.mask (I := g.all) g.mid 0 (up h)) (fun i w => f i (x i w) (y i w)) := by
  obtain ⟨a, ha, hb, hc⟩ := exists_site g hx.nonneg hy.nonneg hh
  have typed := hx.all.map₂ hy.all f
  have hx' := hx.high.cool_on (b := a) hx.typed (by simpa using ha)
  have hy' := hy.high.cool_on (b := a) hy.typed (by simpa using hb)
  have site := World.has_tap.mpr ⟨typed, hx'.map₂ hy' f⟩
  rw [← Probe.focus_tap _ g.mid_le] at site
  exact (site.change_focus g.mid_le (hx.floor.map₂ hy.floor f)).mono
    (Probe.mask_mono g.mid_le (by simpa using hc))

open NumberField

theorem combine_exact (hx : Side W g false s x) (hy : Side W g true t y)
    (hh : 2 * h ≤ s + t) {K : Type} [Field K] (f : X → Y → 𝓞 K) :
    W.HasTapMod g.cut h 0 (fun i w => f (x i w) (y i w)) where
  typed := hx.all.map₂ hy.all (fun _ => f)
  floor := hx.floor.map₂ hy.floor (fun _ => f)
  send φ _ := hx.combine hy hh (fun i a b => φ i (f a b))

end Side

end OAI.NumberTheory.Beal.Width
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Width.Prefixes

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width
open ProbeCalculus Cone NumberField

variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable {P : Setup K D} {A : Type} [Fintype A] [DecidableEq A] (r : Run P A)

namespace Setup
variable (P)

abbrev CO (i : P.L.ι) := Fin (2 * P.N i - 1)

def inp (s : ℝ) (i : P.L.ι) (j : Fin (P.N i)) :=
  widen P.angle (ig (P.N i) s j)

def bump (H : ℝ) (i : P.L.ι) (j : Fin (P.N i)) :=
  cap P.angle (P.N i) H j

end Setup

namespace Run

/-- Unexpanded part of the assignment. -/
def ori (z : r.large.Assign) : r.old.Assign := fun a b => (z a b).1

/-- New digits at one prime. -/
def digits (a : A) (i : P.L.ι) (z : r.large.Assign)
    (j : Bool × Fin (P.N i)) : P.L.k i :=
  (z a j.1).2 i j.2

/-- Actual prefix on one packet. -/
def pfx (a : A) (i : P.L.ι) (k : P.CO i) (z : r.large.Assign) :=
  P.L.clip i (k.val / P.q) (r.large.out a (P.slot k) z)

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}

def mask {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    (s : ℝ) (i : P.L.ι) (k : P.CO i) : Probe L P.angle.all G :=
  Probe.mask P.angle.mid 0 (up (og (P.N i) s r.H k))

variable (W : World L) (x : W.Val (fun _ => r.large.Assign))

def Given (h : ∀ i, Fin (P.N i) → ℝ) : Prop :=
  ∀ a i (j : Bool × Fin (P.N i)),
    W.At (up (h i j.2)) (fun z w => r.digits a i (x z w) j)

def Prefixes (s : ℝ) : Prop :=
  ∀ a i k, W.Has (r.mask s i k) (fun z w => r.pfx a i k (x z w))

structure Loaded (s : ℝ) : Prop where
  ax : W.Assigns (fun _ => r.large.env) x
  high : r.H ≤ s
  given : r.Given W x (P.inp s)

variable {r W x} {s : ℝ}

private theorem typed
    (hx : W.Assigns (fun _ => r.large.env) x)
    (a : A) (b : Bool) {Y : Type} (f : (r.large.leaf a).α → Y) :
    W.Typed (P.angle.side b) (fun z w => f (x z w a b)) :=
  hx.typed (.of_forall fun _ => (r.large.typed_proj a b).post f)

private theorem has_sum {Y : Type} [Finite Y] [AddCommGroup Y]
    {I : Sector} {T : Probe L I (fun _ => Y)}
    {J : Type} [Fintype J] {f : J → W.Val (fun _ => Y)}
    (hf : ∀ j, W.Has T (f j)) :
    W.Has T (fun i w => ∑ j, f j i w) := by
  simpa only [← Finset.sum_apply] using
    World.has_sum (d := Finset.univ) fun j _ => hf j

private theorem has_iff_of_sub {Y : Type} [Finite Y] [AddCommGroup Y]
    {I : Sector} {T : Probe L I (fun _ => Y)}
    {f g : W.Val (fun _ => Y)} (h : W.Has T (f - g)) :
    W.Has T f ↔ W.Has T g :=
  ⟨fun hf => by simpa using hf.sub h, fun hg => by simpa using h.add hg⟩

namespace Loaded
variable (h : r.Loaded W x s)
include h

theorem nonneg : 0 ≤ s := r.nonneg.trans h.high

/-- A side function is tapped at zero. -/
theorem bottom (a : A) (b : Bool) {Y : Type} (f : (r.large.leaf a).α → Y) :
    Side W P.angle b 0 (fun z w => f (x z w a b)) where
  nonneg := le_rfl
  typed := typed h.ax a b f
  high := by rw [widen_zero, up_zero]; exact h.ax.zero.map (fun _ y => f (y a b))

/-- The low part is tapped through height 2H. -/
theorem low (a : A) (b : Bool) {Y : Type} (f : P.L.Digits P.q → Y) :
    Side W P.angle b (2 * r.H) (fun z w => f (x z w a b).2) where
  nonneg := mul_nonneg two_pos.le r.nonneg
  typed := typed h.ax a b (fun y => f y.2)
  high := by
    have hw : W.At (up (widen P.angle (2 * r.H))) (fun z w => (x z w a b).2) := by
      refine World.at_pi.mpr fun i => World.at_pi.mpr fun j => (h.given a i (b, j)).cool ?_
      simp only [temp_up]
      exact fun _ => widen_mono _ ((by gcongr; exact h.high : 2 * r.H ≤ 2 * s).trans
        (ig_lb h.nonneg j))
    exact hw.map (fun _ => f)

private theorem part (a : A) (i : P.L.ι) (b : Bool) (d : P.Idx i) :
    Side W P.angle b (ig (P.N i) s (P.deg d)) (fun z w =>
      P.term i ((r.l a).sig (x z w a b).1) (x z w a b).2 d) := by
  cases d with
  | inr j =>
    rw [Setup.deg, ig_high (Nat.le_add_right ..)]
    exact h.bottom a b (fun y => P.term i ((r.l a).sig y.1) y.2 (.inr j))
  | inl j =>
    exact ⟨ig_nonneg h.nonneg ..,
      typed h.ax a b (fun y => P.term i ((r.l a).sig y.1) y.2 (.inl j)),
      (h.given a i (b, j)).map (fun _ p => P.L.δ ^ (j.val / P.q) * P.L.rep i p)⟩

/-- Carries are supplied by the input taps, so prefixes are equivalent
to pure coefficients. -/
theorem prefix_iff (a : A) (i : P.L.ι) (k : P.CO i) :
    W.Has (r.mask s i k) (fun z w => r.pfx a i k (x z w)) ↔
      W.Has (r.mask s i k) (fun z w => Segre.coeff (r.digits a i (x z w)) k) := by
  let ins := P.L.insertLast i (k.val / P.q)
  refine Iff.trans (b := W.Has (r.mask s i k)
    (fun z w => ins (Segre.coeff (r.digits a i (x z w)) k))) (has_iff_of_sub ?_)
    ⟨World.has_mask_of_injective P.angle.mid_le (fun _ => ins)
        (.of_forall fun _ => P.L.insertLast_inj ..), fun hy =>
      hy.mask_map P.angle.mid_le (fun _ => ins)⟩
  let X z w b := (r.l a).sig (x z w a b).1
  let Z z w b := (x z w a b).2
  let c (d e : P.Idx i) z w :=
    if 2 * wo (P.N i) k < wi (P.N i) (P.deg d) + wi (P.N i) (P.deg e) then
      P.L.clip i (k.val / P.q) (P.contrib i (X z w false) (X z w true)
        (Z z w false) (Z z w true) k d e)
    else 0
  suffices W.Has (r.mask s i k) (fun z w => ∑ d, ∑ e, c d e z w) by
    refine this.congr (.of_forall fun z => funext fun w => ?_)
    rw [Pi.sub_apply, Pi.sub_apply, eq_sub_iff_add_eq, add_comm]
    exact (P.carry i (X z w) (Z z w) k k.isLt).symm
  refine has_sum fun d => has_sum fun e => ?_
  unfold c
  split
  · rename_i hh
    exact (h.part a i false d).combine (h.part a i true e)
      (correction_le h.nonneg h.high hh)
      (fun _ u v => P.L.clip _ _ (twist P.stage (P.slot k) (P.slot (P.deg d))
        (P.slot (P.deg e)) * (u * v)))
  · exact World.has_zero

end Loaded

theorem of_bump (hx : W.Assigns (fun _ => r.large.env) x)
    (hb : r.Given W x (P.bump r.H)) :
    r.Loaded W x (2 * r.H) ∧ r.Prefixes W x (2 * r.H) := by
  have hl : r.Loaded W x (2 * r.H) := by
    refine ⟨hx, by linarith [r.nonneg], fun a i j => (hb a i j).cool fun _ => ?_⟩
    rw [temp_up, temp_up]
    exact le_cap _ r.nonneg ..
  refine ⟨hl, fun a i k => (hl.prefix_iff ..).mpr ?_⟩
  have side (b) (j : Fin (P.N i)) :
      Side W P.angle b (ig (P.N i) (2 * r.H) j + r.H)
        (fun z w => r.digits a i (x z w) (b, j)) :=
    ⟨add_nonneg (ig_nonneg hl.nonneg ..) r.nonneg,
      typed hx a b (fun y => y.2 i j), hb a i (b, j)⟩
  unfold Segre.coeff
  refine has_sum fun d => has_sum fun e => ?_
  split
  · rename_i he
    exact (side false d).combine (side true e)
      (by rw [← he, leading_eq]) (fun _ => (· * ·))
  · exact World.has_zero

end Run

end OAI.NumberTheory.Beal.Width
end
end

end

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width
open ProbeCalculus Cone NumberField OAI.NumberTheory.Transcendence.Arith WindowPrice

variable {K : Type} [Field K] [NumberField K] {D : ℕ}
variable {P : Setup K D} {A : Type} [Fintype A] [DecidableEq A] {r : Run P A}
variable {v : FinPlace K} {L : ScaledModel v 0} {W : World L.series}

namespace Run

variable {x : W.Val (fun _ => r.large.Assign)}

/-- Reserve taps supply prefixes at the flat gradient. -/
theorem prefixes_zero (hx : W.Sees (r.reserve.read L) x) : r.Prefixes W x 0 := by
  intro a i k
  have hp := (r.large.sees_taps.mp hx).2
  have ho : W.HasTapMod P.angle.cut r.H (D ^ 2)
      (fun z w => r.large.out a (P.slot k) (x z w)) :=
    (World.hasTapMod_mulVec_iff (x := fun z w a => r.large.out a (P.slot k) (x z w))
      r.unit).mp (fun a => hp a (P.slot k)) a
  rw [mask, og_zero]
  apply ho.send (fun _ => (P.L.clip i (k.val / P.q)).toAddMonoidHom)
  intro _ _
  rw [map_nsmul, nsmul_eq_mul, P.L.prefix_char, zero_mul]
  rw [Nat.div_lt_iff_lt_mul P.pos, mul_assoc]
  exact k.isLt.trans_le (Nat.sub_le ..)

include P in
private theorem D_ne : (D : 𝓞 K) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt P.L.gt)

namespace Loaded
variable {s : ℝ} (h : r.Loaded W x s)
include h

/-- The cross terms are tapped by the input gradients. -/
private theorem out_sub {t : ℝ} (ht : t ≤ r.H) (a : A) (j : Fin P.q) :
    W.HasTapMod P.angle.cut t 0 (fun z w =>
      r.large.out a j (x z w) - (D : 𝓞 K) ^ 2 * r.old.out a j (r.ori (x z w))) := by
  have first := (h.bottom a false (fun y => (r.l a).sig y.1)).combine_exact
    (h.low a true P.L.signal) (h := t) (by linarith) (fun u v => (D : 𝓞 K) * P.stage.gate u v j)
  have second := (h.low a false P.L.signal).combine_exact
    (h.bottom a true (r.large.leaf a).sig) (h := t) (by linarith)
    (fun u v => P.stage.gate u v j)
  refine (first.add second).congr (.of_forall fun z => funext fun w => ?_)
  rw [eq_sub_iff_add_eq, add_comm, Pi.add_apply, Pi.add_apply, ← add_assoc]
  exact (P.gate_mix ((r.l a).sig _) ((r.l a).sig _) _ _ j).symm

private theorem row_iff {t : ℝ} (ht : t ≤ r.H) (u : A → 𝓞 K) (j : Fin P.q) :
    W.HasTapMod P.angle.cut t 0 (fun z w => r.large.row u j (x z w)) ↔
      W.HasTapMod P.angle.cut t 0 (fun z w => r.old.row u j (r.ori (x z w))) := by
  let d := (D : 𝓞 K) ^ 2
  let p := fun z w => r.large.row u j (x z w)
  let q := fun z w => d * r.old.row u j (r.ori (x z w))
  have hs : W.HasTapMod P.angle.cut t 0 (p - q) := by
    refine (World.hasTapMod_pointwise_sum (s := Finset.univ) fun a _ =>
      (h.out_sub ht a j).mul_left (u a)).congr (.of_forall fun z => funext fun w => ?_)
    simp only [Pi.sub_apply, p, q, d, Packet.row, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine Iff.trans (b := W.HasTapMod P.angle.cut t 0 q) ?_
    ⟨fun hq => hq.of_mul (pow_ne_zero _ (D_ne (P := P))), fun hy => hy.mul_left d⟩
  change W.HasTapMod _ _ _ p ↔ _
  exact ⟨fun hp => by simpa using hp.sub hs, fun hq => by simpa using hs.add hq⟩

variable [L.WindowLaws]

private theorem realizesProfile_iff (a : A) (b : Bool) (j : Fin P.q) (σ : K ≃ₐ[ℚ] K)
    (I : Band) :
    L.RealizesProfile W (.full (P.angle.side b)) (I.up 0 r.top)
        (fun z w => σ • r.large.sig a b j (x z w)) ↔
      L.RealizesProfile W (.full (P.angle.side b)) (I.up 0 r.top)
        (fun z w => σ • r.old.sig a b j (r.ori (x z w))) := by
  let new := fun z w => σ • r.large.sig a b j (x z w)
  let old := fun z w => σ • r.old.sig a b j (r.ori (x z w))
  let y := (D : 𝓞 K) • old
  let c := Cut.full (P.angle.side b)
  let f := I.up 0 r.top
  have e : new - y = (fun z w => σ • P.L.signal (x z w a b).2 j) := by
    funext z w
    let o := r.old.sig a b j (r.ori (x z w))
    change σ • ((D : 𝓞 K) * o + _) - (D : 𝓞 K) * σ • o = _
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, smul_add, smul_comm σ D, add_sub_cancel_left]
  have hs : L.RealizesProfile W c f (new - y) := by
    rw [e]
    have hl := h.low a b (fun g => σ • P.L.signal g j)
    refine ScaledModel.RealizesProfile.up_of_exact (World.hasTapMod_of_at hl.typed hl.floor hl.high
      (fun _ _ => ?_)) I
    rw [temp_up]
    exact (r.top_le.trans (by linarith [r.nonneg])).trans
      (le_widen _ (show 0 ≤ 2 * r.H by linarith [r.nonneg]))
  change L.RealizesProfile _ c f new ↔ L.RealizesProfile _ c f old
  refine Iff.trans (b := L.RealizesProfile W c f y)
    ⟨fun hn => by simpa using hn.sub hs, fun hy => by simpa using hs.add hy⟩ ?_
  have nn (u) : 0 ≤ f u := by
    by_cases hu : u ∈ I
    · rw [show f u = _ from I.up_of_mem 0 r.top hu]
      exact le_max_left ..
    · exact (I.up_of_notMem 0 r.top hu).ge
  have hr : Profile.Radial 0 f := (I.window_up ..).toRadial
  unfold y
  rw [ScaledModel.RealizesProfile.smul_iff hr (D_ne (P := P))]
  simp [nn]

/-- Core at increased width is equivalent to the old request,
in presence of the gradient digit taps. -/
theorem core_iff :
    W.Sees (r.core.read L) x ↔ W.Sees (r.base.read L) (fun z w => r.ori (x z w)) := by
  have hx : W.Assigns (fun _ => r.old.env) (fun z w => r.ori (x z w)) :=
    h.ax.map (.of_forall fun _ _ _ _ e a b hr => congrArg Prod.fst (e a b hr))
  rw [base, core, Test.read_add, Test.read_add, World.sees_sup, World.sees_sup]
  refine and_congr ?_ ?_
  · rw [Packet.sees_markers, Packet.sees_markers, and_iff_right h.ax, and_iff_right hx]
    exact forall_congr' fun a => forall_congr' fun _ => forall_congr' fun _ =>
      forall_congr' fun b => forall_congr' fun j => h.realizesProfile_iff a b j _ _
  · rw [Packet.sees_taps, Packet.sees_taps, and_iff_right h.ax, and_iff_right hx]
    exact forall_congr' fun a => forall_congr' fun j => h.row_iff (r.depth_le a) _ j

end Loaded

end Run

end OAI.NumberTheory.Beal.Width
