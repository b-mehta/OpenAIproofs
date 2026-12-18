module

public import OAI.NumberTheory.Beal.Sensor.Formula
public import OAI.NumberTheory.Beal.Sensor.Listening
public import OAI.NumberTheory.Beal.Profile.Rules
import OAI.NumberTheory.Beal.WindowPrice.Local
public import OAI.NumberTheory.Beal.Asymptotic
public import OAI.NumberTheory.Beal.Band
public import OAI.NumberTheory.Beal.Cone.Costs
public import OAI.NumberTheory.Beal.Cone.Environment
public import OAI.NumberTheory.Beal.Cone.Price
public import OAI.NumberTheory.Beal.Cone.Sector
public import OAI.NumberTheory.Beal.ProbeCalculus.Definitions
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws
public import OAI.NumberTheory.Beal.Profile.Band
public import OAI.NumberTheory.Beal.Profile.Radial
public import OAI.NumberTheory.Beal.ScaledModel
public import OAI.NumberTheory.Beal.ScaledModel.Series
public import OAI.NumberTheory.Beal.Sensor.Multiplexing
public import OAI.NumberTheory.Beal.WindowPrice.Read
public import OAI.NumberTheory.Beal.WindowPrice.Test
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import OAI.NumberTheory.Beal.Sensor.Phase
public import OAI.NumberTheory.Beal.Cut
public import OAI.NumberTheory.Beal.LocalModel
public import OAI.NumberTheory.Beal.ProbeCalculus.Series
public import OAI.NumberTheory.Beal.ProbeCalculus.Tuples
public import OAI.NumberTheory.Beal.Profile.Definitions
public import OAI.NumberTheory.Beal.Profile.Laws
public import OAI.NumberTheory.Beal.Profile.Shape
public import OAI.NumberTheory.Beal.Sensor.Bracket
public import OAI.NumberTheory.Beal.Sensor.Curve
public import OAI.NumberTheory.Beal.Sensor.NoiseProfile
public import OAI.NumberTheory.Beal.Sensor.PowerSensors
public import OAI.NumberTheory.Beal.Sensor.Port
public import OAI.NumberTheory.Transcendence.Tensor.Price
public import OAI.NumberTheory.Beal.Bose.SeedBasic
public import OAI.NumberTheory.Beal.ProbeCalculus.Sector
import OAI.NumberTheory.Beal.Sensor.Measure
public import OAI.NumberTheory.Beal.Bose
public import OAI.NumberTheory.Beal.Profile.LogHaar
public import OAI.NumberTheory.Beal.Profile.Raster
import OAI.NumberTheory.Beal.Sensor.Seed
public import OAI.NumberTheory.Beal.Asymptotic.Iteration
public import OAI.NumberTheory.Beal.ProbeCalculus.Raise

section
-- merged from OAI.NumberTheory.Beal.Sensor.Bounded

/-! Boundedness of the protocol reading's price. -/

public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.Mux

open Cone ProbeCalculus OAI.NumberTheory.Transcendence.Arith Asymptotic Filter

variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {J D : Type} {N : ℕ} (P : Mux K A J D N)
  (v : FinPlace K) (κ : ℝ) (δ : D → ℝ)

private theorem tap_le_id {Y : Type} {a t : ℝ} (h : a ≤ t) {L : ScaledModel v κ} (f : X → Y) :
    (Read.tap (up a) (fun _ => f) : Read L.series (fun _ => A)) ≤
      Read.tap (up t) (fun _ => id) := by
  refine Read.le_iff.mpr fun W x hx => ?_
  have ht := (World.sees_tap.mp hx).2
  exact World.sees_tap.mpr ⟨hx.assigns, (ht.map (fun _ => f)).cool (by simp [h])⟩

private theorem eventually_list (b : TapList X) :
    ∀ᶠ t in atTop, ∀ L : ScaledModel v κ, b.read L.series A ≤ Read.tap (up t) (fun _ => id) := by
  induction b using TapList.induct with
  | zero => simp
  | ask f a =>
    filter_upwards [eventually_ge_atTop a] with t ht L
    rw [TapList.read_ask]
    exact tap_le_id _ _ ht f
  | add _ _ hs hr =>
    filter_upwards [hs, hr] with t h₁ h₂ L
    rw [TapList.read_add]
    exact sup_le (h₁ L) (h₂ L)

variable [Profiles]

private theorem eventually_slot (i : D) (j : Fin N) :
    ∀ᶠ t in atTop, ∀ L : ScaledModel v κ, P.slot L δ i j ≤ Read.tap (up t) (fun _ => id) := by
  obtain ⟨a, ha⟩ :=
    ((P.band i j).window_lid 0 (P.top i j) (δ i + (P.win i).slope v κ)).bdd
  filter_upwards [eventually_ge_atTop a] with t ht L
  unfold slot
  refine ((P.win i).read_le_tap_top L ?_).trans (tap_le_id _ _ ht _)
  intro r hr
  specialize ha r ((P.band i j).pos.trans_le hr.1)
  rw [Band.lid_of_mem _ _ _ _ hr] at ha
  exact (le_max_right ..).trans ha

variable [Fintype D] [Costs]

theorem read_bounded (s : J) :
    ∃ M, ∀ L : ScaledModel v κ, (P.read L δ s).cost ≤ const L.U M := by
  obtain ⟨t, ht, hb, hw⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((eventually_list (A := A) v κ (P.tap s)).and
      (eventually_all.mpr fun i => eventually_all.mpr (P.eventually_slot v κ δ i)))).exists
  refine ⟨A.drift (up t), fun L => ?_⟩
  rw [← mk_const, ← Read.cost_tap_drift ht]
  apply Read.cost_mono
  refine sup_le (hb L) (Finset.sup_le fun i _ => Finset.sup_le fun j _ => ?_)
  split
  · exact hw i j L
  · exact bot_le

variable [Fintype J] {v κ}

theorem cost_eq (L : ScaledModel v κ) :
    const L.U (P.cost L δ) = ∑ s, (P.read L δ s).cost := by
  rw [cost, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨M, h⟩ := P.read_bounded v κ δ s
  exact const_st_of_nonneg (Read.cost_nonneg _) (h L)

theorem bounded : P.Bounded := by
  intro v κ δ
  choose M hM using P.read_bounded v κ δ
  refine ⟨∑ s, M s, fun L => (const_le (u := L.U)).mp ?_⟩
  rw [const_abs, cost_eq, abs_of_nonneg (Finset.sum_nonneg fun _ _ => Read.cost_nonneg _), map_sum]
  exact Finset.sum_le_sum fun s _ => hM s L

end OAI.NumberTheory.Beal.WindowPrice.Mux
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Sensor.Signals

/-! Relating page readings to hearing the combined signal through the cap. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

open World

section

variable {W : World L.series} {I : Sector} {p : Probe L.series I L.R}
    {x y : W.Val L.R}

theorem has_add_left (hx : W.Has p x) :
    W.Has p (x+y) ↔ W.Has p y :=
  ⟨fun h => by simpa using h.sub hx, hx.add⟩

theorem has_add_right (hy : W.Has p y) :
    W.Has p (x+y) ↔ W.Has p x := by
  rw [add_comm, has_add_left hy]

/-- Isolate a term by subtraction. -/
theorem has_of_sum {ι : Type} [Fintype ι] (j : ι) {f : ι → W.Val L.R}
    (hs : W.Has p (∑ i, f i))
    (hf : ∀ i ≠ j, W.Has p (f i)) :
    W.Has p (f j) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hs
  exact (has_add_right (has_sum fun i hi => hf i (Finset.mem_erase.mp hi).1)).mp hs

end

/-! ## Pages -/

section

variable (W : World L.series)

def sIn (x : W.Val (fun _ => J → X)) (i : D) (j : Fin N) : W.Val L.R :=
  fun k w => R.sig i k (x k w (P.page i j))

def sOut (x : W.Val (fun _ => J → X)) (i : D) (j : Fin N) : W.Val L.R :=
  fun k w => R.sigCoeff i j k * R.sIn W x i j k w

def sMix (x : W.Val (fun _ => J → X)) (i : D) : W.Val L.R :=
  fun k w => R.sigMix i k (x k w)

variable {W} {x : W.Val (fun _ => J → X)}

theorem sMix_eq (i : D) :
    R.sMix W x i = ∑ j, R.sOut W x i j := by
  funext k w
  simp [sMix, sOut, sIn, sigMix]

variable [Finite X] [Nonempty X] [Fintype J]

theorem sees_pageBase :
    W.Sees R.pageBase x ↔
      ∀ s, (W.shift (-up (S.raiseBy T s))).Sees (R.bare s) (fun k w => x k w s) := by
  rw [pageBase, sees_pi]
  exact forall_congr' fun _ => sees_raise (R.raise_nonneg _)

theorem typed_sIn (hx : W.Sees R.pageBase x) (i : D) (j : Fin N) :
    W.Typed (P.win i).cut.I (R.sIn W x i j) :=
  (assigns_pi.mp hx.assigns (P.page i j)).typed (R.sig_typed i)

theorem at_sIn (hx : W.Sees R.pageBase x) (i : D) (j : Fin N) :
    W.At (up ((S.port T i).level j)) (R.sIn W x i j) := by
  have h := ((R.sees_pageBase.mp hx (P.page i j)).assigns.zero.map (R.sig i))
  rw [shift_at, sub_neg_eq_add, zero_add, at_slot] at h
  exact h

variable [Profiles]

def channel (_R : S.Run T L) (lower : Bool) (i : D) (j : Fin N) : ℝ → ℝ :=
  (S.port T i).channel (S.curve T i (P.core i)) lower j

theorem channel_iff (hx : W.Sees R.pageBase x) (lower : Bool) (i : D) (j : Fin N) :
    W.Has (L.view (P.win i).cut .id 0 (R.channel lower i j)) (R.sOut W x i j) ↔
      (W.shift (-up (S.raiseBy T (P.page i j)))).Has
        (L.view (P.win i).cut .id 0 (S.depth T lower i j)) (R.sIn W x i j) := by
  rw [at_slot]
  exact has_mul_iff ((S.port T i).radial_channel _ _ (R.ok.curve _ _))
    ((R.ok.port i).level j) (R.val_sigCoeff i j) (R.typed_sIn hx i j) (R.at_sIn hx i j)

variable [Fintype D]

theorem sees_pages (lower : Bool) :
    W.Sees (R.pages lower) x ↔ W.Sees R.pageBase x ∧
      ∀ i j, W.Has (L.view (P.win i).cut .id 0 (R.channel lower i j)) (R.sOut W x i j) := by
  rw [pages, sees_pi]
  simp only [sees_raise (R.raise_nonneg _), pageRead, sees_sup,
    sees_finset_sup, Finset.mem_univ, forall_true_left]
  constructor
  · intro h
    have hb := R.sees_pageBase.mpr fun s => (h s).1
    refine ⟨hb, fun i j => (R.channel_iff hb _ _ _).mpr ?_⟩
    have hh := ((h (P.page i j)).2.2 i).2 j
    rw [ite_eq_left rfl, sees_read (R.sig_typed i)] at hh
    exact hh.2
  · rintro ⟨hb, hh⟩ s
    have h := R.sees_pageBase.mp hb s
    refine ⟨h, h.assigns, fun i => ⟨h.assigns, fun j => ?_⟩⟩
    split
    · subst s
      exact (sees_read (R.sig_typed i)).mpr ⟨h.assigns, (R.channel_iff hb lower i j).mp (hh i j)⟩
    · exact sees_bot.mpr h.assigns

/-- Upper bound: separate slot readings suffice to hear through the cap. -/
theorem signal_upper (hx : W.Sees (R.pages false) x) (i : D) (a : P.Piece i) :
    W.Has (L.view (focus P i a) .id 0 (R.cap i a)) (R.sMix W x i) := by
  obtain ⟨hb, hs⟩ := (R.sees_pages false).mp hx
  rw [sMix_eq]
  refine has_sum fun j _ => ?_
  by_cases ha : a = P.core i
  · subst a
    specialize hs i j
    rw [channel, Port.channel_upper] at hs
    exact hs
  · exact has_mul_auto (R.radial_cap _ _) ((R.ok.port i).level j)
      (R.val_sigCoeff i j) (R.typed_sIn hb i j) (R.at_sIn hb i j)
      (fun r hr => listen_eq_zero.mpr (R.ok.exterior i j ha r hr))

/-- Lower bound: the cap suffices for the lower slot readings. -/
theorem signal_lower (hb : W.Sees R.pageBase x)
    (hs : ∀ i a, W.Has (L.view (focus P i a) .id 0 (R.cap i a)) (R.sMix W x i)) :
    W.Sees (R.pages true) x := by
  refine (R.sees_pages true).mpr ⟨hb, fun i j => ?_⟩
  specialize hs i (P.core i)
  rw [sMix_eq] at hs
  have hc := R.ok.curve i (P.core i)
  have hrad := (S.port T i).radial_channel true j hc
  -- At the lower channel profile all but one summand are automatic.
  refine has_of_sum j (hs.mono ?_) ?_
  · exact L.view_mono hrad hc.radial_cap (fun _ => (S.port T i).channel_le true j hc)
  · exact fun k hne => has_mul_auto hrad ((R.ok.port i).level k)
      (R.val_sigCoeff i k) (R.typed_sIn hb i k) (R.at_sIn hb i k)
      (fun _ => (R.ok.port i).listen_other j hne)

end

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Sensor.Noises

/-! Noise readings and recovery. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

open World

variable (W : World L.series)

def nIn (x : W.Val R.Random) (u : P.Noise) : W.Val L.R :=
  fun k w => R.noise k (x k w u)

def nOut (x : W.Val R.Random) (i : D) (a : P.Piece i) (j : Fin (N+1)) : W.Val L.R :=
  fun k w => R.noiseCoeff i j a k * R.nIn W x ⟨i,j,a⟩ k w

def nBlock (x : W.Val R.Random) (i : D) (a : P.Piece i) : W.Val L.R :=
  fun k w => R.noiseMix i a k (x k w)

def nMix (x : W.Val R.Random) (i : D) : W.Val L.R :=
  ∑ a, R.nBlock W x i a

variable {W} {x : W.Val R.Random}

theorem nBlock_eq (i : D) (a : P.Piece i) :
    R.nBlock W x i a = ∑ j, R.nOut W x i a j := by
  funext k w
  simp [nBlock, noiseMix, nOut, nIn]

variable [Fintype D]

theorem sees_noiseBase :
    W.Sees R.noiseBase x ↔
      ∀ u, (W.shift (-up (P.level S.h T u))).Assigns (R.atom u) (fun k w => x k w u) := by
  rw [noiseBase, sees_pi]
  exact forall_congr' fun _ => (sees_raise (R.level_nonneg _)).trans sees_bot

theorem typed_nIn (hx : W.Sees R.noiseBase x) (u : P.Noise) :
    W.Typed u.2.2.val (R.nIn W x u) :=
  (assigns_pi.mp hx.assigns u).typed (R.noise_typed u)

theorem at_nIn (hx : W.Sees R.noiseBase x) (u : P.Noise) :
    W.At (up (P.level S.h T u)) (R.nIn W x u) := by
  have h := ((R.sees_noiseBase.mp hx u).zero.map R.noise)
  rw [shift_at, sub_neg_eq_add, zero_add] at h
  exact h

/-- Other pieces are invisible. -/
theorem apart_block (hx : W.Sees R.noiseBase x) (i : D)
    (a b : P.Piece i) (hne : b ≠ a) (f : ℝ → ℝ) :
    W.Has (L.view (focus P i a) .id 0 f) (R.nBlock W x i b) := by
  have ha : a.val.Apart b.val :=
    (P.win i).cut.partition_parts.apart a.property b.property
      (fun h => hne (Subtype.ext h.symm))
  rw [nBlock_eq]
  refine has_sum fun j _ => has_auto_apart ?_ ?_ (focus P i b).le ha
  · exact (R.typed_nIn hx ⟨i,j,b⟩).map (fun k z => R.noiseCoeff i j b k * z)
  · rw [up_zero]
    exact hx.assigns.zero.map (fun k y => R.noiseCoeff i j b k * R.noise k (y ⟨i,j,b⟩))

variable [Profiles]

/-- All noise terms through the cap are automatic. -/
theorem auto_cap (hx : W.Sees R.noiseBase x) (i : D) (a : P.Piece i) :
    W.Has (L.view (focus P i a) .id 0 (R.cap i a)) (R.nMix W x i) := by
  refine has_sum fun b _ => ?_
  by_cases h : b = a
  · subst b
    rw [nBlock_eq]
    exact has_sum fun j _ =>
      has_mul_auto (R.radial_cap _ _) (R.level_nonneg ⟨i,j,a⟩) (R.val_noiseCoeff i j a)
        ((R.typed_nIn hx ⟨i,j,a⟩).mono (focus P i a).le)
        (R.at_nIn hx ⟨i,j,a⟩) (fun r _ => (S.curve T i a).listen_cap r j)
  · exact R.apart_block hx _ _ _ h _

theorem ear_iff (hx : W.Sees R.noiseBase x) (i : D) (a : P.Piece i) (j : Fin (N+1))
    {f : ℝ → ℝ} (hf : Radial 0 f) :
    W.Has (L.view (focus P i a) .id 0 f) (R.nOut W x i a j) ↔
      (W.shift (-up (P.level S.h T ⟨i,j,a⟩))).Has
        (L.win a.val .id 0 (R.ear ⟨i,j,a⟩ f)) (R.nIn W x ⟨i,j,a⟩) :=
  (has_mul_iff (c := focus P i a) hf (R.level_nonneg ⟨i,j,a⟩) (R.val_noiseCoeff i j a)
    ((R.typed_nIn hx ⟨i,j,a⟩).mono (focus P i a).le) (R.at_nIn hx ⟨i,j,a⟩)).trans
      (has_piece_iff (shift_typed.mpr (R.typed_nIn hx ⟨i,j,a⟩)))

theorem sees_noises {f : P.Noise → ℝ → ℝ} (hf : ∀ u, Radial 0 (f u)) :
    W.Sees (R.noises f) x ↔ W.Sees R.noiseBase x ∧
      ∀ i a j, W.Has (L.view (focus P i a) .id 0 (f ⟨i,j,a⟩)) (R.nOut W x i a j) := by
  rw [noises, sees_pi]
  simp only [sees_raise (R.level_nonneg _), noiseRead, sees_read (R.noise_typed _)]
  constructor
  · intro h
    have hb := R.sees_noiseBase.mpr fun u => (h u).1
    exact ⟨hb, fun i a j => (R.ear_iff hb _ _ _ (hf _)).mpr (h ⟨i,j,a⟩).2⟩
  · rintro ⟨hb, h⟩ ⟨i,j,a⟩
    exact ⟨R.sees_noiseBase.mp hb _, (R.ear_iff hb i a j (hf _)).mp (h i a j)⟩

/-- Recover full individual noise readings by supplementing the mix with
the complementary readings. -/
theorem noise_recover (hx : W.Sees (R.noises R.extraMode) x)
    (hs : ∀ i a, W.Has (L.view (focus P i a) .id 0 (R.full i a)) (R.nMix W x i)) :
    W.Sees (R.noises R.winMode) x := by
  obtain ⟨hb, h⟩ := (R.sees_noises R.radial_extra).mp hx
  refine (R.sees_noises R.radial_win).mpr ⟨hb, fun i a j => ?_⟩
  have hc := R.ok.curve i a
  have hBlock := has_of_sum a (hs i a) (fun _ hne => R.apart_block hb _ _ _ hne _)
  let c := S.curve T i a
  -- Hear through full = pay ∪ comp.
  have e : R.winMode ⟨i,j,a⟩ = fun r => max (c.pay j r) (c.comp j r) :=
    funext fun _ => (c.max_pay_comp ..).symm
  rw [e, ← L.view_sup (hc.radial_pay j) (hc.radial_comp j), has_sup]
  refine ⟨?_, h i a j⟩
  -- Through pay, isolate this term of the sum, since the others are
  -- available from their complementary readings.
  rw [nBlock_eq] at hBlock
  refine has_of_sum j (hBlock.mono (L.view_mono (hc.radial_pay j) hc.radial_full
    (fun r _ => c.pay_le_full j r))) ?_
  exact fun k hne => (h i a k).mono
    (L.view_mono (hc.radial_pay j) (hc.radial_comp k) (fun r _ => c.pay_le_comp hne.symm r))

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Sensor.Combine

/-! The combined transmission and its recovery bounds. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

open World

variable [Fintype J] [Fintype D] [Finite X] [Nonempty X]

variable {W : World L.series} {z : W.Val R.Data}

theorem sees_transcript (f : ∀ i, P.Piece i → ℝ → ℝ) :
    W.Sees (R.transcript f) z ↔
      W.Sees R.pageBase (fun k w => (z k w).1) ∧
      W.Sees R.noiseBase (fun k w => (z k w).2) ∧
      ∀ i a, W.Has (L.view (focus P i a) .id 0 (f i a))
        (R.sMix W (fun k w => (z k w).1) i + R.nMix W (fun k w => (z k w).2) i) := by
  have he i :
      (fun k w => R.mix i k (z k w)) =
      (R.sMix W (fun k w => (z k w).1) i + R.nMix W (fun k w => (z k w).2) i) := by
    funext k w
    simp [mix, nMix, nBlock, sMix]
  rw [transcript, sees_sup, ← and_assoc, ← sees_prod]
  refine and_congr_right (a := W.Sees R.base z) fun h => ?_
  simp only [send, sees_finset_sup, sees_read (R.mix_typed _), he, h.assigns,
    Finset.mem_univ, forall_true_left, true_and]

variable [Profiles]

/-- Sending through the cap costs at most the upper pages plus noise base. -/
theorem cap_upper :
    R.transcript R.cap ≤ (R.pages false).prod R.noiseBase := by
  refine Read.le_iff.mpr fun W z hz => ?_
  obtain ⟨hx, hy⟩ := sees_prod.mp hz
  exact (R.sees_transcript _).mpr ⟨((R.sees_pages _).mp hx).1, hy,
    fun i a => (R.signal_upper hx i a).add (R.auto_cap hy i a)⟩

/-- Lower pages recovered. -/
theorem pages_lower :
    (R.pages true).left R.seedEnv ≤ R.transcript R.full := by
  refine Read.le_iff.mpr fun W z hz => sees_left.mpr ⟨hz.assigns, ?_⟩
  obtain ⟨hb, hy, h⟩ := (R.sees_transcript _).mp hz
  refine R.signal_lower hb fun i a => ?_
  exact (has_add_right (R.auto_cap hy i a)).mp
    ((h i a).mono (L.view_mono (R.radial_cap i a) (R.radial_full i a)
      (fun r _ => (S.curve T i a).cap_le_full r)))

/-- Noise recovery. -/
theorem recover :
    (R.noises R.winMode).right R.pageEnv ≤ R.padded ⊔ R.side.left R.seedEnv := by
  refine Read.le_iff.mpr fun W z hz => sees_right.mpr ⟨hz.assigns, ?_⟩
  rw [padded, sees_sup, sees_sup, R.sees_transcript, sees_right, sees_left] at hz
  have hs := hz.2.2
  have ha := hs.assigns
  simp only [side, sees_finset_sup, sees_read (R.sigMix_typed _), ha, true_and,
    Finset.mem_univ, forall_true_left] at hs
  exact R.noise_recover hz.1.2.2 (fun i a => (has_add_left (hs i a)).mp (hz.1.1.2.2 i a))

theorem padded_lower :
    (R.pages true).cost + (R.noises R.winMode).cost ≤ R.padded.cost :=
  Read.cost_decouple' (R.pages_lower.trans le_sup_left) R.side R.recover

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Sensor.Toll

/-! Capacities used in the cost proof. -/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Sensor

open Cone OAI.NumberTheory.Transcendence.Arith ProbeCalculus Profile Asymptotic MeasureTheory

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (L : ScaledModel v κ) {f g : ℝ → ℝ}

/-- Space taken up by a scalar profile. -/
def toll (I : Sector) (f : ℝ → ℝ) : Asymptotic L.U :=
  Asymptotic.mk L.U fun k => ∫ r, f r ∂(L.lab k.1).μ I (L.b k.1)

theorem len_win [L.WindowLaws] (I : Sector) (hf : Radial 0 f) :
    (L.win I .id 0 f).len = toll L I f := by
  simpa only [up_zero, Probe.cap_zero, sub_zero, LocalModel.μShape_id, toll] using
    L.win_cap_μ (I := I) (S := .id) hf

theorem toll_sub [Bose] (I : Sector) (hf : Radial 0 f) (hg : Radial 0 g) :
    toll L I f - toll L I g = toll L I (fun r => f r - g r) := by
  rw [toll, toll, ← mk_sub, toll]
  exact congrArg _ (funext fun _ =>
    (integral_sub (integral_ready _ _ _ hf) (integral_ready _ _ _ hg)).symm)

section Curve

variable [Bose] {N : ℕ} {c : Curve N}

theorem toll_resid [L.WindowLaws] (p : Cut) (hc : c.Valid) :
    (L.view p .id 0 c.full).defect (L.view p .id 0 c.cap) = toll L p.J c.resid := by
  rw [ScaledModel.view, ScaledModel.view, Probe.defect_focus _ _ _ p.le,
    Probe.defect_of_ge
      (L.win_mono hc.radial_cap hc.radial_full (fun r _ => c.cap_le_full r)),
    len_win _ _ hc.radial_full, len_win _ _ hc.radial_cap,
    toll_sub _ _ hc.radial_full hc.radial_cap]
  rfl

theorem toll_savings (I : Sector) (hc : c.Valid) :
    ∑ j, (toll L I (listen (c.level j) (c.slope j) c.full) -
      toll L I (listen (c.level j) (c.slope j) (c.comp j))) =
      toll L I c.resid := by
  have hf j := radial_listen (hc.level j) (hc.slope j) hc.radial_full
  have hg j := radial_listen (hc.level j) (hc.slope j) (hc.radial_comp j)
  simp only [toll_sub L I (hf _) (hg _)]
  unfold toll
  rw [← mk_sum]
  congr 1
  funext k
  rw [← integral_finsetSum]
  · exact integral_congr_ae ((μ_ae_pos _ _ _).mono fun _ hr => hc.sum_savings hr)
  · exact fun j _ => (integral_ready _ _ _ (hf j)).sub (integral_ready _ _ _ (hg j))

end Curve

theorem slot_defect [L.WindowLaws] (p : Cut) (hf : Window 0 f) (hg : Window 0 g) :
    (L.view p .id 0 f).defect (L.view p .id 0 g) ≤
      const L.U (p.J.mass * ∫ r, |f r - g r| ∂logHaar) := by
  have hi : Integrable (fun r => f r - g r) logHaar := by
    simpa only [sub_zero] using hf.logIntegrable.sub' hg.logIntegrable
  have hp : Integrable (fun r => max (f r - g r) 0) logHaar :=
    hi.sup (integrable_zero ..)
  rw [L.view_defect hf.toRadial hg.toRadial hp, Shape.card_id, Nat.cast_one, one_mul, const_le]
  refine mul_le_mul_of_nonneg_left (integral_mono hp hi.abs ?_) measureReal_nonneg
  exact fun _ => max_le (le_abs_self _) (abs_nonneg _)

end OAI.NumberTheory.Beal.Sensor
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Sensor.NoiseCost

/-! Accounting for noise and residual costs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

variable [Fintype D]

/-- Noise capacities (relative to seed floors). -/
def space (f : P.Noise → ℝ → ℝ) :=
  ∑ u : P.Noise, toll L u.2.2.val (R.ear u (f u))

/-- Residual space, total. -/
def excess (_R : S.Run T L) :=
  ∑ i, ∑ a : P.Piece i, toll L a.val (S.curve T i a).resid

/-- Net noise capacity: full less extra. -/
theorem space_sub [Bose] : R.space R.winMode - R.space R.extraMode = R.excess := by
  rw [space, space, ← Finset.sum_sub_distrib]
  unfold Noise
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ =>
    toll_savings (c := S.curve T i a) L a.val (R.ok.curve i a)

variable [Profiles]

theorem noises_ub {f : P.Noise → ℝ → ℝ} (hf : ∀ u, Radial 0 (f u)) :
    (R.noises f).UB R.noiseBase (R.space f) := by
  refine Read.ub_finset_sup fun u _ => ?_
  refine Read.UB.comap (.of_forall fun _ _ _ _ h => h u) ?_
  let p : Probe L.series u.2.2.val L.R := .tap 0
  have h := Probe.ub_raise_read (L.win u.2.2.val .id 0 (R.ear u (f u))) p
    (R.noise_typed u) (R.level_nonneg u)
  have hr := R.radial_ear u (hf u)
  unfold p at h
  rw [Probe.read_tap (R.noise_typed u), Read.tap_zero,
    Probe.defect_tap_right (L.tap_le_win_zero hr), Probe.cap_zero, len_win _ _ hr] at h
  exact h

variable [Bose]

omit [Fintype D] in
private theorem fill (u : P.Noise) :
    toll L u.2.2.val (R.ear u (R.winMode u)) ≤
      (R.noiseRead u (R.winMode u)).cost := by
  have hr := R.radial_ear u (R.radial_win u)
  rw [← len_win _ _ hr, noiseRead]
  rcases u with ⟨i,j,a⟩
  let c := S.curve T i a
  have hc : c.Valid := R.ok.curve i a
  have hpos := add_pos_of_pos_of_nonneg hc.Q (hc.slope j)
  rw [L.win_congr hr (Radial.hinge 0 (c.H - c.level j) hpos) (fun _ h => hc.listen_full h j)]
  exact L.win_seed R.scale _ R.σ _ hpos

/-- The seed noise fills all of the space heard on it through the full profile. -/
theorem noise_full :
    (R.noises R.winMode).cost = R.noiseBase.cost + R.space R.winMode := by
  refine le_antisymm (R.noises_ub R.radial_win).cost ?_
  rw [noises, noiseBase, Read.pi_cost, Read.pi_cost, space, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [Read.cost_raise _ (R.level_nonneg u), Read.cost_bot, zero_add,
    Read.cost_raise _ (R.level_nonneg u), add_comm]
  exact add_le_add (R.fill u) le_rfl

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Sensor.PageCost

/-! Accounting for pages in the sensor transmission. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

open MeasureTheory

variable [Finite X] [Nonempty X] [Fintype D]

private theorem at_target (s : J) :
    R.pageRead S.target s = if R.live then P.read L S.δ s else ⊥ := by
  by_cases h : R.live
  · unfold pageRead bare sig
    simp only [h, ite_true]
    rfl
  rw [ite_eq_right h, pageRead, bare, ite_eq_right h, TapList.read_zero, bot_sup_eq]
  refine le_bot_iff.mp (Finset.sup_le fun i _ => Finset.sup_le fun j _ => ?_)
  split
  · refine Read.le_iff.mpr fun W x hx => (World.sees_read (R.sig_typed i)).mpr ⟨hx.assigns, ?_⟩
    simp only [sig, ite_eq_right h]
    exact W.has_const _ _
  · exact le_rfl

variable [Fintype J]

private theorem sum_price_le (lower : Bool) {f g : D → Fin N → ℝ → ℝ}
    (h : ∀ i j,
      (L.view (P.win i).cut .id 0 (f i j)).defect (L.view (P.win i).cut .id 0 (g i j)) ≤
        const L.U (S.slotErr T lower i j)) :
    ∑ s, (R.pageRead f s).cost ≤ ∑ s, (R.pageRead g s).cost + const L.U (S.error T lower) := by
  rw [error, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => Read.UB.cost ?_
  rw [pageRead, pageRead, map_sum]
  refine Read.UB.sup_left (Read.ub_finset_sup fun i _ => ?_) _
  rw [map_sum]
  refine Read.ub_finset_sup fun j _ => ?_
  split
  · exact (Probe.read_ub (R.sig_typed i) _ _).weaken (h i j)
  · exact (Read.ub_refl _).weaken ((Probe.defect_nonneg ..).trans (h i j))

/-- Page floor cost. -/
def pageBill (_R : S.Run T L) :=
  ∑ s, const L.U (A.drift (up (S.raiseBy T s)))

variable [Costs] [Profiles]

private theorem sum_target :
    ∑ s, (R.pageRead S.target s).cost = const L.U R.protocol := by
  simp only [R.at_target, protocol]
  split
  · rw [P.cost_eq]
  · simp

/-- Cost of shifted pages, with error. -/
theorem pages_cost (lower : Bool) :
    |(R.pages lower).cost - R.pageBill - const L.U R.protocol| ≤
      const L.U (S.error T lower) := by
  rw [pages, Read.pi_cost]
  simp only [Read.cost_raise _ (R.raise_nonneg _),
    Read.cost_tap_drift (R.raise_nonneg _), onPage, mk_const]
  rw [Finset.sum_add_distrib, pageBill, add_sub_cancel_right, ← R.sum_target,
    abs_sub_le_iff]
  have ht i j : Window 0 (S.target i j) := (P.band i j).window_lid ..
  constructor
  · exact sub_le_iff_le_add'.mpr (R.sum_price_le lower fun i j =>
      slot_defect L _ (R.ok.window lower i j) (ht i j))
  · refine sub_le_iff_le_add'.mpr (R.sum_price_le lower fun i j => ?_)
    rw [slotErr]
    simpa only [abs_sub_comm (S.target i j _)] using
      slot_defect L (P.win i).cut (ht i j) (R.ok.window lower i j)

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
end
end

end

/-! Bracket inequality from recovery and accounting. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

variable [Fintype J] [Fintype D] [Finite X] [Nonempty X]

omit [Finite X] [Nonempty X] in
theorem outer_backing [Costs] :
    outer L.u (LocalModel.U L.B) R.backing = R.pageBill + R.noiseBase.cost + R.excess := by
  rw [backing, outer_mk, mk_add, mk_add,
    pageBill, noiseBase, Read.pi_cost, excess]
  rw [mk_const, map_sum, mk_sum, mk_sum]
  simp only [Read.raise_bot (R.level_nonneg _),
    Read.cost_tap_drift (R.level_nonneg _), mk_sum]
  rfl

variable [Profiles]

/-- Cost of padding with complementary profiles. -/
theorem padding :
    R.padded.cost ≤ (R.transcript R.full).cost + R.space R.extraMode := by
  have hb : R.noiseBase.right R.pageEnv ≤ R.transcript R.full :=
    (le_trans (b := R.base) le_sup_right le_sup_left)
  exact ((((R.noises_ub R.radial_extra).comap (.of_forall fun _ => Env.local_snd)).sup_left
    (R.transcript R.full)).mono le_rfl (sup_le le_rfl hb)).cost

variable [Bose]

/-- The part above the noise cap costs at most the residual capacities. -/
theorem residual_ub :
    (R.transcript R.full).UB (R.transcript R.cap) R.excess := by
  refine Read.UB.sup_left (Read.ub_finset_sup fun i _ => Read.ub_finset_sup fun a _ => ?_) _
  exact (Probe.read_ub (R.mix_typed i) _ _).weaken
    (toll_resid L (focus P i a) (R.ok.curve i a)).le

theorem cost_upper :
    (R.transcript R.full).cost ≤ (R.pages false).cost + R.noiseBase.cost + R.excess := by
  rw [← Read.prod_cost]
  exact R.residual_ub.cost.trans (add_le_add (Read.cost_mono R.cap_upper) le_rfl)

theorem cost_lower :
    (R.pages true).cost + R.noiseBase.cost + R.excess ≤ (R.transcript R.full).cost := by
  have h := R.padded_lower.trans R.padding
  rw [noise_full, ← add_assoc] at h
  rw [← space_sub, ← add_sub_assoc, sub_le_iff_le_add]
  exact h

omit [Profiles] [Bose] in
private theorem subBacking {G : Type} [AddCommGroup G] (p b e a z : G) :
    p + b + e - (a + b + e) - z = p - a - z := by abel

theorem bracket_of_cost [Costs]
    (h : (R.transcript R.full).cost = outer L.u (LocalModel.U L.B) R.raw) : R.Bracket := by
  constructor
  · rw [← outer_le (v := LocalModel.U L.B), map_neg, map_sub, map_sub,
      outer_const, outer_const, ← h, R.outer_backing]
    refine le_trans ?_ (sub_le_sub (sub_le_sub R.cost_lower le_rfl) le_rfl)
    rw [subBacking]
    exact (abs_le.mp (R.pages_cost true)).1
  · rw [← outer_le (v := LocalModel.U L.B), map_sub, map_sub,
      outer_const, outer_const, ← h, R.outer_backing]
    refine le_trans (sub_le_sub (sub_le_sub R.cost_upper le_rfl) le_rfl) ?_
    rw [subBacking]
    exact (abs_le.mp (R.pages_cost false)).2

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
