module

public import OAI.NumberTheory.Beal.Calibration.SweepInstantiate
public import OAI.NumberTheory.Beal.WindowPrice.System
import OAI.NumberTheory.Beal.Calibration.SweepDither
import OAI.NumberTheory.Beal.Calibration.SweepBookkeeping
import OAI.NumberTheory.Beal.Packet.Laws
public import OAI.NumberTheory.Beal.Angle
public import OAI.NumberTheory.Beal.Asymptotic
public import OAI.NumberTheory.Beal.Band
public import OAI.NumberTheory.Beal.Calibration.SweepDefinitions
public import OAI.NumberTheory.Beal.Calibration.SweepProtocol
public import OAI.NumberTheory.Beal.Calibration.SweepSetup
public import OAI.NumberTheory.Beal.Cone.Environment
public import OAI.NumberTheory.Beal.Packet
public import OAI.NumberTheory.Beal.ProbeCalculus.Definitions
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws
public import OAI.NumberTheory.Beal.Rate
public import OAI.NumberTheory.Beal.ScaledModel
public import OAI.NumberTheory.Beal.ScaledModel.Series
public import OAI.NumberTheory.Beal.WindowPrice.Read
public import OAI.NumberTheory.Beal.WindowPrice.Test
public import OAI.NumberTheory.Beal.WindowPrice.TestPrice
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import OAI.NumberTheory.Beal.JetBounds.JetLaws
import OAI.NumberTheory.Beal.JetBounds.MarkerReadings
public import OAI.NumberTheory.Beal.Profile.Rules
import OAI.NumberTheory.Beal.Packet.Bounds
public import OAI.NumberTheory.Beal.Cone.Sector
public import OAI.NumberTheory.Beal.Cut
import OAI.NumberTheory.Beal.Packet.Sees
public import OAI.NumberTheory.Beal.Profile.Band
public import OAI.NumberTheory.Beal.Residue
public import OAI.NumberTheory.Beal.ScaledModel.ProfileRealization
public import OAI.NumberTheory.Transcendence.Arith.Place.FixedEmbedding

section
-- merged from OAI.NumberTheory.Beal.Calibration.SweepReduction

public section
noncomputable section
set_option autoImplicit false

open NumberField Real Module Matrix
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration
open Cone ProbeCalculus

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}

namespace SweepData

open WindowPrice Sweep OAI.NumberTheory.Transcendence.Arith Filter
open scoped Topology

variable {g : Rate} {v : FinPlace K}

/-- The rebate part of the estimate: saturated tags and affordable
markers supplying them. -/
@[expose] def TagEstimate (K : Type) [Field K] [NumberField K] (g : Rate) : Prop :=
  ∀ {q : ℕ} {A J : Type} [Fintype A] [DecidableEq A] [Fintype J]
    (s : SweepData K q A J) (_ : s.Valid g) {v : FinPlace K}
    (_ : PrimeOK g v) (_ : v.abv (discr K) = 1)
    {κ : ℝ} (_ : 0 < κ) (L : ScaledModel v κ),
    ∃ t : s.Tags L.series,
      t.Valid (tile v) (g.r 12000) ∧
      t.markers = (s.P.markers s.slots s.top).read L

variable [Fintype A]
variable {κ : ℝ} {s : SweepData K q A J}

private theorem raw_read (s : SweepData K q A J) (L : ScaledModel v κ) :
    (s.P.taps s.B s.h).read L = s.raw L.series := by
  simp only [Packet.taps, Packet.tap, Test.read_sum, Test.read_tap]
  rfl

private theorem pure (s : SweepData K q A J) : s.test.Pure :=
  (Test.all_add ..).mpr ⟨s.P.markers_pure _ _, (s.P.taps_taps _ _ _).pure⟩

private theorem st_le_sub {ι : Type} {u : Ultrafilter ι}
    {x : Asymptotic u} {a b : ℝ} (hx : 0 ≤ x)
    (h : x + Asymptotic.const u a ≤ Asymptotic.const u b) :
    Asymptotic.st x + a ≤ b := by
  rw [← le_sub_iff_add_le, ← map_sub] at h
  rwa [← le_sub_iff_add_le, ← Asymptotic.const_le (u := u), Asymptotic.const_st_of_nonneg hx h]

variable [DecidableEq A] [Nonempty A] [Fintype J]

private theorem warm_bound
    (hn : NoiseEstimate K g) (ht : TagEstimate K g)
    (hs : s.Valid g) (hp : PrimeOK g v) (hu : v.abv (discr K) = 1)
    (hk : 0 < κ) (L : ScaledModel v κ) :
    L.testPrice.cost s.test / (q * s.P.angle.ω * Fintype.card A) ≤ s.pred + g.r 7500 := by
  obtain ⟨c, e, hc, herr, hb⟩ := hn s hs hp L.series
  obtain ⟨t, ht, hm⟩ := ht s hs hp hu hk L
  have hd := Tags.dither hs ht hb le_rfl
  rw [hm, ← raw_read, ← Test.read_add] at hd
  refine (dither_testPrice hs hs.base_le_top ?_ hc (st_le_sub (Read.cost_nonneg _) hd)).trans
    (add_le_add le_rfl herr)
  exact fun D => (s.P.angle.leaf_len_le D).trans (by linarith [s.P.angle.pos])

private theorem cold_bound (S : WindowPrice.System K)
    (hn : NoiseEstimate K g) (ht : TagEstimate K g)
    (hs : s.Valid g) (hp : PrimeOK g v) (hu : v.abv (discr K) = 1) :
    S.C.cost s.test / (q * s.P.angle.ω * Fintype.card A) ≤ s.pred + g.r 7500 := by
  have hd : 0 < q * s.P.angle.ω * Fintype.card A := by
    have := hs.q_pos
    have := s.P.angle.omega_pos
    positivity
  apply (div_le_iff₀ hd).mpr
  apply sub_nonpos.mp
  have hlim : Tendsto (fun κ : ℝ => κ * (s.test.fee / v.place.weight))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds
      (a := 0) (s := Set.Ioi (0 : ℝ)) ((tendsto_id (α := ℝ)).mul_const (s.test.fee / v.place.weight))
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with κ hk
  have hb : (S.W v κ).cost s.test / (q * s.P.angle.ω * Fintype.card A) ≤
      s.pred + g.r 7500 := by
    transfer_price S.W_transfer v hk
    exact warm_bound hn ht hs hp hu hk
  exact (sub_le_sub_left ((div_le_iff₀ hd).mp hb) _).trans (S.pf_single v hk s.pure)

/-- Reduction of the cold sweep bound to tag and noise estimates. -/
theorem sweepUpper_of_estimates (S : WindowPrice.System K)
    (hn : ∀ᶠ g in atTop, NoiseEstimate K g)
    (ht : ∀ᶠ g in atTop, TagEstimate K g) :
    ∀ᶠ g in atTop, SweepUpper K g S.C.cost := by
  filter_upwards [hn, ht, prime_unramified K] with g hn ht hp
  obtain ⟨v, hu, hp⟩ := hp
  intro q A J _ _ _ _ s hs
  exact cold_bound S hn ht hs hp hu

end SweepData
end OAI.NumberTheory.Beal.Calibration
end
end

end

public section
noncomputable section
set_option autoImplicit false

open NumberField Real Module Matrix
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration
open Cone ProbeCalculus

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}

namespace SweepData

open OAI.NumberTheory.Transcendence.Arith Sweep WindowPrice

variable [Fintype A] [DecidableEq A] [Fintype J]
variable {s : SweepData K q A J} {g : Rate}
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}

variable (r : L.SweepPack s.P.angle.cut (span g) (g.r 12000))

private def tags : s.Tags L.series where
  N := r.N
  probe j := r.jet (s.reb j).slot
  markers := (s.P.markers s.slots s.top).read L

private def slotEmb (hs : s.Valid g) : J ↪ Slot K :=
  ⟨fun j => (s.reb j).slot, hs.slot_injective⟩

private theorem joint (hs : s.Valid g) (a : A) :
    (s.atomTap (tile v) L.series ⊔ (tags r).single (tile v) (g.r 12000) a).cost =
      (s.atomTap (tile v) L.series).cost +
        Asymptotic.const L.U (s.P.angle.ω *
          ∑ j ∈ s.labels a, 2 * (s.band j).len * (g.r 12000 - s.base)) := by
  let b := (s.labels a).map (slotEmb hs)
  have hle : ∀ i ∈ b, i.band ≤ span g := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact hs.slot_le j
  have hd : (b : Set (Slot K)).Pairwise (fun i j => i.σ = j.σ →
      Disjoint (i.band : Set ℝ) (j.band : Set ℝ)) := by
    intro i hi j hj hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hj
    exact hs.slot_disjoint (fun hij => hne (congrArg _ hij))
  have h := r.joint (tile v).play (ModO.modO_rep _) hle hd hs.base_nonneg hs.base.2
  simp only [b, Finset.sup_map, Finset.sum_map, Angle.cut_J,
    Angle.mass_mid, mul_assoc] at h
  simp only [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
  exact h

private theorem tags_valid (hs : s.Valid g)
    (hm : ((s.P.markers s.slots s.top).read L).Bound (s.basal L.series)
      (Asymptotic.const L.U s.markerCost)) :
    (tags r).Valid (tile v) (g.r 12000) where
  markers := hm
  supply {W x} hx {a j} ha {d} hd i := by
    have hread := (s.P.sees_markers).mp hx
    have hmem : (s.reb j).slot ∈ s.slots a := by
      rw [hs.slots_eq]
      exact Multiset.mem_sum.mpr ⟨j, ha, by simp⟩
    have hfeed := s.P.feeds_out x a
      (show 4 * d ≤ s.top from le_trans (by gcongr; exact hd.2) hs.spacious)
      (hread.2 a _ hmem) i
    exact r.supply _ hfeed (hs.slot_le j) (hs.base_nonneg.trans hd.1) hd.2
  joint := joint r hs
  ceil j _ hd := r.ceil _ (hs.slot_le j) (hs.base_nonneg.trans hd.1) hd.2
  stable j _ hd a := r.stable _ a (hs.slot_le j) (hs.base_nonneg.trans hd.1) hd.2
  defect j d hd := by
    refine (r.defect _ (hs.slot_le j) (hs.base_nonneg.trans hd.1) hd.2 le_rfl).le.trans ?_
    simp [band, mul_assoc]

private theorem marker_bound [L.WindowLaws] (hs : s.Valid g) :
    ((s.P.markers s.slots s.top).read L).Bound (s.basal L.series)
      (Asymptotic.const L.U s.markerCost) := by
  refine Read.UB.bound (Read.UB.mono ?_ le_rfl (s.P.read_markers_le_tap L s.slots))
  simp only [hs.markers_eq, Test.read_sum, markerCost, Finset.mul_sum,
    map_sum, ← mul_assoc]
  exact Read.ub_finset_sup fun _ _ =>
    Read.ub_finset_sup fun _ _ => s.P.read_marker_ub L _ _ hs.base_le_top

theorem tagEstimate (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    [Profiles] [JetAPI K] (g : Rate) : TagEstimate K g := by
  intro q A J _ _ _ s hs v hp hu κ hk L
  obtain ⟨r⟩ := JetAPI.sweep L hk hu s.P.angle.cut (span g) (span_simple hp)
    (g.r 12000) (g.r_pos _)
  exact ⟨tags r, tags_valid r hs (marker_bound hs), rfl⟩

end SweepData
end OAI.NumberTheory.Beal.Calibration
