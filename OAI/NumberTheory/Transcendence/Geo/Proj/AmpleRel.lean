module

public import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.NumberTheory.Transcendence.Geo.Proj.LineExtension

/-!
# Relative ampleness

If L is ample over Y and Y has ample M, then L ⊗ f* M^n
is ample for n sufficiently large.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry Filter

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {X Y : Scheme.{0}} {L K : X.Line} {U V : X.Opens} {x : X}

/-- Restriction to U is ample. -/
abbrev IsAmpleOn (L : X.Line) (U : X.Opens) := (U.ι.lineMap L).IsAmple

theorem isAffineOpen_inf_unitOpen_iff (t : X.Raw) :
    IsAffineOpen (U ⊓ X.unitOpen t) ↔
      IsAffineOpen (U.toScheme.unitOpen (U.ι.rawMap t)) := by
  rw [← U.ι.preimage_unitOpen_of_open t U.ι.isOpenEmbedding.isOpenMap,
    ← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion U.ι,
    Scheme.Hom.image_preimage_eq_opensRange_inf, U.opensRange_ι]

theorem isAmpleOn_iff :
    L.IsAmpleOn U ↔ IsCompact (U : Set X) ∧
      ∀ x ∈ U, ∃ n : ℕ, 0 < n ∧ ∃ t : X.Raw, (L^n).RegOn U t ∧ IsUnit (t x) ∧
        IsAffineOpen (U ⊓ X.unitOpen t) := by
  constructor
  · intro h
    refine ⟨isCompact_iff_compactSpace.mpr h.compactSpace, fun x hx => ?_⟩
    obtain ⟨n, hn, s, hs, hu, ha⟩ := h.exists_affine ⟨x,hx⟩
    obtain ⟨t, rfl⟩ := U.ι.rawMap_surjective s
    rw [← map_pow, reg_pull_ι] at hs
    exact ⟨n, hn, t, hs, (U.ι.isUnit_rawMap _ _).mp hu, (isAffineOpen_inf_unitOpen_iff t).mpr ha⟩
  · rintro ⟨hc, h⟩
    refine ⟨isCompact_iff_compactSpace.mp hc, fun x => ?_⟩
    obtain ⟨n, hn, t, ht, hu, ha⟩ := h x.val x.property
    exact ⟨n, hn, _, by rwa [← map_pow, reg_pull_ι], (U.ι.isUnit_rawMap t x).mpr hu,
      (isAffineOpen_inf_unitOpen_iff t).mp ha⟩

theorem IsAmple.on (h : L.IsAmple) (hc : IsCompact (U : Set X)) :
    L.IsAmpleOn U :=
  have : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp hc
  h.pull_immersion U.ι

theorem IsAmpleOn.mono (h : L.IsAmpleOn V) (hi : U ≤ V) (hc : IsCompact (U : Set X)) :
    L.IsAmpleOn U := by
  have : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp hc
  unfold IsAmpleOn
  rw [← X.homOfLE_ι hi, Scheme.Hom.comp_lineMap]
  exact h.pull_immersion _

/-- The point is covered by an ample-style affine open. -/
private def Covered (L : X.Line) (x : X) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ s : X.Raw, (L^n).Reg s ∧ IsUnit (s x) ∧ IsAffineOpen (X.unitOpen s)

theorem eventually_isAmple_of_mixed [CompactSpace X]
    (hg : ∀ᶠ n : ℕ in atTop, (K^n).GloballyGenerated)
    (h : ∀ x : X, ∃ d : ℕ, 0 < d ∧ ∃ (k : ℕ) (s : X.Raw),
      (L^d * K^k).Reg s ∧ IsUnit (s x) ∧ IsAffineOpen (X.unitOpen s)) :
    ∀ᶠ n : ℕ in atTop, (L * K^n).IsAmple := by
  suffices ∀ᶠ n : ℕ in atTop, ∀ x : X, Covered (L * K^n) x from
    this.mono fun _ hc => ⟨inferInstance, hc⟩
  refine compact_eventually fun x => ?_
  obtain ⟨d, hd, k, s, hs, hx, ha⟩ := h x
  refine ⟨X.unitOpen s, (X.unitOpen s).isOpen.mem_nhds (hs.mem_unitOpen.mpr hx), ?_⟩
  obtain ⟨m, hgen⟩ := eventually_atTop.mp hg
  filter_upwards [eventually_ge_atTop (k+m)] with n hn y hy
  have : k+m ≤ n*d := hn.trans (Nat.le_mul_of_pos_right n hd)
  obtain ⟨t, ht, hu⟩ := hgen (n*d-k) (by omega) y
  refine ⟨d, hd, s * t, ?_, (hs.mem_unitOpen.mp hy).mul hu, ?_⟩
  · simpa only [mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : k ≤ n*d),
      mul_pow, ← pow_mul] using hs.mul ht
  · rw [Scheme.unitOpen_mul]
    exact ht.isAffineOpen_inf ha

theorem eventually_isAmple_of_cover [CompactSpace X] [QuasiSeparatedSpace X]
    (hg : ∀ᶠ n : ℕ in atTop, (K^n).GloballyGenerated)
    (h : ∀ x : X, ∃ (k : ℕ) (s : X.Raw),
      (K^k).Reg s ∧ x ∈ X.unitOpen s ∧ L.IsAmpleOn (X.unitOpen s)) :
    ∀ᶠ n : ℕ in atTop, (L * K^n).IsAmple := by
  refine eventually_isAmple_of_mixed hg fun x => ?_
  obtain ⟨k, s, hs, hx, h⟩ := h x
  obtain ⟨d, hd, t, ht, hu, ha⟩ := (isAmpleOn_iff.mp h).2 x hx
  obtain ⟨n, w, hw, e, ew⟩ := (hs.eventually_extend ht).exists
  exact ⟨d, hd, k*n, w, by rw [mul_comm, pow_mul]; exact hw,
    by rw [e x hx]; exact ((hs.mem_unitOpen.mp hx).pow n).mul hu, by rwa [ew]⟩

/-- Relative ampleness: ample over some cover by affine opens.
Includes quasi-compactness of f. -/
def IsRelAmple (L : X.Line) (f : X ⟶ Y) : Prop :=
  ∀ y : Y, ∃ W : Y.Opens, y ∈ W ∧ IsAffineOpen W ∧ L.IsAmpleOn (f ⁻¹ᵁ W)

variable {f : X ⟶ Y}

namespace IsRelAmple

theorem quasiCompact (h : L.IsRelAmple f) : QuasiCompact f := by
  let : IsZariskiLocalAtTarget (@QuasiCompact.{0}) :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _
      instHasAffinePropertyQuasiCompactCompactSpaceCarrierCarrierCommRingCat
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict fun y => ?_
  obtain ⟨W, hy, ha, hw⟩ := h y
  have := hw.compactSpace
  have : IsAffine W := ha
  exact ⟨W, hy, by infer_instance⟩

theorem isSeparated (h : L.IsRelAmple f) : IsSeparated f := by
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict fun y => ?_
  obtain ⟨W, hy, _, hw⟩ := h y
  have := hw.isSeparated
  exact ⟨W, hy, by infer_instance⟩

theorem eventually_isAmple (h : L.IsRelAmple f) {M : Y.Line} (hM : M.IsAmple) :
    ∀ᶠ n : ℕ in atTop, (L * f.lineMap M ^ n).IsAmple := by
  have := h.quasiCompact
  have := h.isSeparated
  have := hM.compactSpace
  have := hM.isSeparated
  have := QuasiCompact.compactSpace_of_compactSpace f
  have : X.IsSeparated := by
    constructor
    rw [← terminal.comp_from f]
    infer_instance
  refine eventually_isAmple_of_cover ?_ (fun x => ?_)
  · filter_upwards [hM.eventually_globallyGenerated] with n hn
    rw [← map_pow]
    exact hn.pull f
  · obtain ⟨W, hx, -, hw⟩ := h (f x)
    obtain ⟨k, -, s, hs, hu, ha, hi⟩ := hM.exists_unitOpen_le hx
    refine ⟨k, f.rawMap s, by rw [← map_pow]; exact hs.pull f, ?_⟩
    rw [← hs.preimage_unitOpen]
    exact ⟨hu, hw.mono (fun _ hy => hi hy)
      (QuasiCompact.isCompact_preimage (f := f) _ (Y.unitOpen s).isOpen ha.isCompact)⟩

end IsRelAmple

end OAI.NumberTheory.Transcendence.LineBundle
