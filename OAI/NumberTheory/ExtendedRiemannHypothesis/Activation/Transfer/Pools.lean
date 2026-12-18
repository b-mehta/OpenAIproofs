module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Basic
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Compactness
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Profile
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Momentum
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Topology.Compactness.Compact
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.TapPL
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Approx
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Read
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Radial
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Radial
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Path

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Gap

/-!
# Spectra at a fixed gap

We use all signals for the ring of a stage. The properties needing a tap at the
origin (notably the ideal property) are only asserted on that subring; it will
contain the finitely many signals used at the stage.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer

open Bose Set
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {R k L X : Type} [CommRing R] [Field k] {π : R →+* k}
  {T : Bose R L X} {m : ℕ} {x y : Signal R L X} {i j : ℕ} {P : Momentum}

/-- Pointwise success on a compact set gives success by a single certificate.
For the edge case of an empty set, assume an initial certificate exists. -/
lemma compact_tag {p : ℕ} {D : Set Momentum} (hD : IsCompact D) {g : Momentum → ℝ}
    (hg : ContinuousOn g D) (init : ∃ f, T.Tag p i x f)
    (h : ∀ P ∈ D, ∃ f, T.Tag p i x f ∧ (g P : EReal) < f.eval P) :
    ∃ f, T.Tag p i x f ∧ ∀ P ∈ D, (g P : EReal) < f.eval P := by
  let U : {f : PL // T.Tag p i x f} → Set D :=
    fun f => {P | (g P : EReal) < f.val.eval P}
  have := isCompact_iff_compactSpace.mp hD
  have : Nonempty {f : PL // T.Tag p i x f} := ⟨⟨_, init.choose_spec⟩⟩
  refine (isCompact_univ.elim_directed_cover U ?_ ?_ ?_).elim fun f hf =>
    ⟨_, f.property, fun P hp => hf (mem_univ (⟨P, hp⟩ : D))⟩
  · exact fun f => isOpen_lt (continuous_coe_real_ereal.comp hg.domRestrict)
      (f.val.continuous_eval.comp continuous_subtype_val)
  · intro P _
    obtain ⟨f, hf, hlt⟩ := h P.val P.property
    exact mem_iUnion.mpr ⟨⟨f, hf⟩, hlt⟩
  · intro f f'
    refine ⟨⟨_, f.property.sup f'.property⟩, ?_, ?_⟩
    · exact fun P hp => lt_of_lt_of_le hp (PL.eval_mono le_sup_left P)
    · exact fun P hp => lt_of_lt_of_le hp (PL.eval_mono le_sup_right P)

lemma eq_zero_of_bounded_coord {G : ℝ} (hg : 0 < G)
    (h : ∀ u, P.coord u ≤ G) : P = 0 := by
  have hnu (u : Plane) : P.coord u ≤ 0 := by
    by_contra! hp
    obtain ⟨a, ha, hlt⟩ := EReal.exists_between_coe_real hp
    have ha : 0 < a := EReal.coe_lt_coe_iff.mp ha
    let c := (G + 1) / a
    have hc : (0 : EReal) ≤ c := EReal.coe_le_coe_iff.mpr (by unfold c; positivity)
    have ge : (G + 1 : ℝ) ≤ G := by
      rw [← EReal.coe_le_coe_iff]
      refine le_trans ?_ (h (c • u))
      rw [Momentum.coord_smul, ← show c * a = G + 1 from div_mul_cancel₀ _ ha.ne', EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left hlt.le hc
    linarith
  ext u
  rw [Momentum.zero_coord]
  exact le_antisymm (hnu u) (by simpa [Momentum.coord_neg] using hnu (-u))

/-- Parameters for taking spectra at gap `G`. -/
structure Gap (π : R →+* k) (_m : ℕ) (_T : Bose R L X) where
  p : ℕ
  kernel : ∀ r : R, π r = 0 → (p : R) ∣ r
  G : ℝ
  pos : 0 < G

namespace Gap

variable (g : Gap π m T)

/-- Points at which no profile at the specified tag clears the gap. -/
def spec (i : ℕ) (x : Signal R L X) : Set Momentum :=
  {P | ∀ f, T.Tag g.p (min i m) x f → f.eval P ≤ g.G}

lemma spec_mono_tag (hij : min i m ≤ min j m) :
    g.spec i x ⊆ g.spec j x :=
  fun _ h f hf => h f (hf.lower hij)

lemma bound {f : PL} (hp : P ∈ g.spec i x) (hf : T.Tag g.p i x f) :
    f.eval P ≤ g.G :=
  hp f (hf.lower (min_le_left ..))

lemma empty_of_const (c : ℝ) (hc : g.G < c) (h : T.Tag g.p (min i m) x (.const c)) :
    g.spec i x = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro P hp
  exact hc.not_ge (by simpa using hp _ h)

lemma kernel_signal {f : L → R} (hf : π ∘ f = 0) :
    (g.p : Signal R L X) ∣ Signal.C f := by
  choose w hw using fun l => g.kernel (f l) (congrFun hf l)
  have e : f = g.p * w := funext hw
  rw [e, map_mul, map_natCast]
  exact dvd_mul_right _ _

def spectra : Spectra π L m (Signal R L X) where
  label := Signal.C.toRingHom
  spec := g.spec
  spec_bot _ := g.empty_of_const (g.G + 1) (lt_add_one _) (by rw [Nat.zero_min]; exact .bottom)
  spec_mono hij _ := g.spec_mono_tag (by omega)
  spec_subset_last _ _ := g.spec_mono_tag (by omega)
  spec_one_subset := by
    intro P hp
    apply eq_zero_of_bounded_coord g.pos
    intro u
    have hu : T.Taps 1 ⟨u, 0⟩ := by
      rw [← map_one Signal.C]
      exact .has (fun _ _ _ => rfl)
    simpa using hp _ (.read (.tap hu))
  spec_add _ x y := by
    intro P hp
    by_contra h
    simp only [mem_union, not_or, spec, mem_ofPred_eq] at h
    push Not at h
    obtain ⟨⟨f, hf, hfx⟩, ⟨f', hf', hfy⟩⟩ := h
    exact (lt_min hfx hfy).not_ge (by simpa using hp _ (hf.add hf'))
  spec_scalar i c x := by
    change g.spec i (algebraMap _ _ c * x) ⊆ _
    rw [← Algebra.smul_def]
    exact fun _ hp f hf => hp f (hf.smul c)
  spec_kernel hk := g.empty_of_const (g.G + 1) (lt_add_one _) (.dvd (g.kernel_signal hk))

lemma const_of_empty (hx : g.spec i x = ∅) :
    ∃ c, g.G < c ∧ T.Tag g.p (min i m) x (.const c) := by
  have loc (P : Momentum) : ∃ f, T.Tag g.p (min i m) x f ∧ (g.G : EReal) < f.eval P := by
    simpa [spec] using eq_empty_iff_forall_notMem.mp hx P
  obtain ⟨_, h₀, _⟩ := loc 0
  obtain ⟨f, hf, h⟩ := compact_tag isCompact_univ continuousOn_const ⟨_, h₀⟩ (fun P _ => loc P)
  obtain ⟨P, _, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty f.continuous_eval.continuousOn
  obtain ⟨c, hc, hcp⟩ := EReal.exists_between_coe_real (h P (mem_univ P))
  refine ⟨c, EReal.coe_lt_coe_iff.mp hc, hf.mono fun q => ?_⟩
  simpa using hcp.le.trans (hmin (mem_univ (Momentum.of q)))

/-- Ideal property. -/
lemma empty_mul (hx : g.spec i x = ∅) (hy : T.Taps y 0) :
    g.spec i (x * y) = ∅ := by
  obtain ⟨c, hc, h⟩ := g.const_of_empty hx
  exact g.empty_of_const c hc (h.mul hy)

/-- For a failure of a product, each factor has a first nonempty tag at or before that
of the failure. -/
lemma first_tag (hy : T.Taps y 0) (hp : P ∈ g.spec i (x * y)) :
    ∃ a < i, g.spec a x = ∅ ∧ (g.spec (a + 1) x).Nonempty := by
  have hex : ∃ j ≤ i, (g.spec j x).Nonempty :=
    ⟨i, le_rfl, nonempty_iff_ne_empty.mpr (fun h => (g.empty_mul h hy).subset hp)⟩
  classical
  obtain ⟨j, ⟨hji, hj⟩, hmin⟩ := Nat.findX hex
  cases j with
  | zero => exact (hj.ne_empty (g.spectra.spec_bot x)).elim
  | succ a =>
    exact ⟨a, hji, not_nonempty_iff_eq_empty.mp
      (fun h => hmin a (Nat.lt_succ_self _) ⟨le_of_lt hji, h⟩), hj⟩

/-- The two first empty→nonempty transitions entail a stronger bound when the
two-sided product rule applies. -/
lemma count {a b : ℕ} (xt : T.Taps x 0) (yt : T.Taps y 0)
    (x0 : ∀ l, MvPolynomial.constantCoeff (x l) = 0)
    (tap : ∃ u : Pair, T.Taps x u ∧ g.G < u.b)
    (hp : P ∈ g.spec i (x * y))
    (ha : g.spec a x = ∅) (hb : g.spec b y = ∅) :
    a + b < i := by
  by_contra! hi
  obtain ⟨u, hu, hub⟩ := tap
  obtain ⟨c, hc, hx⟩ := g.const_of_empty ha
  obtain ⟨d, hd, hy⟩ := g.const_of_empty hb
  have h := lt_min (lt_min hc hd) hub
  refine (g.empty_of_const _ h (Tag.lower (.mul_add (hx.mono ?_) (hy.mono ?_)
    xt yt (g.pos.trans h) x0 hu (min_le_right ..)) (by omega))).subset hp
  · exact fun _ => min_le_of_left_le (min_le_left ..)
  · exact fun _ => min_le_of_left_le (min_le_right ..)

end Gap

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
end

end

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Cell

/-!
# Localizing in cut arrangements

Each signal of interest at a stage will be *resolved*: a sum of pieces localized to
cells of the given cut arrangement. Localization is witnessed by a high-sided convex
profile tapped on the piece.

We prove the approximate product axiom for resolved signals by picking a piece of
each factor, then

* counting tags at these two pieces, with extra control for a noncentral piece;
* locating these pieces along a momentum splitting, using the infimal convolution
  tapped on the product.

This is the finite part of §"Recovering multiplication at the same momenta".
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer

open Set Bose

variable {C : Finset Cut} {s t : Set C} {P Q : Momentum}

open scoped Classical in
/-- Strict membership in the sign cell, encoded by which cuts we're to the right of. -/
def Fits (s : Set C) (P : Momentum) : Prop :=
  ∀ c : C, if c ∈ s then c.val.b < P.coord c.val.u else P.coord c.val.u < c.val.b

lemma Fits.unique (hs : Fits s P) (ht : Fits t P) : s = t := by
  ext c
  specialize hs c
  specialize ht c
  split_ifs at hs ht <;> grind

lemma fits_zero : Fits (∅ : Set C) 0 := by
  intro c
  simpa using c.val.pos

lemma Fits.close (hs : Fits s P) (ht : Fits s Q) : Close C P Q := by
  intro c hc
  specialize hs ⟨c, hc⟩
  specialize ht ⟨c, hc⟩
  split_ifs at hs ht
  · exact Or.inr ⟨hs.le, ht.le⟩
  · exact Or.inl ⟨hs.le, ht.le⟩

lemma conv_bound {f g : PL} (hf : 0 ≤ f) (hg : 0 ≤ g) (P : Momentum) :
    ∃ X Y : Momentum, X.SumsTo Y P ∧
      f.eval X ≤ (f.conv g).eval P ∧ g.eval Y ≤ (f.conv g).eval P := by
  let S := {p : Momentum × Momentum × Momentum |
    p.1.SumsTo p.2.1 p.2.2 ∧
    f.eval p.1 ≤ (f.conv g).eval p.2.2 ∧ g.eval p.2.1 ≤ (f.conv g).eval p.2.2}
  have hc : IsClosed S := by
    unfold S
    rw [ofPred_and, ofPred_and]
    exact Momentum.isClosed_sumsTo.inter ((isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_le (by fun_prop) (by fun_prop)))
  have mem : P ∈ (fun p => p.2.2) '' S := by
    refine Momentum.denseRange_of.induction_on P
      (hc.isCompact.image (continuous_snd.comp continuous_snd)).isClosed ?_
    intro p
    obtain ⟨x, y, rfl, hxy⟩ := (PL.finiteConv_of_nonneg hf hg).attain p
    refine ⟨(Momentum.of x, Momentum.of y, Momentum.of (x + y)),
      ⟨Momentum.sumsTo_of x y, ?_⟩, rfl⟩
    simp only [PL.eval_of, hxy, EReal.coe_le_coe_iff]
    exact ⟨le_add_of_nonneg_right (hg y), le_add_of_nonneg_left (hf x)⟩
  obtain ⟨⟨X, Y, Z⟩, h, rfl⟩ := mem
  exact ⟨X, Y, h⟩

variable {R k L X Y : Type} [CommRing R] [Field k] {π : R →+* k}
  {T : Bose R L X} {U : Bose R L Y} {e : X → Y} {m i : ℕ}
  {g : Gap π m T} {H : ℝ}
  {x y : Signal R L X}

/-- Localized via a nonnegative, high-sided convex profile. Off center we also have
vanishing of the polynomial constant term, for using the two-tag product rule. -/
structure Localized (T : Bose R L X) (H : ℝ) (s : Set C) (x : Signal R L X) : Prop where
  witness : ∃ f, T.Tapped x f ∧ 0 ≤ f ∧ ∀ P, f.eval P ≤ H → Fits s P
  vanishes : s ≠ ∅ → ∀ l, MvPolynomial.constantCoeff (x l) = 0

namespace Localized

lemma embeds (hx : Localized T H s x) (he : T.Embeds U e) :
    Localized U H s (Signal.rename e x) where
  witness := by
    obtain ⟨f, hf, h⟩ := hx.witness
    exact ⟨f, he.tapped hf, h⟩
  vanishes hs l := by rw [Signal.rename_apply, MvPolynomial.constantCoeff_rename, hx.vanishes hs]

lemma taps (hx : Localized T H s x) : T.Taps x 0 := by
  obtain ⟨f, hf, h0, -⟩ := hx.witness
  exact hf.2 0 (by rwa [Pair.pl_zero])

lemma fits (hx : Localized T H s x) (hg : g.G ≤ H) (hp : P ∈ g.spec i x) :
    Fits s P := by
  obtain ⟨f, hf, -, hf'⟩ := hx.witness
  exact hf' P ((hp f (.read hf.read)).trans (EReal.coe_le_coe_iff.mpr hg))

lemma high_tap (hx : Localized T H s x) (hs : s ≠ ∅) (hg : g.G ≤ H) :
    ∃ u : Pair, T.Taps x u ∧ g.G < u.b := by
  obtain ⟨f, hf, -, hf'⟩ := hx.witness
  obtain ⟨a, ha, e⟩ := hf.1.exists_pair_le 0
  refine ⟨a, hf.2 a ha, hg.trans_lt ?_⟩
  by_contra! hle
  apply hs
  exact (hf' 0 (by simpa [PL.eval_origin, ← e] using hle)).unique fits_zero

lemma locate (hx : Localized T H s x) (hy : Localized T H t y)
    (hg : g.G ≤ H) (hp : P ∈ g.spec i (x * y)) :
    ∃ X Y : Momentum, X.SumsTo Y P ∧ Fits s X ∧ Fits t Y := by
  obtain ⟨f, hf, hf0, hf'⟩ := hx.witness
  obtain ⟨w, hw, hw0, hw'⟩ := hy.witness
  have hconv := hf.mul hw (PL.finiteConv_of_nonneg hf0 hw0)
  have h := (hp _ (.read hconv.read)).trans (EReal.coe_le_coe_iff.mpr hg)
  obtain ⟨X, Y, hp, hx, hy⟩ := conv_bound hf0 hw0 P
  exact ⟨X, Y, hp, hf' X (hx.trans h), hw' Y (hy.trans h)⟩

end Localized

/-- A decomposition into localized pieces. -/
structure Resolution (T : Bose R L X) (H : ℝ) (x : Signal R L X)
    (u : Set C → Signal R L X) : Prop where
  sum : ∑ s, u s = x
  loc (s : Set C) : Localized T H s (u s)

namespace Resolution

variable {u v : Set C → Signal R L X}

lemma embeds (hx : Resolution T H x u) (he : T.Embeds U e) :
    Resolution U H (Signal.rename e x) (fun s => Signal.rename e (u s)) where
  sum := by rw [← map_sum, hx.sum]
  loc s := (hx.loc s).embeds he

lemma split (hx : Resolution T H x u) {pool : Set (Signal R L X)}
    (parts : ∀ S : Finset (Set C), ∑ s ∈ S, u s ∈ pool)
    (hg : g.G ≤ H) (c : Cut) (hc : c ∈ C) :
    ∃ y ∈ pool, ∃ z ∈ pool,
      y + z = x ∧ g.spec m y ⊆ {X | X.coord c.u < c.b} ∧
      g.spec m z ⊆ {X | c.b < X.coord c.u} := by
  classical
  let d : C := ⟨c, hc⟩
  refine ⟨_, parts _, _, parts _,
    (add_comm ..).trans ((Finset.sum_filter_add_sum_filter_not _
      (fun s : Set C => d ∈ s) u).trans hx.sum), ?_, ?_⟩
  · intro X hX
    obtain ⟨s, hs, hX⟩ := g.spectra.spec_sum _ _ u hX
    simpa only [ite_eq_right (Finset.mem_filter.mp hs).2] using! (hx.loc s).fits hg hX d
  · intro X hX
    obtain ⟨s, hs, hX⟩ := g.spectra.spec_sum _ _ u hX
    simpa only [ite_eq_left (Finset.mem_filter.mp hs).2] using! (hx.loc s).fits hg hX d

lemma spectrum (hx : Resolution T H x u) (hg : g.G ≤ H) :
    g.spec i (u s) ⊆ g.spec i x := by
  classical
  rw [← hx.sum, ← Finset.add_sum_erase _ u (Finset.mem_univ s)]
  apply g.spectra.subset_sum_of_disjoint
  refine Set.disjoint_left.mpr fun P hs hp => ?_
  obtain ⟨t, ht, hpt⟩ := g.spectra.spec_sum _ _ _ hp
  exact (Finset.mem_erase.mp ht).1 (((hx.loc t).fits hg hpt).unique ((hx.loc s).fits hg hs))

/-- Approximate product axiom on resolved signals. -/
lemma product (hx : Resolution T H x u) (hy : Resolution T H y v)
    (hg : g.G ≤ H) (hp : P ∈ g.spec i (x * y)) :
    ∃ (X Y X' Y' : Momentum) (a b : ℕ),
      Close C X X' ∧ Close C Y Y' ∧ X'.SumsTo Y' P ∧
      X ∈ g.spec (a + 1) x ∧ Y ∈ g.spec (b + 1) y ∧
      a < i ∧ b < i ∧ (a + b < i ∨ (Close C X 0 ∧ Close C Y 0)) := by
  rw [← hx.sum, Finset.sum_mul] at hp
  obtain ⟨s, -, hp⟩ := g.spectra.spec_sum _ _ _ hp
  rw [← hy.sum, Finset.mul_sum] at hp
  obtain ⟨t, -, hp⟩ := g.spectra.spec_sum _ _ _ hp
  have hu := hx.loc s
  have hv := hy.loc t
  have hp' : P ∈ g.spec i (v t * u s) := by rw [mul_comm]; exact hp
  obtain ⟨X', Y', hsum, hx', hy'⟩ := hu.locate hv hg hp
  obtain ⟨a, ha, he, X, hX⟩ := g.first_tag hv.taps hp
  obtain ⟨b, hb, he', Y, hY⟩ := g.first_tag hu.taps hp'
  have hx0 := hu.fits hg hX
  have hy0 := hv.fits hg hY
  refine ⟨X, Y, X', Y', a, b, hx0.close hx', hy0.close hy', hsum,
    hx.spectrum hg hX, hy.spectrum hg hY, ha, hb, ?_⟩
  rcases ne_or_eq s ∅ with hs | rfl
  · exact Or.inl (g.count hu.taps hv.taps (hu.vanishes hs) (hu.high_tap hs hg) hp he he')
  rcases ne_or_eq t ∅ with ht | rfl
  · left
    rw [add_comm]
    exact g.count hv.taps hu.taps (hv.vanishes ht) (hv.high_tap ht hg) hp' he' he
  exact Or.inr ⟨hx0.close fits_zero, hy0.close fits_zero⟩

end Resolution

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
end

end

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Wall

/-!
# Thin walls

For the split in r:cutmask, use masks whose clauses achieve walls around the sign
cells of the arrangement. At each point outside the cuts, as we steepen the walls
the minimum wall is eventually low. This gives low cost; instead of estimating
the rate as in the paper we simply apply dominated convergence for a measure
majorizing the Bose measures of all scales.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer

open Filter Set Topology MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

/-- A wall for each sign cell; a mask achieving those walls. Multiple clauses are
allowed on the same cell; we'll combine them after applying the mask. -/
structure WallMask (C : Finset Cut) (H : ℝ) where
  M : Mask
  assign : Option M.Y → Set C
  wall : Set C → PL
  convex (s) : (wall s).Cvx
  high (s) (P) : (wall s).eval P ≤ H → Fits s P
  nonneg {s} (hs : s ≠ ∅) : 0 ≤ wall s
  le_clause (c) : wall (assign c) ≤ M.clause c
  neg : M.profile 0 < 0

namespace WallMask

variable {C : Finset Cut}

open scoped Classical in
/-- Positive on the wrong side. -/
private def residual (s : Set C) (c : C) : PL :=
  let q := (Pair.mk c.val.u (-c.val.b)).pl
  if c ∈ s then -q else q

variable [Nonempty C] {s : Set C}

/-- Max violation; negative in the desired strict cell. -/
private def violation (s : Set C) : PL := finSup (residual s)

private lemma violation_convex (s : Set C) : (violation s).Cvx := by
  refine finSup_induction (fun _ _ => PL.Cvx.sup) (fun c => ?_)
  dsimp only [residual]
  split
  · rw [← Pair.pl_neg]
    exact Pair.cvx _
  · exact Pair.cvx _

private lemma violation_zero : violation (∅ : Set C) 0 < 0 := by
  rw [violation, PL.finSup_apply, finSup_lt_iff]
  intro c
  simpa [residual] using c.val.pos

private lemma fits_of_neg {P : Momentum} (h : (violation s).eval P < 0) :
    Fits s P := by
  intro c
  have hr := lt_of_le_of_lt (PL.eval_mono (le_finSup (residual s) c) P) h
  dsimp only [residual] at hr
  have ha : (c.val.b : EReal) + (-c.val.b : ℝ) = 0 := by rw [← EReal.coe_add]; simp
  split_ifs at hr ⊢
  · rw [PL.eval_neg, PL.eval_pair] at hr
    by_contra! hle
    apply hr.not_ge
    simpa using EReal.neg_le_neg_iff.mpr ((add_le_add_left hle _).trans_eq ha)
  · rw [PL.eval_pair] at hr
    by_contra! hle
    exact hr.not_ge (ha.ge.trans (add_le_add_left hle _))

omit [Nonempty C] in
private def sign (C : Finset Cut) (x : Plane) : Set C :=
  {c | c.val.b < ⟪c.val.u, x⟫}

private lemma violation_sign (x : Plane) :
    violation (sign C x) x ≤ 0 := by
  rw [violation, PL.finSup_apply]
  apply finSup_le
  intro c
  simp only [residual, sign, mem_ofPred_eq]
  by_cases h : c.val.b < ⟪c.val.u, x⟫ <;> simp [h, Pair.apply_def] <;> linarith

private lemma violation_sign_ae :
    ∀ᵐ x ∂radial, violation (sign C x) x < 0 := by
  have h : ∀ᵐ x ∂radial, ∀ c : C, ⟪c.val.u, x⟫ ≠ c.val.b :=
    eventually_all.mpr fun c => ae_inner_ne_radial _ c.val.pos.ne'
  filter_upwards [h] with x hx
  rw [violation, PL.finSup_apply, finSup_lt_iff]
  intro c
  simp only [residual, sign, mem_ofPred_eq]
  by_cases h : c.val.b < ⟪c.val.u, x⟫ <;>
    simp only [h, ite_true, ite_false, PL.neg_apply, Pair.pl_apply, Pair.mk_apply] <;>
    rcases (hx c).lt_or_gt with h | h <;> linarith

private def steep (H : ℝ) (n : ℕ) (s : Set C) : PL :=
  (n : ℝ) • violation s + PL.const (H + 1)

open scoped Classical in
private def target (H : ℝ) (n : ℕ) (s : Set C) : PL :=
  if s = ∅ then steep H n s else steep H n s ⊔ 0

variable {H : ℝ} {n : ℕ}

private lemma target_convex : (target H n s).Cvx := by
  have h : (steep H n s).Cvx :=
    ((violation_convex s).smul (by positivity)).add (PL.cvx_const _)
  unfold target
  split
  · exact h
  · exact h.sup PL.cvx_zero

private lemma target_high {P : Momentum} (h : (target H n s).eval P ≤ H) :
    Fits s P := by
  have le : steep H n s ≤ target H n s := by
    unfold target
    split
    · exact le_rfl
    · exact le_sup_left
  have hb := (PL.eval_mono le P).trans h
  rw [steep, PL.eval_add_const, PL.eval_smul] at hb
  apply fits_of_neg
  by_contra! hn
  exact hb.not_gt ((EReal.coe_lt_coe_iff.mpr (lt_add_one H)).trans_le
    (le_add_of_nonneg_left (mul_nonneg (by positivity) hn)))

private lemma target_le {x : Plane} {a : ℝ} (ha : 0 ≤ a)
    (h : n * violation s x + (H + 1) ≤ a) :
    target H n s x ≤ a := by
  unfold target
  split
  · exact h
  · exact max_le h ha

private lemma steep_eventually (H : ℝ) {a : ℝ} (ha : a < 0) :
    ∀ᶠ n : ℕ in atTop, n * a + (H + 1) ≤ -1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((-1 - (H + 1)) / a))] with n hn
  exact le_sub_iff_add_le.mp ((div_le_iff_of_neg ha).mp hn)

private lemma err_mem (n : ℕ) :
    0 < 1 / (n + 1 : ℝ) ∧ 1 / (n + 1 : ℝ) ≤ 1 :=
  ⟨by positivity, (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (by positivity))⟩

private lemma cheap_index {ε : ℝ} (hH : 0 < H) (hε : 0 < ε) (f : ℕ → PL)
    (hi : ∀ n (s : Set C) x, f n x < target H n s x + 1 / (n + 1 : ℝ)) :
    ∃ n, f n 0 < 0 ∧ ∀ t, (∫ x, max (f n x) 0 ∂(bose t)) ≤ ε := by
  let F n x := max (f n x) 0
  have nn (n x) : 0 ≤ F n x := le_max_right ..
  have mf n : AEStronglyMeasurable (F n) radial :=
    ((f n).continuous.max continuous_const).aestronglyMeasurable
  -- Away from the cuts, use the sign cell; its maximum violation is negative.
  have lim : ∀ᵐ x ∂radial, Tendsto (fun n => F n x) atTop (𝓝 0) := by
    filter_upwards [violation_sign_ae (C := C)] with x hx
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall fun n => nn n x) ?_
    filter_upwards [steep_eventually H hx] with n hn
    exact max_le ((hi n _ x).le.trans
      (add_le_of_nonpos_left (target_le le_rfl (hn.trans (by norm_num))))) (err_mem n).1.le
  -- Domination: the sign cell always gives a constant upper bound, and near zero
  -- the central wall gives strict negativity uniformly.
  let v := violation (∅ : Set C)
  obtain ⟨a, ha, ha'⟩ := exists_between (show v 0 < 0 from violation_zero)
  let A := {x | a ≤ v x}
  have cl : IsClosed A := isClosed_le continuous_const v.continuous
  have fin := radial_lt_top (cl.isOpen_compl.mem_nhds ha.not_ge)
  let b := A.indicator (fun _ => H + 1 + 1)
  have ib : Integrable b radial :=
    (integrable_indicator_iff cl.measurableSet).mpr (integrableOn_const fin.ne)
  have neg : ∀ᶠ n in atTop, ∀ x ∉ A, f n x < 0 := by
    filter_upwards [steep_eventually H ha'] with n hn x hx
    apply (hi n ∅ x).trans_le
    have hb : target H n (∅ : Set C) x ≤ -1 := by
      rw [target, ite_eq_left rfl]
      refine le_trans ?_ hn
      exact add_le_add (mul_le_mul_of_nonneg_left (le_of_not_ge hx) (by positivity)) le_rfl
    simpa using add_le_add hb (err_mem n).2
  have bd : ∀ᶠ n in atTop, ∀ᵐ x ∂radial, ‖F n x‖ ≤ b x := by
    filter_upwards [neg] with n hn
    refine .of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (nn n x)]
    by_cases hx : x ∈ A
    · unfold b
      rw [indicator_of_mem hx]
      refine max_le ((hi n (sign C x) x).le.trans (add_le_add ?_ (err_mem n).2))
        (by positivity)
      exact target_le (by positivity) (add_le_of_nonpos_left
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (violation_sign x)))
    · unfold b
      rw [indicator_of_notMem hx]
      exact max_le (hn x hx).le le_rfl
  -- Pass to integrals.
  have conv := tendsto_integral_filter_of_dominated_convergence b (f := fun _ => 0)
    (.of_forall mf) bd ib lim
  rw [integral_zero] at conv
  obtain ⟨n, hn, hb, he⟩ := (neg.and (bd.and (conv.eventually (ge_mem_nhds hε)))).exists
  refine ⟨n, hn 0 ha.not_ge, fun t => ?_⟩
  exact (integral_mono_measure (bose_le_radial t) (.of_forall (nn n))
    (ib.mono' (mf n) hb)).trans he

/-- Make a wall mask of arbitrarily low cost against zero. -/
lemma exists_cheap {ε : ℝ} (hH : 0 < H) (hε : 0 < ε) :
    ∃ W : WallMask C H, ∀ t, (∫ x, max (W.M.profile x) 0 ∂(bose t)) ≤ ε := by
  choose M assign lo hi using fun n => Mask.exists_approx (fun s : Set C =>
    target H n s + PL.const (1 / (n + 1 : ℝ))) (err_mem n).1
  obtain ⟨n, hn, hc⟩ := cheap_index hH hε (fun i => (M i).profile) hi
  refine ⟨{ M := M n
            assign := assign n
            wall := target H n
            convex := fun _ => target_convex
            high := fun _ _ => target_high
            nonneg := fun {s} hs => by rw [target, ite_eq_right hs]; exact le_sup_right
            le_clause := fun c x => by simpa using lo n c x
            neg := hn }, hc⟩

/-! ### Applying the mask -/

variable {R L X : Type} [CommRing R] {T : Bose R L X}
  (W : WallMask C H) {x : Signal R L X} {j : W.M.Y → X}

omit [Nonempty C]

lemma assign_head : W.assign none = ∅ := by
  by_contra h
  have hz := ((W.nonneg h).trans (W.le_clause none)) 0
  apply W.neg.not_ge
  simpa using hz

open Bose in
lemma resolve (ha : W.M.Applied T j x) (hx : T.Taps x 0) :
    ∃ u : Set C → Signal R L X, Resolution T H x u := by
  classical
  let u (s : Set C) := ∑ c with W.assign c = s, W.M.share j x c
  have wall (s) : T.Tapped (u s) (W.wall s) := by
    refine .sum (W.convex s) ?_
    intro c hc
    rw [← (Finset.mem_filter.mp hc).2]
    exact (ha.tappedShare c).mono (W.convex _) (W.le_clause c)
  have sum : ∑ s, u s = x := (Finset.sum_fiberwise ..).trans (W.M.sum_share j x)
  have side (s) (hs : s ≠ ∅) : T.Taps (u s) 0 :=
    (wall s).2 _ (by rw [Pair.pl_zero]; exact W.nonneg hs)
  have taps (s) : T.Taps (u s) 0 := by
    rcases ne_or_eq s ∅ with hs | rfl
    · exact side s hs
    · rw [← sum, ← Finset.add_sum_erase _ u (Finset.mem_univ ∅)] at hx
      simpa only [add_sub_cancel_right] using
        hx.sub (.sum (s := Finset.univ.erase ∅) (z := u)
          (fun s hs => side s (Finset.mem_erase.mp hs).1))
  refine ⟨u, sum, fun s => ⟨?_, ?_⟩⟩
  · have ht := (taps s).tapped
    rw [Pair.pl_zero] at ht
    exact ⟨_, (wall s).sup ht, le_sup_right,
      fun P hp => W.high s P ((PL.eval_mono le_sup_left P).trans hp)⟩
  · intro hs l
    unfold u
    rw [Finset.sum_apply, map_sum]
    apply Finset.sum_eq_zero
    rintro (_ | y) hc
    · exact (hs (((Finset.mem_filter.mp hc).2).symm.trans W.assign_head)).elim
    · simp [Signal.var]

end WallMask

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
end

end

/-!
# Building pools of resolved signals

Starting from any finite set of signals tapped at the origin, we can build, to
any finite depth, increasing pools supporting basic ring operations and resolution
into prescribed cells. This is done by inexpensive mask additions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
open Bose Set

variable {R L X Y : Type} [CommRing R] {T : Bose R L X}
  {C : Finset Cut} {H : ℝ}
  {S S' : Set (Signal R L X)}

/-- One step: the next pool supports ring operations and resolution (including all
partial sums) out of the current one. -/
structure Step (T : Bose R L X) (C : Finset Cut) (H : ℝ) (S S' : Set (Signal R L X)) : Prop where
  subset : S ⊆ S'
  operations (x : Signal R L X) (hx : x ∈ S) (y : Signal R L X) (hy : y ∈ S) :
    -x ∈ S' ∧ x + y ∈ S' ∧ x * y ∈ S'
  resolve (x : Signal R L X) (hx : x ∈ S) :
    ∃ u : Set C → Signal R L X,
      Resolution T H x u ∧ ∀ A : Finset (Set C), ∑ s ∈ A, u s ∈ S'

lemma Step.embeds (h : Step T C H S S') {U : Bose R L Y} {e : X → Y}
    (he : T.Embeds U e) : Step U C H (Signal.rename e '' S) (Signal.rename e '' S') where
  subset := image_mono h.subset
  operations := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← map_neg, ← map_add, ← map_mul]
    obtain ⟨hn, ha, hm⟩ := h.operations x hx y hy
    exact ⟨mem_image_of_mem _ hn, mem_image_of_mem _ ha, mem_image_of_mem _ hm⟩
  resolve := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨u, hu, hA⟩ := h.resolve x hx
    refine ⟨_, hu.embeds he, fun A => ?_⟩
    rw [← map_sum]
    exact mem_image_of_mem _ (hA A)

/-- Finiteness and origin taps. -/
structure Pool (T : Bose R L X) (S : Set (Signal R L X)) : Prop where
  finite : S.Finite
  taps : ∀ x ∈ S, T.Taps x 0

lemma Pool.embeds (h : Pool T S) {U : Bose R L Y} {e : X → Y}
    (he : T.Embeds U e) : Pool U (Signal.rename e '' S) where
  finite := h.finite.image _
  taps := by
    rintro _ ⟨x, hx, rfl⟩
    exact he.taps (h.taps x hx)

lemma Pool.step (h : Pool T S)
    (hr : ∀ x ∈ S, ∃ u : Set C → Signal R L X, Resolution T H x u) :
    ∃ S', Pool T S' ∧ Step T C H S S' := by
  choose u hu using fun x : S => hr x x.property
  have := h.finite.to_subtype
  let A := (fun x => -x) '' S
  let B := image2 (· + ·) S S
  let D := image2 (· * ·) S S
  let E := range (fun p : S × Finset (Set C) => ∑ s ∈ p.2, u p.1 s)
  refine ⟨(S ∪ A) ∪ ((B ∪ D) ∪ E), ⟨?_, ?_⟩, (subset_union_left.trans subset_union_left), ?_, ?_⟩
  · exact (h.finite.union (h.finite.image _)).union
      (((h.finite.image2 _ h.finite).union (h.finite.image2 _ h.finite)).union (finite_range _))
  · rintro _ ((hx | ⟨x, hx, rfl⟩) | ((⟨x, hx, y, hy, rfl⟩ | ⟨x, hx, y, hy, rfl⟩) | ⟨⟨x, I⟩, rfl⟩))
    · exact h.taps _ hx
    · exact (h.taps x hx).neg
    · exact (h.taps x hx).add (h.taps y hy)
    · simpa using! Taps.mul (s := 0) (a := 0) (b := 0) (h.taps x hx) (h.taps y hy)
    · exact .sum fun s _ => ((hu x).loc s).taps
  · intro x hx y hy
    exact ⟨.inl (.inr ⟨x, hx, rfl⟩),
      .inr (.inl (.inl ⟨x, hx, y, hy, rfl⟩)),
      .inr (.inl (.inr ⟨x, hx, y, hy, rfl⟩))⟩
  · exact fun x hx => ⟨_, hu ⟨x, hx⟩, fun I => .inr (.inr ⟨(⟨x, hx⟩, I), rfl⟩)⟩

/-- Chain of pools to a specified depth. We only record the step properties;
the construction also ensures finiteness and origin taps at each step. -/
structure Chain (T : Bose R L X) (C : Finset Cut) (H : ℝ) (d : ℕ)
    (S : Set (Signal R L X)) where
  pool : ℕ → Set (Signal R L X)
  start : pool 0 = S
  mono : Monotone pool
  step : ∀ j < d, Step T C H (pool j) (pool (j + 1))

def Chain.cons {d : ℕ} (h : Step T C H S S') (c : Chain T C H d S') :
    Chain T C H (d + 1) S where
  pool j := Nat.casesOn j S c.pool
  start := rfl
  mono := by
    apply monotone_nat_of_le_succ
    rintro (_ | j)
    · exact h.subset.trans c.start.ge
    · exact c.mono (Nat.le_succ j)
  step := by
    rintro (_ | j) hj
    · change Step _ _ _ _ (c.pool 0)
      rw [c.start]
      exact h
    · exact c.step j (Nat.lt_of_succ_lt_succ hj)

variable [Nonempty C] {ε : ℝ}

/-- One mask addition realizes a resolution, at arbitrarily low cost. -/
lemma resolve_one (hH : 0 < H) (hε : 0 < ε) {x : Signal R L X} (hx : T.Taps x 0) :
    ∃ (Y : Type) (U : Bose R L Y) (e : X → Y), T.Path U e ε ∧
      ∃ u : Set C → Signal R L Y, Resolution U H (Signal.rename e x) u := by
  obtain ⟨W, h⟩ := WallMask.exists_cheap (C := C) hH hε
  refine ⟨_, _, _, ?_, W.resolve (T.applied_mask W.M x) ((T.embeds_mask W.M x).taps hx)⟩
  have hr : T.Read x 0 := Pair.pl_zero ▸ Read.tap hx
  refine .mask W.M hr W.neg ?_
  simpa using! fun t (_ : 0 < t) => h t

/-- Resolve a whole finite pool in a common extension. -/
lemma resolve_pool (hH : 0 < H) (hε : 0 < ε) (fin : S.Finite)
    (hz : ∀ x ∈ S, T.Taps x 0) :
    ∃ (Y : Type) (U : Bose R L Y) (e : X → Y), T.Path U e ε ∧
      ∀ y ∈ Signal.rename e '' S,
        ∃ u : Set C → Signal R L Y, Resolution U H y u := by
  induction S, fin using Set.Finite.induction_on generalizing ε with
  | empty => exact ⟨_, _, _, .refl _ hε.le, by simp⟩
  | @insert x S _ _ ih =>
    obtain ⟨Y, U, e, he, h⟩ := ih (half_pos hε)
      (fun y hy => hz y (mem_insert_of_mem _ hy))
    obtain ⟨Z, V, f, hf, hx⟩ := resolve_one (C := C) hH (half_pos hε)
      (he.embeds.taps (hz x (mem_insert x S)))
    refine ⟨Z, V, f ∘ e, add_halves ε ▸ he.trans hf, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [← Signal.rename_rename]
    rcases hy with rfl | hy
    · exact hx
    · obtain ⟨u, hu⟩ := h _ (mem_image_of_mem _ hy)
      exact ⟨_, hu.embeds hf.embeds⟩

lemma build_chain (hH : 0 < H) (hε : 0 < ε) (d : ℕ) (hS : Pool T S) :
    ∃ (Y : Type) (U : Bose R L Y) (e : X → Y), T.Path U e ε ∧
      Nonempty (Chain U C H d (Signal.rename e '' S)) := by
  induction d generalizing X ε with
  | zero =>
    exact ⟨_, _, _, .refl _ hε.le, ⟨⟨fun _ => _, rfl, monotone_const, by simp⟩⟩⟩
  | succ d ih =>
    obtain ⟨Y, U, e, he, hr⟩ := resolve_pool (C := C) hH (half_pos hε) hS.finite hS.taps
    obtain ⟨S', hS', step⟩ := (hS.embeds he.embeds).step hr
    obtain ⟨Z, V, f, hf, ⟨c⟩⟩ := ih (half_pos hε) hS'
    refine ⟨Z, V, f ∘ e, add_halves ε ▸ he.trans hf, ?_⟩
    have s := step.embeds hf.embeds
    simp only [image_image, Signal.rename_rename] at s
    exact ⟨c.cons s⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
