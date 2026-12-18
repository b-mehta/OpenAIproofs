module

public import OAI.NumberTheory.Beal.JetBounds.Strip
public import OAI.NumberTheory.Beal.Band
public import OAI.NumberTheory.Beal.Profile.Band
public import OAI.NumberTheory.Beal.Profile.LogHaar
public import OAI.NumberTheory.Beal.Spectral
public import OAI.NumberTheory.Beal.JetBounds.Lower
public import OAI.NumberTheory.Beal.JetBounds.Frame
public import OAI.NumberTheory.Beal.Jets
public import OAI.NumberTheory.Beal.Jets.Prism
public import OAI.NumberTheory.Beal.ProbeCalculus.Series
public import OAI.NumberTheory.Beal.Spectral.Basic
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import OAI.NumberTheory.Transcendence.Arith.Place.FixedEmbedding
public import OAI.NumberTheory.Transcendence.Arith.Place.Value
public import OAI.NumberTheory.Beal.JetBounds.Aligned
public import OAI.NumberTheory.Beal.JetBounds.Bridge
public import OAI.NumberTheory.Beal.Cone.Sector
public import OAI.NumberTheory.Beal.JetBounds.Jet
public import OAI.NumberTheory.Beal.Profile.Radial
public import OAI.NumberTheory.Beal.JetBounds.Separation
public import OAI.NumberTheory.Beal.Asymptotic
public import OAI.NumberTheory.Beal.ProbeCalculus.Definitions
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws
public import OAI.NumberTheory.Beal.Residue
public import OAI.NumberTheory.Transcendence.Tensor.Price
public import OAI.NumberTheory.Beal.JetBounds.JetLaws
public import OAI.NumberTheory.Beal.JetBounds.Lowering
public import OAI.NumberTheory.Beal.JetBounds.FullRank
public import OAI.NumberTheory.Beal.JetBounds.Requests
public import OAI.NumberTheory.Beal.Cut
public import OAI.NumberTheory.Beal.Packet
public import OAI.NumberTheory.Beal.Profile.Rules
public import OAI.NumberTheory.Beal.ScaledModel
public import OAI.NumberTheory.Beal.ScaledModel.Series
public import OAI.NumberTheory.Beal.SectorTap.Basic
public import OAI.NumberTheory.Beal.SectorTap.Definitions
public import OAI.NumberTheory.Beal.ScaledModel.ProfileClosure
public import OAI.NumberTheory.Beal.ScaledModel.ProfileRealization
public import OAI.NumberTheory.Beal.NeutralSubstitution.Denominators
public import OAI.NumberTheory.Beal.JetBounds.Clear
public import OAI.NumberTheory.Beal.JetBounds.Envelope
public import OAI.NumberTheory.Beal.JetBounds.Mark

section
-- merged from OAI.NumberTheory.Beal.JetBounds.Savings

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

variable {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
variable {I : Sector}

/-! ## Linear combinations with coefficients -/

namespace Coeff

variable {X : ι → Type} [∀ i, CommRing (X i)]
variable {R : Type} [CommRing R] (C : Coeff u R X)
variable (f g : ∀ i, Y i →+ X i)

/-- Linear combination. -/
def row (x y : R) (i) : Y i →+ X i :=
  (C.act x i).comp (f i) + (C.act y i).comp (g i)

omit [∀ i, Finite (Y i)] in
theorem row_apply (x y : R) (i) (a) :
    C.row f g x y i a = C.rep x i * f i a + C.rep y i * g i a := rfl

variable [∀ i, Finite (X i)] (Q : BProbe L I X)

theorem row_le (x y : R) :
    Q.pull (C.row f g x y) ≤ (C.star x Q).pull f ⊔ (C.star y Q).pull g := by
  simp only [star, pull_pull]
  exact pull_add_le ..

theorem row_star (x y a : R) :
    (C.star a Q).pull (C.row f g x y) = Q.pull (C.row f g (a*x) (a*y)) := by
  rw [star, pull_pull]
  apply pull_congr
  filter_upwards [C.mul a x, C.mul a y] with i h k z
  simp [act_apply, row_apply, mul_add, h, k, mul_assoc]

theorem row_add (x y x' y' : R) :
    Q.pull (C.row f g (x+x') (y+y')) ≤
      Q.pull (C.row f g x y) ⊔ Q.pull (C.row f g x' y') := by
  refine (pull_congr _ ?_).trans_le (pull_add_le ..)
  filter_upwards [C.add x x', C.add y y'] with i h k z
  simp only [Pi.add_apply, AddMonoidHom.add_apply, row_apply, h, k, add_mul]
  exact add_add_add_comm ..

theorem row_mod {x y x' y' a : R} (h : C.star a Q = ⊥)
    (hx : a ∣ x-x') (hy : a ∣ y-y') :
    Q.pull (C.row f g x y) ≤ Q.pull (C.row f g x' y') := by
  have hb := C.row_le f g Q (x-x') (y-y')
  rw [C.kill_dvd h hx, C.kill_dvd h hy, pull_bot, pull_bot, sup_idem, le_bot_iff] at hb
  simpa only [sub_add_cancel, hb, bot_sup_eq] using C.row_add f g Q (x-x') (y-y') x' y'

end Coeff

namespace Frame

variable (T : Frame L P b)

section Blocks
variable (I) {m : ℕ} {g h : Strip b}

theorem kill_first (hm : m ≤ b.shifts) (g : Strip b) :
    T.C.star (P.xi m) (T.block I m 1 g) = ⊥ := by
  simpa using T.kill_block I hm (by decide : 1 ≤ 2) g

theorem cap_blocks (hm : m ≤ b.shifts) (hle : h ≤ g) :
    (T.block I m 1 g ⊔ T.block I m 2 h).cap = Module.finrank ℚ K * (g.area + h.area) := by
  have hj : 1 ≤ 2 := by decide
  have he := T.block_eq_ker I hm hj g
  rw [pow_one] at he
  rw [← T.C.cap_add (P.xi m), T.C.ker_interval (he.symm.trans_le le_sup_left) ?_,
    ← he, Coeff.star_sup, T.kill_first I hm, cancel_block, bot_sup_eq,
    T.cap_block I hm hj, T.cap_block I hm hj, Nat.cast_one, one_mul, one_mul, add_comm, mul_add]
  exact sup_le (T.block_le ..) ((T.block_le ..).trans (T.F_mono I hle))

theorem tilt_block (m j : ℕ) (g : Strip b) {x : P.R} {t : ℝ} (h : P.AtLeast x t) :
    T.C.star x (T.block I m j g) ≤ T.block I m j (g.tilt t) := by
  by_cases hx : x = 0
  · rw [hx, Coeff.star_zero]; exact bot_le
  let i := branch v m 1
  rw [T.block_teich I _ _ i h.1 hx]
  apply T.block_mono
  refine Strip.le_of_pos fun r hr => ?_
  simp only [Strip.tilt, Strip.lower]
  gcongr
  exact h.2 hx _

theorem ceil_block (m j : ℕ) {t : ℝ} (h : g.Ceil t) :
    (T.block I m j g).Ceil t :=
  (T.ceil_F I g h).of_le (T.block_le ..)

end Blocks

/-! ## Tile request -/

variable (α β : ∀ i, Y i →+ T.X i)

/-- Requests on the linear rows of the slots. -/
def requests (I : Sector) (s : Input K) (D : Band) (m : ℕ) (U : ℝ) : BProbe L I Y :=
  Finset.univ.sup fun τ =>
    (T.jet I (branch v m τ) 2 (Strip.rect b D U)).pull
      (T.C.row α β (P.of (hot s v τ)) (P.of (cold s v τ)))

variable {m : ℕ} {D : Band} {A U H B : ℝ} (c : Clearing s v P m)

/-- Common argument. -/
def common := T.C.row α β c.z (c.t₀ + P.xi m * c.t₁)

theorem cleared (hm : m ≤ b.shifts) (R : Design b D m (s.flag v) A U c.Z H B) :
    T.requests α β I s D m U ≤
      (T.envelope c I R.g).pull (T.common α β c) := by
  apply Finset.sup_le
  intro τ _
  let i := branch v m τ
  have ene : c.z ^ 2 ≠ 0 := by
    intro he
    have := congrArg (P.ev i) he
    rw [map_pow, map_zero] at this
    exact pow_ne_zero _ (P.teich_ne c.teich c.ne _) this
  have ht : T.jet I i 2 (Strip.rect b D U) ≤ T.C.star (c.z^2) (T.jet I i 2 R.g) := by
    rw [T.jet_teich I _ _ (P.teich_pow c.teich _) ene, Prism.w_pow, c.w, Nat.cast_ofNat,
        ← mul_div_assoc]
    exact T.jet_mono I _ _ R.target
  refine (pull_mono _ ht).trans (le_trans ?_ (pull_mono _ (T.le_envelope c I _ (emb v τ))))
  rw [common, Coeff.row_star, Coeff.row_star]
  exact T.C.row_mod α β _ (T.kill_jet I (s := i) hm le_rfl _) (c.alpha τ) (c.beta τ)

/-- Supply frame probes on a form up to height t. -/
def Covers (G : BProbe L I Y) (t : ℝ) : Prop :=
  ∀ Q : BProbe L I T.X, Q.Ceil t → Q.pull α ≤ G

variable {α β} {G : BProbe L I Y}
variable (R : Design b D m (s.flag v) A U c.Z H B)

/-- Extra first-layer request on β. -/
def extra (β : ∀ i, Y i →+ T.X i) : BProbe L I Y :=
  (T.block I m 1 R.extra).pull β

/-- Two shorter profiles. -/
def shorter : BProbe L I T.X :=
  T.block I m 1 R.h₁ ⊔ T.block I m 2 R.h₂

theorem shorter_pull (hm : m ≤ b.shifts)
    (ha : T.Covers α G (A+(s.flag v).w/2))
    (hb : T.Covers β G (A-(s.flag v).w/2)) :
    (T.shorter c R).pull (T.common α β c) ≤ T.extra c R β ⊔ G := by
  unfold shorter common extra
  refine (T.C.row_le ..).trans (sup_le ?_ ?_)
  · apply le_sup_of_le_right
    have hz : T.C.star c.z (T.block I m 2 R.h₁) ≤
        T.block I m 2 (R.h₁.tilt (c.Z / factor v.resPrime m)) :=
      T.tilt_block I _ _ _ ⟨c.teich, fun _ i => (c.w i).ge⟩
    apply ha
    refine ((T.ceil_block I m 2 R.alpha).of_le hz).of_le (T.C.star_mono _ ?_)
    exact sup_le (T.block_one_le_two ..) (T.block_mono I _ _ R.order)
  refine (pull_mono _ (T.C.star_add ..)).trans ?_
  rw [pull_sup, Coeff.star_mul, Coeff.star_sup _ (P.xi m), T.kill_first I hm, bot_sup_eq,
    T.cancel_block]
  refine sup_le ?_ (le_sup_of_le_left (pull_mono _
    ((T.tilt_block I _ _ _ c.deriv).trans (T.block_mono I _ _ R.deriv))))
  rw [Coeff.star_sup, pull_sup]
  refine sup_le_sup ?_ ?_
  · exact pull_mono _ ((T.tilt_block I _ _ _ c.value).trans (T.block_mono I _ _ R.beta₁))
  · exact hb _ ((T.ceil_block I _ _ R.beta₂).of_le (T.tilt_block I _ _ _ c.value))

theorem savings (hm : m ≤ b.shifts)
    (ha : T.Covers α G (A+(s.flag v).w/2))
    (hb : T.Covers β G (A-(s.flag v).w/2))
    (h : T.block I m 2 (R.g.tilt B) ≤ T.envelope c I R.g) :
    (T.requests α β I s D m U).defect G ≤
      ((T.envelope c I R.g).cap - Module.finrank ℚ K * (R.h₁.area + R.h₂.area))
       + Module.finrank ℚ K * (R.extra.area - R.free.area) := by
  refine (defect_triangle _ (T.extra c R β ⊔ G) _).trans (add_le_add ?_ ?_)
  · refine (defect_mono (T.cleared α β c hm R)
      (T.shorter_pull c R hm ha hb)).trans ((defect_pull_le ..).trans ?_)
    rw [shorter, defect_of_ge, T.cap_blocks I hm R.order]
    refine (sup_le ?_ ?_).trans h
    · exact (T.block_one_le_two ..).trans (T.block_mono I _ _ R.shorter)
    · exact T.block_mono I _ _ (R.order.trans R.shorter)
  · have hj : 1 ≤ 2 := by decide
    have free := hb _ (T.ceil_block I m 1 R.cold)
    rw [defect, sup_right_idem, ← defect]
    refine (defect_mono le_rfl free).trans ((defect_pull_le ..).trans ?_)
    rw [defect_of_ge (T.block_mono I _ _ R.free_le), T.cap_block I hm hj,
      T.cap_block I hm hj, Nat.cast_one, one_mul, one_mul, mul_sub]

end Frame

/-! ## Net tile price -/

/-- Price of the slot requests after flag taps, for one frequency band. -/
def remainder (s : Input K) (v : FinPlace K) (A U : ℝ) (D : Band) : ℝ :=
  Module.finrank ℚ K * (2*(U-A)*D.len - (s.flag v).psi D - 2 * s.δ v * D.width)
    + 2 * Real.log (v.abv (discr K)) * D.width

theorem sum_remainder (s : Input K) (v : FinPlace K) {I : Band}
    (F : Fold v.resPrime I) (A U : ℝ) :
    ∑ D ∈ F.parts, ∑ m ∈ F.shifts D, remainder s v A U (tile v.resPrime D m) =
      remainder s v A U I := by
  simp only [remainder, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    F.sum_len, F.sum_width, F.sum_psi]

/-- Condition for a budget, uniformly in the frame. -/
def Priced (s : Input K) (v : FinPlace K) (P : Prism v.resPrime K)
    (b : Budget v.resPrime) (A U : ℝ) (D : Band) (m : ℕ) : Prop :=
  ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u} (T : Frame L P b)
    {I : Sector} {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
    {α β : ∀ i, Y i →+ T.X i} {G : BProbe L I Y},
    T.Covers α G (A+(s.flag v).w/2) →
    T.Covers β G (A-(s.flag v).w/2) →
    (T.requests α β I s D m U).defect G ≤ remainder s v A U (tile v.resPrime D m)

theorem eventually_priced (s : Input K) (v : FinPlace K) (P : Prism v.resPrime K)
    {A : ℝ} (hA : (s.flag v).w/2 ≤ A) (D : Band) (m : ℕ) :
    ∀ᶠ U in atTop, ∀ᶠ b in ample v.resPrime, Priced s v P b A U D m := by
  obtain ⟨c⟩ := Clearing.exists_clearing s v P m
  obtain ⟨H, discount⟩ := c.discount
  obtain ⟨B, hB, contains⟩ := c.contains
  filter_upwards [Design.eventually v.resPrime D m _ hA c.nonneg c.shift H hB] with U h
  filter_upwards [h, ample_shifts v.resPrime m] with b hd hm
  obtain ⟨R⟩ := hd
  intro ι u L T I Y _ _ α β G ha hb
  refine (T.savings c R hm ha hb (contains hm T I R.g)).trans ?_
  refine (add_le_add (sub_le_sub_right (discount hm T I R.high) _) le_rfl).trans_eq ?_
  have net := R.net
  rw [remainder, tile, Band.len_scale, Band.width_scale]
  unfold tile at net
  linear_combination (Module.finrank ℚ K : ℝ) * net

end OAI.NumberTheory.Beal.Jets
end
end

end

section
-- merged from OAI.NumberTheory.Beal.JetBounds.OverlapMeet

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

namespace FlagOverlap
open ScaledModel (overlapCoords)

variable {I : Sector} {A U : ℝ} {F : Fold v.resPrime s.band}

/-! ## Coordinates and taps -/

abbrev Coord (s : Input K) (b : Budget v.resPrime) :=
  overlapCoords s → b.alphabet K

def entry (r : s.Rows) : Coord s b →+ b.alphabet K :=
  Pi.evalAddMonoidHom _ (.inl r)

def rows : Coord s b →+ (s.Rows → b.alphabet K) :=
  AddMonoidHom.pi entry

theorem rows_surj : Function.Surjective (rows (s := s) (b := b)) :=
  fun x => ⟨Sum.elim x 0, rfl⟩

def cipher (r : s.Rows) : Coord s b →+ b.alphabet K where
  toFun x := x (.inl r) - ∑ i, modO _ (s.L r i) * x (.inr i)
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; abel

def flag (f : Fin 2 → ℤ) : Coord s b →+ b.alphabet K where
  toFun x := ∑ i, (f i : b.alphabet K) * x (.inr i)
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

abbrev alpha (s : Input K) (b : Budget v.resPrime) : Coord s b →+ b.alphabet K :=
  flag (s.flag v).α

abbrev beta (s : Input K) (b : Budget v.resPrime) : Coord s b →+ b.alphabet K :=
  flag (s.flag v).β

theorem slot_eq (τ : Gal(K/ℚ)) (x : Coord s b) :
    entry (s.slot τ) x = cipher (s.slot τ) x +
      (modO _ (hot s v τ) * alpha s b x + modO _ (cold s v τ) * beta s b x) := by
  have he (i) : s.L (s.slot τ) i =
      hot s v τ * (s.flag v).α i + cold s v τ * (s.flag v).β i :=
    Flag.coords ..
  change x _ = x _ - (∑ i, modO _ (s.L (s.slot τ) i) * x (.inr i)) +
    (_ * (∑ i, ((s.flag v).α i : b.alphabet K) * x (.inr i)) +
     _ * (∑ i, ((s.flag v).β i : b.alphabet K) * x (.inr i)))
  simp only [he, map_add, map_mul, map_intCast, add_mul, mul_assoc, Finset.sum_add_distrib,
    ← Finset.mul_sum, sub_add_cancel]

def listen (t : ℝ) (f : Coord s b →+ b.alphabet K) : BProbe L I (fun _ => Coord s b) :=
  (tap t).pull (fun _ => f)

def taps (A U : ℝ) : BProbe L I (fun _ => Coord s b) :=
  Finset.univ.sup (fun r => listen U (cipher r)) ⊔
  (listen (A + (s.flag v).w/2) (alpha s b) ⊔ listen (A - (s.flag v).w/2) (beta s b))

/-! ## Markers -/

variable (T : Frame L P b)

def lit (f : Coord s b →+ b.alphabet K) (i) : Coord s b →+ T.X i :=
  (T.lit i).comp f

theorem covers {Q : BProbe L I (fun _ => Coord s b)} (f) {t : ℝ}
    (ht : 0 ≤ t) (h : listen t f ≤ Q) :
    T.Covers (lit T f) Q t := by
  intro R hr
  unfold lit
  rw [← pull_pull]
  exact (pull_mono _ ((le_tap ht).mpr (hr.pull ht _))).trans h

def want (I : Sector) (U : ℝ) (D : Band) (m : ℕ) (τ : Gal(K/ℚ)) :
    BProbe L I (fun _ => Coord s b) :=
  (T.jet I (branch v m τ) 2 (Strip.rect b D U)).pull (lit T (entry (s.slot τ)))

def marker (F : Fold v.resPrime s.band) (I : Sector) (U : ℝ) :=
  F.parts.sup fun D => (F.shifts D).sup fun m => Finset.univ.sup (want (s := s) T I U D m)

theorem marker_ceil (hu : 0 ≤ U) : (marker T F I U).Ceil U :=
  ceil_finset_sup hu fun _ _ => ceil_finset_sup hu fun _ _ => ceil_finset_sup hu fun _ _ =>
    (T.ceil_jet I _ 2 ((Strip.le_rect hu).mp le_rfl).2).pull hu _

theorem cap_marker :
    (marker T F I U).cap = (T.mark F I 2 (fun D => Strip.rect b D U)).cap := by
  rw [← cap_pull (fun _ => rows) (T.mark F I 2 _) (Eventually.of_forall fun _ => rows_surj)]
  simp only [Frame.mark, pull_finset_sup, pull_pull]
  rfl

/-- The overlap meet over the high-precision alphabet, at floor zero. -/
def meet (F : Fold v.resPrime s.band) (I : Sector) (A U : ℝ) :=
  marker T F I U ⊓ taps A U

/-! ## Defect -/

theorem supply_slot (hu : 0 ≤ U) (D : Band) (m : ℕ) :
    Finset.univ.sup (want T I U D m) ≤ taps A U ⊔
      T.requests (lit T (alpha s b)) (lit T (beta s b)) I s D m U := by
  apply Finset.sup_le
  intro τ _
  let j := s.slot τ
  let f := lit T (cipher j)
  let g := T.C.row (lit T (alpha s b)) (lit T (beta s b))
    (P.of (hot s v τ)) (P.of (cold s v τ))
  have he : ∀ᶠ i in u, ∀ x, lit T (entry j) i x = (f+g) i x := by
    filter_upwards [T.compatible (hot s v τ), T.compatible (cold s v τ)] with i h1 h2 x
    have lp (a) : lit T a i x = T.literal i (a x) := rfl
    simp only [f, g, lp, j, Pi.add_apply, AddMonoidHom.add_apply, Coeff.row_apply,
      slot_eq, map_add, map_mul, h1, h2]
  refine (pull_congr _ he).trans_le ((pull_add_le ..).trans (sup_le_sup ?_ ?_))
  · apply covers T _ hu
    · exact le_sup_of_le_left (Finset.le_sup_of_le (Finset.mem_univ j) le_rfl)
    · exact T.ceil_jet _ _ _ ((Strip.le_rect hu).mp le_rfl).2
  · unfold Frame.requests
    exact Finset.le_sup_of_le (Finset.mem_univ τ) le_rfl

private theorem defect_sum {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    {α : Type} (d : Finset α) (f : α → BProbe L I X) (Q : BProbe L I X) :
    (d.sup f).defect Q ≤ ∑ i ∈ d, (f i).defect Q :=
  (defect_mono le_rfl (Finset.sup_le (f := fun _ => Q) (fun _ _ => le_rfl))).trans
    (defect_finset_sup d f (fun _ => Q))

theorem defect_marker (hA : (s.flag v).w/2 ≤ A) (hu : 0 ≤ U)
    (h : ∀ D ∈ F.parts, ∀ m ∈ F.shifts D, Priced s v P b A U D m) :
    (marker T F I U).defect (taps A U) ≤ remainder s v A U s.band := by
  rw [← sum_remainder s v F]
  refine (defect_sum ..).trans (Finset.sum_le_sum fun D hd =>
    (defect_sum ..).trans (Finset.sum_le_sum fun m hm => ?_))
  refine (defect_mono (supply_slot T (A := A) hu D m) le_rfl).trans ?_
  rw [sup_comm, defect, sup_right_idem, ← defect]
  apply h D hd m hm T
  · apply covers
    · linarith only [hA, (s.flag v).w_nonneg]
    · exact le_sup_of_le_right le_sup_left
  · exact covers T _ (sub_nonneg.mpr hA) (le_sup_of_le_right le_sup_right)

/-- Target overlap. -/
def gain (s : Input K) (v : FinPlace K) (A loss : ℝ) : ℝ :=
  Module.finrank ℚ K * (2 * s.band.len * A + (s.flag v).psi s.band +
    2 * s.band.width * s.δ v) -
    2 * s.band.width * Real.log (v.abv (discr K)) - 4 * loss

theorem eventually_gain [IsGalois ℚ K] (P : Prism v.resPrime K)
    (F : Fold v.resPrime s.band) (hA : (s.flag v).w/2 ≤ A) :
    ∀ᶠ U in atTop, ∀ᶠ b in ample v.resPrime,
      ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u} (T : Frame L P b) (I : Sector),
        gain s v A (F.loss P) ≤ (meet T F I A U).cap := by
  have h : ∀ᶠ U in atTop, ∀ᶠ b in ample v.resPrime, ∀ D ∈ F.parts, ∀ m ∈ F.shifts D,
      Priced s v P b A U D m := by
    apply double_finset
    intro D _
    apply double_finset
    exact fun m _ => eventually_priced s v P hA D m
  filter_upwards [h, F.eventually_active P 2 1 one_pos] with U hp ha
  filter_upwards [hp, ha] with b price active
  simp only [Band.scale_one] at active
  intro ι u L T I
  have hd := defect_marker T (I := I) hA active.pos price
  rw [defect_inf, cap_marker, T.cap_mark active I (by decide) le_rfl, remainder,
    Nat.cast_ofNat] at hd
  rw [gain, meet]
  linear_combination hd

end FlagOverlap
end OAI.NumberTheory.Beal.Jets
end
end

end

section
-- merged from OAI.NumberTheory.Beal.JetBounds.OverlapDescent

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

namespace FlagOverlap
open ScaledModel (overlapCoords)

variable {I : Sector} {A U : ℝ} {F : Fold v.resPrime s.band}

section
omit [NumberField K]

def lower {n n' : ℕ} {α : Type} (h : n ∣ n') (i : ι) :
    (α → ModO K n') →+ (α → ModO K n) :=
  AddMonoidHom.pi (fun k => (down h i).comp (Pi.evalAddMonoidHom _ k))

theorem surj_lower {n n' : ℕ} (α : Type) (h : n ∣ n') :
    ∀ᶠ (i : ι) in u, Function.Surjective (lower (K := K) (α := α) h i) := by
  filter_upwards [surj_down (K := K) h] with i hi x
  choose y hy using fun k => hi (x k)
  exact ⟨y, funext hy⟩

theorem lower_modO {n n' : ℕ} {α : Type} (h : n ∣ n') (i : ι) (x : α → 𝓞 K) :
    lower h i (fun k => modO _ (x k)) = fun k => modO _ (x k) :=
  funext (fun _ => down_modO h i _)

end

def mulAll (n : ℕ) (i : ι) : Coord s b →+ Coord s b :=
  AddMonoidHom.pi (fun k => (mulBy (n : 𝓞 K) i).comp (Pi.evalAddMonoidHom _ k))

variable (T : Frame L P b)

theorem kill_jet {i : Slot v.resPrime K} (hi : i.1 ≤ b.shifts)
    {g : Strip b} {e : ℕ} (hl : g.Low (e * threshold v.resPrime i.1)) :
    T.C.star ((v.resPrime.val ^ (e*2) : ℕ) : P.R) (T.jet I i 2 g) = ⊥ := by
  let a := (v.resPrime.val : P.R)
  let t := P.teich i.1 v.resPrime.val
  have k := T.C.kill_down (T.jet_le I i 2 g) (T.kill_teich_p_pow I _ _ hl)
  have d : P.eta i ∣ a - t := (P.xi_def i.1) ▸ P.eta_dvd_xi i
  have d' : P.eta i ^ 2 ∣ (a^e - t^e)^2 :=
    pow_dvd_pow_of_dvd (d.trans (sub_dvd_pow_sub_pow ..)) 2
  have d'' : t^e ∣ (a^e)^2 - (a^e - t^e)^2 :=
    (dvd_of_eq (sub_sub_cancel (a^e) (t^e)).symm).trans (sub_dvd_pow_sub_pow ..)
  rw [Nat.cast_pow, pow_mul, T.C.star_congr (T.C.kill_dvd k d'')]
  exact T.C.kill_dvd (T.kill_jet I hi le_rfl g) d'

theorem kill_marker (hu : 0 ≤ U)
    (hs : ∀ D ∈ F.parts, ∀ m ∈ F.shifts D, m ≤ b.shifts)
    {e : ℕ} (h : s.band.hi * U ≤ e * Real.log v.resPrime.val) :
    (marker T F I U).pull (mulAll (v.resPrime.val ^ (e*2))) = ⊥ := by
  simp only [marker, pull_finset_sup]
  refine le_bot_iff.mp (Finset.sup_le fun D hd =>
    Finset.sup_le fun m hm => Finset.sup_le fun τ _ => ?_)
  let i := branch v m τ
  let a := v.resPrime.val ^ (e*2)
  have hl : (Strip.rect b D U).Low (e * threshold v.resPrime m) := by
    obtain ⟨onD, hc⟩ := (Strip.le_rect (b := b) (D := D) hu).mp le_rfl
    refine (onD.low hc).mono ?_
    rw [threshold, ← mul_div_assoc, ← factor, le_div_iff₀' (factor_pos v.resPrime m), ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (Band.le_iff.mp (F.tile_le hd hm)).2 hu).trans h
  let Q := T.jet I i 2 (Strip.rect b D U)
  have hk : (Q.pull T.lit).pull (mulBy (a : 𝓞 K)) = ⊥ := by
    rw [T.lit_mulBy, map_natCast, kill_jet T (i := i) (hs D hd m hm) hl, pull_bot]
  have he := congrArg (fun q => q.pull (fun _ => entry (s.slot τ))) hk
  simp only [pull_pull, pull_bot] at he
  rw [want, pull_pull]
  exact he.le

/-- Descend to precision fixed from U. -/
theorem descend (hu : 0 ≤ U)
    (hs : ∀ D ∈ F.parts, ∀ m ∈ F.shifts D, m ≤ b.shifts)
    {e : ℕ} (h : s.band.hi * U ≤ e * Real.log v.resPrime.val)
    (hd : v.resPrime.val ^ (e*2) ∣ v.resPrime.val ^ b.n) :
    ∃ Q : BProbe L I (fun _ => overlapCoords s → ModO K (v.resPrime.val ^ (e*2))),
      Q.pull (lower hd) = meet T F I A U ∧ Q.Ceil U := by
  apply exists_descend hu ((marker_ceil T hu).of_le inf_le_left) (lower hd) (surj_lower _ hd)
    (mulAll (v.resPrime.val ^ (e*2)))
  · exact le_bot_iff.mp ((pull_mono _ inf_le_left).trans_eq (kill_marker T hu hs h))
  · intro i x hx
    choose y hy using fun k => down_ker hd i (x k) (congrFun hx k)
    exact ⟨y, funext hy⟩

end FlagOverlap
end OAI.NumberTheory.Beal.Jets
end
end

end

section
-- merged from OAI.NumberTheory.Beal.JetBounds.Extraction

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets

namespace FlagOverlap
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open ScaledModel (overlapCoords)

variable {c : Cut} {d : ℝ}

/-! ## Supply above the basal height -/

section

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P Q : BProbe L c.J X} {G : BProbe L c.J Y} {x : W.Val X}

def Gets (W : World L) (c : Cut) (d : ℝ) (P : BProbe L c.J X) (x : W.Val X) : Prop :=
  W.Has ((P.raw.shift (up d)).focus c.I 0) x

theorem Gets.mono (hx : Gets W c d P x) (h : Q ≤ P) : Gets W c d Q x :=
  World.Has.mono hx (Probe.focus_mono c.le (Probe.shift_le_shift_iff.mpr h))

theorem gets_sup : Gets W c d (P ⊔ Q) x ↔ Gets W c d P x ∧ Gets W c d Q x := by
  unfold Gets
  rw [raw_sup, Probe.shift_sup, Probe.focus_sup _ _ _ c.le, World.has_sup]

theorem gets_bot :
    Gets W c d ⊥ x ↔ W.Has (Probe.mask c.J 0 (up d) : Probe L c.I X) x := by
  rw [Gets, raw_bot, Probe.shift_tap, zero_add]; rfl

theorem gets_all {α : Type*} {S : Finset α} {f : α → BProbe L c.J X}
    (hx : Gets W c d ⊥ x) (h : ∀ i ∈ S, Gets W c d (f i) x) :
    Gets W c d (S.sup f) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa
  | insert _ _ _ ih =>
    rw [Finset.sup_insert, gets_sup]
    rw [Finset.forall_mem_insert] at h
    exact ⟨h.1, ih h.2⟩

theorem gets_pull (hd : 0 ≤ d) {f : ∀ i, X i →+ Y i}
    (hx : Gets W c d ⊥ x) :
    Gets W c d (G.pull f) x ↔ Gets W c d G (fun i w => f i (x i w)) := by
  have h : ∀ r ∈ c.J, temp r 0 ≤ temp r (up d) := fun _ _ => by simpa
  rw [gets_bot] at hx
  unfold Gets
  rw [raw_pull, Probe.shift_pull, zero_add, Probe.pull_raise _ _ h, Probe.focus_sup _ _ _ c.le,
    ← Probe.pull_focus _ _ _ c.le, World.has_sup, World.has_pull]
  exact ⟨fun hh => hh.1.2, fun hy => ⟨⟨hx.mono (Probe.tap_le_mask c.le h), hy⟩, hx⟩⟩

theorem gets_cool (hd : 0 ≤ d) (hx : Gets W c d ⊥ x)
    (hp : W.Supplies c P x) : Gets W c d (P.cool d) x := by
  rw [Gets, shift_cool P hd, Probe.focus_sup _ _ _ c.le, World.has_sup]
  exact ⟨hp, gets_bot.mp hx⟩

variable {K : Type} [Field K] [NumberField K]
variable {α : Type} {x : α → W.Val (fun _ => 𝓞 K)}

def reduceTuple (n : ℕ) (W : World L) (x : α → W.Val (fun _ => 𝓞 K)) :
    W.Val (fun _ => α → ModO K n) :=
  fun i w j => modO n (x j i w)

theorem basal [Finite α] (hx : ∀ i, W.HasTapMod c d 0 (x i)) (n : ℕ) [NeZero n] :
    Gets W c d ⊥ (reduceTuple n W x) :=
  gets_bot.mpr ((World.has_mask_pi (X := (fun _ _ => ModO K n)) c.le _).mpr fun i =>
    (hx i).send_exact (fun _ => (modO n).toAddMonoidHom))

theorem gets_lower [Finite α] {n m : ℕ} [NeZero m] [NeZero n]
    {P : BProbe L c.J (fun _ => α → ModO K m)}
    (hd : 0 ≤ d) (hx : ∀ i, W.HasTapMod c d 0 (x i)) (h : m ∣ n) :
    Gets W c d (P.pull (lower h)) (reduceTuple n W x) ↔ Gets W c d P (reduceTuple m W x) := by
  rw [gets_pull hd (basal hx n)]
  exact iff_of_eq (congrArg (Gets W c d P)
    (funext fun i => funext fun w => lower_modO h i (fun j => x j i w)))

end

open OAI.NumberTheory.Transcendence.Arith Profile

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame L.series P b}

variable {s : Spectral.Input K} {F : Fold v.resPrime s.band}
variable {A U : ℝ} {x : overlapCoords s → W.Val (fun _ => 𝓞 K)}

/-! ## Taps -/

theorem gets_listen (hd : 0 ≤ d) (hx : ∀ i, W.HasTapMod c d 0 (x i)) {t : ℝ} (ht : 0 ≤ t)
    (f : Coord s b →+ b.alphabet K) {y} (hy : W.HasTapMod c (d+t) 0 y)
    (he : ∀ i w, f (reduceTuple _ W x i w) = modO _ (y i w)) :
    Gets W c d (listen t f) (reduceTuple _ W x) := by
  rw [listen, gets_pull hd (basal hx _), Gets, raw_tap ht, Probe.shift_tap, add_comm, ← up_add]
  simp_rw [he]
  exact hy.send_exact fun _ => (modO _).toAddMonoidHom

theorem gets_flag (hd : 0 ≤ d) (hx : ∀ i, W.HasTapMod c d 0 (x i)) {t : ℝ} (ht : 0 ≤ t)
    {f : Fin 2 → ℤ} (hy : W.HasTapMod c (d+t) 0 (∑ j, f j • x (.inr j))) :
    Gets W c d (listen t (flag (b := b) f)) (reduceTuple _ W x) := by
  refine gets_listen hd hx ht _ hy fun i w => ?_
  simp [flag, reduceTuple, zsmul_eq_mul]

theorem by_taps (hd : 0 ≤ d) (hu : 0 ≤ U) (hA : (s.flag v).w/2 ≤ A)
    (hx : ∀ i, W.HasTapMod c d 0 (x i))
    (hc : ∀ i, W.HasTapMod c (d+U) 0 (x (.inl i) - ∑ j, s.L i j • x (.inr j)))
    (ha : W.HasTapMod c (d+(A + (s.flag v).w/2)) 0 (∑ j, (s.flag v).α j • x (.inr j)))
    (hb : W.HasTapMod c (d+(A - (s.flag v).w/2)) 0 (∑ j, (s.flag v).β j • x (.inr j))) :
    Gets W c d (meet T F c.J A U) (reduceTuple _ W x) := by
  rw [meet]
  refine Gets.mono ?_ inf_le_right
  rw [taps, gets_sup, gets_sup]
  refine ⟨?_, gets_flag hd hx (by linarith only [hA, (s.flag v).w_nonneg]) ha,
    gets_flag hd hx (sub_nonneg.mpr hA) hb⟩
  refine gets_all (basal hx _) fun i _ => gets_listen hd hx hu _ (hc i) fun _ _ => ?_
  simp [cipher, reduceTuple]

/-! ## Markers -/

structure Sized (F : Fold v.resPrime s.band) (b : Budget v.resPrime) (d U : ℝ) : Prop where
  shifts D : D ∈ F.parts → ∀ m ∈ F.shifts D, m ≤ b.shifts
  flat D : D ∈ F.parts → (Strip.rect b D (d+U)).Flat D (d+U)

theorem eventually_sized (F : Fold v.resPrime s.band) (hd : 0 ≤ d) (hu : 0 ≤ U) :
    ∀ᶠ b in ample v.resPrime, Sized F b d U := by
  have hs : ∀ᶠ b in ample v.resPrime,
      ∀ D ∈ F.parts, ∀ m ∈ F.shifts D, m ≤ b.shifts := by
    simp only [eventually_all_finset]; exact fun _ _ _ _ => ample_shifts ..
  have hf : ∀ᶠ b in ample v.resPrime, ∀ D ∈ F.parts,
      (Strip.rect b D (d+U)).Flat D (d+U) :=
    (eventually_all_finset _).mpr fun _ _ => ample_rect _ _ (add_nonneg hd hu)
  filter_upwards [hs, hf] with b hs hf
  exact ⟨hs,hf⟩

theorem by_marker [Profiles] (h : Ready T) (hd : 0 ≤ d) (hu : 0 ≤ U) (hs : Sized F b d U)
    (hx : ∀ i, W.HasTapMod c d 0 (x i))
    (hf : ∀ τ, L.Feeds W c ⟨τ, s.band.scale κ h.pos⟩ (d+U) (x (.inl (s.slot τ)))) :
    Gets W c d (meet T F c.J A U) (reduceTuple _ W x) := by
  rw [meet]
  refine Gets.mono ?_ inf_le_left
  refine gets_all (basal hx _) fun D hD => gets_all (basal hx _) fun m hm =>
    gets_all (basal hx _) fun τ _ => ?_
  rw [want, gets_pull hd (basal hx _)]
  let y := x (.inl (s.slot τ))
  change Gets W c d _ (T.push W y)
  have h₀ : Gets W c d ⊥ (T.push W y) :=
    gets_bot.mpr ((hx _).send_exact fun i => (T.global i).toAddMonoidHom)
  let g := Strip.rect b D (d+U)
  have flat : g.Flat D (d+U) := hs.flat D hD
  have wants : g.Wants (freq v κ m) (s.band.scale κ h.pos) (d+U) := by
    refine ⟨flat.ceil, fun r _ hr => flat.onBand fun hmem => hr ?_⟩
    rw [freq, mul_assoc, Band.mul_mem_scale]
    exact F.tile_le hD hm ((D.mul_mem_scale ..).mpr hmem)
  refine (gets_cool hd h₀ (h.feeds (hs.shifts D hD m hm) (hf τ) wants)).mono ?_
  rw [T.jet_cool _ _ _ _ hd]
  obtain ⟨ho,hc⟩ := (Strip.le_rect (b := b) (D := D) hu).mp le_rfl
  refine T.jet_mono _ _ _ (ho.le fun r hr => (hc r (D.mem_pos hr)).trans ?_)
  rw [g.cool_apply hd, flat.of_mem hr, add_sub_cancel_left]
  exact le_max_right ..

end FlagOverlap
end OAI.NumberTheory.Beal.Jets
end
end

end

section
-- merged from OAI.NumberTheory.Beal.JetBounds.Leaf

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

variable [Profiles] {s : Spectral.Input K} {F : Fold v.resPrime s.band}

theorem Ready.leafPack [IsGalois ℚ K] {g : Band → Strip b} {t : ℝ}
    (h : Ready T) (a : F.Active P 1 g t (1/2) (by norm_num)) (I : Sector) :
    Nonempty (L.LeafPack h.pos s I t (F.loss P)) := by
  let M := T.mark F I 1 g
  refine ⟨⟨v.resPrime.val ^ b.n, M.raw, M.floor, ?_, ?_⟩⟩
  · rw [Probe.cap_zero, M.len_raw, T.cap_mark a I le_rfl (by decide)]
    norm_num
  intro W x ht hf hp τ
  let D₀ := s.band.scale (κ/2) (div_pos h.pos (by norm_num))
  refine ScaledModel.RealizesProfile.of_cover (s := F.parts.sigma F.shifts)
    (f := fun i r => g i.1 (r / freq v κ i.2)) ?_
    (fun _ _ => (scaled_win h.pos _ _).toRadial) (D₀.window_up ..).toRadial ?_
  · rintro ⟨D, m⟩ hi
    obtain ⟨hd, hm⟩ := Finset.mem_sigma.mp hi
    apply (h.iff_realizesProfile (a.shifts_ok D hd m hm) (ht _) (hf _)).mp
    apply World.supplies_full.mpr
    have sl := (T.mark_le F (Q := M)).mp le_rfl D hd m hm τ
    exact (has_pull.mp (hp.mono (raw_mono sl))).2
  · intro r _
    by_cases hr : r ∈ D₀
    · obtain ⟨D, hd, m, hm, he⟩ := F.tile_cover ((Band.mem_scale ..).mp hr)
      refine ⟨⟨D,m⟩, Finset.mem_sigma.mpr ⟨hd,hm⟩, ?_⟩
      rw [D₀.up_of_mem _ _ hr, max_eq_right a.pos]
      apply le_of_eq
      symm
      apply (a.flat D hd).of_mem
      rw [Band.mem_scale]
      rw [tile, Band.mem_scale] at he
      rwa [show r / freq v κ m / (1/2) = r / (κ/2) / factor v.resPrime m by
        simp only [freq, factor, div_eq_mul_inv, mul_inv_rev, inv_inv]; ring]
    · obtain ⟨D, hd, m, hm, _⟩ := F.tile_cover s.band.lo_mem
      refine ⟨⟨D,m⟩, Finset.mem_sigma.mpr ⟨hd,hm⟩, ?_⟩
      rw [D₀.up_of_notMem _ _ hr]
      exact (g D).nonneg _

theorem eventually_leaf [IsGalois ℚ K] (h : Available v P) (F : Fold v.resPrime s.band) :
    ∀ᶠ t in atTop, ∀ {κ : ℝ} (L : ScaledModel v κ) (hk : 0 < κ) (I : Sector),
      Nonempty (L.LeafPack hk s I t (F.loss P)) := by
  filter_upwards [F.eventually_active P 1 (1/2) (by norm_num)] with t ht
  obtain ⟨b, hb⟩ := ht.exists
  intro κ L hk I
  obtain ⟨T, hr⟩ := h L hk b
  exact Ready.leafPack (T := T) ⟨hk, hr⟩ hb I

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

variable [Profiles] {s : Spectral.Input K}

namespace FlagOverlap
open ScaledModel (overlapCoords)

variable {F : Fold v.resPrime s.band} {A U d : ℝ} {c : Cut} {N : ℕ} [NeZero N]

theorem build (h : Ready T)
    (hA : (s.flag v).w/2 ≤ A) (hu : 0 ≤ U) (hd : 0 ≤ d) (hs : Sized F b d U)
    {e : ℕ} (he : s.band.hi * U ≤ e * Real.log v.resPrime.val) (hb : e*2 ≤ b.n)
    (dvd : v.resPrime.val ^ (e*2) ∣ N)
    (hg : gain s v A (F.loss P) ≤ (meet T F c.J A U).cap) :
    Nonempty (L.FlagOverlap h.pos s c d A U (F.loss P) N) := by
  have bd := pow_dvd_pow v.resPrime.val hb
  obtain ⟨Q, hq, ceil⟩ := descend (A := A) (I := c.J) T hu hs.shifts he bd
  let R := Q.pull (lower dvd)
  have hc : gain s v A (F.loss P) ≤ R.cap := by
    unfold R
    rwa [cap_pull _ _ (surj_lower ..), ← cap_pull (lower bd) Q (surj_lower ..), hq]
  have via {W : World L.series} {x : overlapCoords s → W.Val (fun _ => 𝓞 K)}
      (hx : ∀ i, W.HasTapMod c d 0 (x i)) :
      Gets W c d R (reduceTuple _ W x) ↔
      Gets W c d (meet T F c.J A U) (reduceTuple _ W x) := by
    rw [← hq, gets_lower hd hx bd]
    exact gets_lower hd hx dvd
  refine ⟨⟨R.raw.shift (up d), ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [Probe.shift_tap, zero_add] using
      (Probe.shift_le_shift_iff (a := up d)).mpr R.floor
  · rw [add_comm d U, up_add, ← Probe.shift_tap]
    exact Probe.shift_le_shift_iff.mpr (ceil.pull hu _)
  · rw [Probe.cap, Probe.len_shift, add_sub_cancel_right, ← R.scale_cap]
    exact (scale_le _ _).mpr hc
  · intro W x hx hf
    exact (via hx).mpr (by_marker h hd hu hs hx hf)
  · intro W x hx hc ha hb
    exact (via hx).mpr (by_taps hd hu hA hx hc ha hb)

end FlagOverlap

open FlagOverlap

theorem flagOverlap [IsGalois ℚ K] (lower : Lower K)
    (s : Spectral.Input K) (v : FinPlace K) (A : ℝ) (hA : (s.flag v).w/2 ≤ A) :
    ∃ loss : ℝ, 0 ≤ loss ∧
    (∀ᶠ t in atTop, ∀ {κ : ℝ} (L : ScaledModel v κ) (hk : 0 < κ) (I : Sector),
      Nonempty (L.LeafPack hk s I t loss)) ∧
    (∀ᶠ U in atTop, ∃ q : ℕ, 0 < q ∧
      ∀ {κ : ℝ} (L : ScaledModel v κ) (hk : 0 < κ)
        (N : ℕ) [NeZero N] (_ : q ∣ N) (c : Cut) (d : ℝ) (_ : 0 ≤ d),
        Nonempty (L.FlagOverlap hk s c d A U loss N)) := by
  obtain ⟨P, hp⟩ := lower v
  obtain ⟨F⟩ := Fold.exists_fold v.resPrime s.band
  refine ⟨F.loss P, F.loss_nonneg P, eventually_leaf hp F, ?_⟩
  filter_upwards [eventually_ge_atTop 0, eventually_gain P F hA] with U hu hg
  obtain ⟨e, he⟩ := exists_nat_gt (s.band.hi * U / Real.log v.resPrime.val)
  rw [div_lt_iff₀ (NeutralSubstitution.prime_log_pos _)] at he
  refine ⟨v.resPrime.val ^ (e*2), pow_pos v.resPrime.prop.pos _, ?_⟩
  intro κ L hk N _ dvd c d hd
  obtain ⟨b, price, size, _, _, big⟩ :=
    (hg.and ((eventually_sized F hd hu).and (ample_ge _ 0 0 (e*2)))).exists
  obtain ⟨T, hr⟩ := hp L hk b
  exact FlagOverlap.build ⟨hk, hr⟩ hA hu hd size he.le big dvd (price T _)

end OAI.NumberTheory.Beal.Jets
