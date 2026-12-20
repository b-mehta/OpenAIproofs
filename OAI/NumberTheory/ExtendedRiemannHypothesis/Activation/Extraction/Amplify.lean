module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Defs
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Box
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Basic
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Cover
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Basic
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.TapPL
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Embedding
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Basic
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Change
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Reindex
import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.CenteredPrice
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Decode
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Coeff
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.Defs
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Interpolate
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.API
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Read
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Read
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Kernels

attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Box

/-!
# Arithmetic data for the catalyst

Chapter 11 (extraction in characteristic zero). Tables of boxes, budgets
and shared scalars, keeping exactly the properties needed for interpolation.
We use boxes cut out by log width (`WidthLE`) rather than basis coordinates.
For small relative enlargement, pigeonhole among many successive boxes;
a crude log-cardinality estimate suffices.
-/

open Filter Real

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction

/-- * `B`: amplifier copy count;
* `W`: allowed output values;
* `C`: shared interpolation scalars (enough points for all `B` copies);
* `Z`: catalyst box;
* `Z'`: enlarged box for the affine combinations.

`C` and `W` are also finite subsets in the same ring to simplify notation. -/
public structure Box (R : Type*) [CommRing R] where
  B : ℕ
  W : Finset R
  C : Finset R
  Z : Finset R
  Z' : Finset R
  pos : 0 < B
  nonempty_Z : Z.Nonempty
  zero_notMem_C : 0 ∉ C
  card : B * W.card < C.card
  affine (z : Z) (c : C) (w : W) : (z : R) + (c : R) * (w : R) ∈ Z'

public section
namespace Box

variable {R : Type*} [CommRing R] (b : Box R)

theorem nonempty_C : b.C.Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) b.card)

instance : Nonempty b.C := b.nonempty_C.to_subtype
instance : Nonempty b.Z := b.nonempty_Z.to_subtype

/-- A catalyst plus the output times the shared scalar, in the enlarged alphabet. -/
@[expose] def line (z : b.Z) (c : b.C) (w : b.W) : b.Z' := ⟨_, b.affine z c w⟩
end Box

end

private lemma small_growth {n : ℕ} (f : ℕ → ℝ) (hn : 0 < n)
    {ε : ℝ} (h : f n ≤ f 0 + n * ε) : ∃ i < n, f (i + 1) ≤ f i + ε := by
  by_contra! h'
  have ht : ∑ _i ∈ Finset.range n, ε < ∑ i ∈ Finset.range n, (f (i + 1) - f i) :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hn.ne')
      (by intro i hi; specialize h' i (Finset.mem_range.mp hi); linarith)
  rw [Finset.sum_range_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at ht
  linarith

variable {R : Type*} [CommRing R] [CharZero R]

/-- Small-loss catalyst boxes for a width window of size `O(m)`.

Only a crude log-cardinality bound is used. All resulting catalyst values in `Z`
have log width `O(m)` as well; this lets us separate them by reduction. -/
private theorem exists_box_aux
    (hgrowth : ∃ D : ℝ, 0 ≤ D ∧ ∀ h : ℝ, 0 ≤ h → ∃ S : Finset R,
      (∀ x, x ∈ S ↔ WidthLE x h) ∧ log S.card ≤ D * (h + 2))
    (H : ℝ) (hH : 0 ≤ H) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ m : ℕ in atTop, ∃ b : Box R,
      (∀ x : R, WidthLE x (H * m) → x ∈ b.W) ∧ (∀ z ∈ b.Z, WidthLE z (K * m)) ∧
      log b.C.card ≤ b.B * ε ∧ log b.Z'.card ≤ log b.Z.card + ε := by
  classical
  obtain ⟨D, hD, hD'⟩ := hgrowth
  -- Constant A for the scalar range, K for all catalyst widths.
  let A := D * (H + 2) + 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let K := H + A + 2
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  have big (x : ℝ) : ∀ᶠ m : ℕ in atTop, x ≤ m * ε := by
    filter_upwards
      [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (x / ε))]
      with m hm using (div_le_iff₀ hε).mp hm
  filter_upwards [eventually_ge_atTop 1, big A, big (D * (K + 2))] with m hm ha hk
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  let B := m ^ 2
  have hB : 0 < B := by dsimp [B]; positivity
  have small (x : ℝ) (hx : x ≤ m * ε) : x * m ≤ B * ε := by
    dsimp [B]
    push_cast
    nlinarith
  have grows_small : log (B + 1) ≤ 2 * m := by
    rw [log_le_iff_le_exp (by positivity), two_mul, exp_add]
    dsimp [B]
    push_cast
    nlinarith [add_one_le_exp (m : ℝ)]

  -- Output box and scalar range.
  obtain ⟨W, hW, hg⟩ := hD' (H * m) (by positivity)
  have hn : W.Nonempty := ⟨0, (hW 0).mpr WidthLE.zero⟩
  let C : Finset R := (Finset.Ioc 0 ((B + 1) * W.card)).image Nat.cast
  have hC : C.card = (B + 1) * W.card := by
    simp [C, Finset.card_image_of_injective _ Nat.cast_injective]
  have hC0 : 0 ∉ C := by simp [C]
  have hCpos : 0 < (C.card : ℝ) := by have := hn.card_pos; rw [hC]; positivity
  have hCwidth : log C.card ≤ A * m := by
    have := hn.card_pos
    rw [hC, Nat.cast_mul, log_mul (by positivity) (by positivity), Nat.cast_add, Nat.cast_one]
    refine (add_le_add grows_small hg).trans ?_
    dsimp [A]
    nlinarith

  -- A chain of boxes absorbing successively more translates.
  let s (i : ℕ) := H * m + A * m + log (i + 1)
  choose Z hZ hgZ using fun i => hD' (s i) (by
    dsimp [s]
    exact add_nonneg (by positivity) (log_nonneg (by simp)))
  have hnZ (i : ℕ) : (Z i).Nonempty := ⟨0, (hZ _ 0).mpr WidthLE.zero⟩
  have swidth (i : ℕ) (hi : i ≤ B) : s i ≤ K * m := by
    have := log_le_log (x := i + 1) (y := B + 1) (by positivity) (by gcongr)
    dsimp [s, K]
    linarith
  obtain ⟨i, hi, hz⟩ := small_growth (fun i => log (Z i).card) hB (ε := ε) (by
    have : 0 ≤ log (Z 0).card := log_nonneg (by exact_mod_cast (hnZ 0).card_pos)
    refine le_add_of_nonneg_of_le this ((hgZ B).trans (le_trans ?_ (small _ hk)))
    rw [mul_assoc]
    gcongr
    linarith [swidth B le_rfl])
  refine ⟨⟨B, W, C, Z i, Z (i + 1), hB, hnZ i, hC0, ?_, ?_⟩, (fun x => (hW x).mpr),
    ?_, hCwidth.trans (small _ ha), hz⟩
  · rw [hC, add_mul]
    simpa using hn.card_pos
  · intro z c w
    apply (hZ _ _).mpr
    have hc : WidthLE (c : R) (A * m) := by
      obtain ⟨n, hn', hn⟩ := Finset.mem_image.mp c.2
      rw [← hn]
      apply WidthLE.natCast
      refine le_trans ?_ ((log_le_iff_le_exp hCpos).mp hCwidth)
      rw [hC]
      exact_mod_cast (Finset.mem_Ioc.mp hn').2
    apply ((hZ i z).mp z.2).add_of_le (hc.mul ((hW w).mp w.2))
    simp only [s, exp_add]
    rw [exp_log (by positivity), exp_log (by positivity)]
    push_cast
    exact le_of_eq (by ring)
  · intro z hz
    exact ((hZ i z).mp hz).mono (swidth i hi.le)

open NumberField

/-- For all large `m` there are boxes

* serving the **whole** output width window,
* with catalyst injective after reduction to the auxiliary prime field,
* with log cost of the shared interpolation index at most `ε` per copy,
* with the needed enlargement costing at most `ε` in log volume.

In particular there is no dependence of the threshold on labels,
number of lanes, prime or sensors. -/
public theorem exists_box (K : Type*) [Field K] [NumberField K]
    (H : ℝ) (hH : 0 ≤ H) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∃ b : Box (𝓞 K),
      (∀ x : 𝓞 K, WidthLE x (H * m) → x ∈ b.W) ∧
      (∀ (p : ℕ), 0 < p → (m : ℝ) ^ 2 ≤ log p →
        ∀ φ : 𝓞 K →+* ZMod p, Function.Injective (fun z : b.Z => φ z)) ∧
      log b.C.card ≤ b.B * ε ∧ log b.Z'.card ≤ log b.Z.card + ε := by
  obtain ⟨C, _, hC⟩ := exists_box_aux (R := 𝓞 K) (by
    refine ⟨Module.finrank ℚ K, by positivity, ?_⟩
    intro h hh
    have hf : Set.Finite {x : 𝓞 K | WidthLE x h} := by
      exact Set.finite_coe_iff.mp (inferInstanceAs (Finite (WidthBox K h)))
    refine ⟨hf.toFinset, by simp, ?_⟩
    let := hf.fintype
    rw [Set.Finite.card_toFinset, ← Nat.card_eq_fintype_card]
    refine (log_card_widthBox_le K hh).trans ?_
    gcongr
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]) H hH ε hε
  filter_upwards [hC, tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (Module.finrank ℚ K * (C + 1))), eventually_ge_atTop 1]
    with m hb hm h1
  obtain ⟨b, hW, hZ, h⟩ := hb
  refine ⟨b, hW, ?_, h⟩
  intro p hp hpm φ x y hxy
  refine Subtype.ext ((hZ x x.2).eq_of_map_eq (hZ y y.2) hp (lt_of_lt_of_le ?_ hpm) φ hxy)
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast h1
  have hlog : log 2 ≤ (m : ℝ) := by
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  nlinarith

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
end

end

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Cap

/-!
# Capping a mask with another clause

This adds the third clause for the independent signal (catalyst).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Mask

variable (M : Mask) (a : Pair) (ha : M.profile 0 < a.b)

/-- Include the affine clause `a`. -/
def cap (ha : M.profile 0 < a.b) : Mask where
  Y := Option M.Y
  I := M.I
  J y := y.elim Empty M.J
  finiteJ
    | none => inferInstanceAs (Finite Empty)
    | some y => M.finiteJ y
  row y := y.elim a M.row
  head := M.head
  side
    | none => Empty.elim
    | some y => M.side y
  head_lt i
    | none => by
        have h : (M.head i).b ≤ M.profile 0 := by simpa using M.head_le i 0
        exact h.trans_lt ha
    | some y => M.head_lt i y
  side_lt
    | none => fun j => Empty.elim j
    | some y => M.side_lt y

theorem sideProfile_cap_none :
    (M.cap a ha).sideProfile none = a.pl := by
  refine le_antisymm ?_ ((M.cap a ha).row_le none)
  have : Finite ((M.cap a ha).J none) := inferInstanceAs (Finite Empty)
  apply finSup_le
  rintro (_ | j)
  · exact le_rfl
  · exact Empty.elim j

theorem profile_cap : (M.cap a ha).profile = M.profile ⊓ a.pl := by
  apply eq_of_forall_le_iff
  intro f
  simp only [profile, le_finInf_iff, Option.forall, clause_none, clause_some, le_inf_iff]
  change (f ≤ M.headProfile ∧ ∀ _y : Option M.Y, _) ↔ _
  rw [Option.forall, sideProfile_cap_none, @and_comm (f ≤ a.pl), ← and_assoc]
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Mask
end
end

end

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Tent

/-!
# Reading a capped tent on an independent label

Given a small sensor on `w`, the shared index `c` available over its
sites by convexity of taps, and a copy of `z + c*w` at the cap site,
we obtain a read of `z` with the capped profile. We multiply by `c`
facetwise, **not** invoking any multiplicative closure assumption
on reads.
-/

open OAI.NumberTheory.Transcendence.Tensor
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R L X : Type} [CommRing R] {T : Bose R L X}

private lemma axis_taps {w : Signal R L X} {C a : ℝ}
    (hn : T.Taps w ⟨-C • axis, 0⟩) (hp : T.Taps w ⟨C • axis, 0⟩)
    (ha : |a| ≤ C) : T.Taps w ⟨a • axis, 0⟩ := by
  have : Convex ℝ {x : ℝ | T.Taps w ⟨x • axis, 0⟩} := by
    intro x hx y hy u v hu hv h
    change T.Taps w _
    convert Bose.Taps.convex hx hy hu hv h using 1
    apply Pair.ext <;> simp [add_smul, mul_smul]
  exact this.ordConnected.out hn hp (abs_le.mp ha)

private lemma mask_mul {M : Mask} {j : M.Y → X} {w c : Signal R L X}
    (h : M.Applied T j w)
    (hhead : ∀ i, T.Taps c ⟨(M.head i).site, 0⟩)
    (hside : ∀ y i, T.Taps c ⟨(M.sideFacet y i).site, 0⟩) :
    T.Read (c * w) M.profile := by
  have aux {x : Signal R L X} {a : Pair}
      (hx : T.Taps x a) (hc : T.Taps c ⟨a.site, 0⟩) :
      T.Read (c * x) a.pl := by
    exact .tap (by simpa using hc.mul (b := a.b) hx)
  have mul_share (k : Option M.Y) : T.Read (c * M.share j w k) (M.clause k) := by
    cases k with
    | none => exact .finSup fun i => aux (h.head i) (hhead i)
    | some y => exact .finSup fun i => aux (h.sideFacet y i) (hside y i)
  rw [← M.sum_share j w, Finset.mul_sum]
  exact .sum fun k _ => (mul_share k).mono (finInf_le M.clause k)

namespace Activation.Tent

/-- The catalyst mask: cap the tent with one affine clause. -/
@[expose] public def catalyst (u : Tent) (s : Plane) : Mask :=
  u.mask.cap ⟨s, 0⟩ u.mask_neg

public lemma catalyst_neg (u : Tent) (s : Plane) :
    (u.catalyst s).profile 0 < 0 := by
  rw [catalyst, Mask.profile_cap]
  exact lt_of_le_of_lt (inf_le_left (α := ℝ)) u.mask_neg

public lemma Small.read_catalyst {u : Tent} {C : ℝ} (hu : u.Small C)
    {s : Plane} {j : u.mask.Y → X} {w : L → R}
    (h : u.mask.Applied T j (Signal.C w))
    (c : L → R) {z : L → R}
    (hn : T.label.Has (-C • axis) c)
    (hp : T.label.Has (C • axis) c)
    (hs : T.label.Has s (z + c * w)) :
    T.Read (Signal.C z) (u.catalyst s).profile := by
  have tap {a : ℝ} (ha : |a| ≤ C) : T.Taps (Signal.C c) ⟨a • axis, 0⟩ :=
    axis_taps (.has hn.center) (.has hp.center) ha
  have hm : T.Read (Signal.C (c * w)) u.mask.profile := by
    rw [map_mul]
    refine mask_mul h (fun i => tap (hu.2.1 i)) ?_
    rintro y (_ | i)
    · exact tap hu.1
    · exact tap (hu.2.2 i)
  have hh := (Bose.Read.tap (.has hs.center)).sub hm
  rw [← map_sub, add_sub_cancel_right] at hh
  rwa [catalyst, Mask.profile_cap, inf_comm]

end Activation.Tent
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

end

/-!
# Shared-index amplification estimate

Work at finite scale. For the desired copy, combine each original system
with a catalyst, then take powers. These are the target labels. The source
labels also have an auxiliary interpolation index (one across the whole
power).

* Source classical information: add copies of the interpolation index
  at the desired site and extremes of the small range, and copy the
  masked output vector (the values `z' = z + c*w`) at the desired site.
* Source masks: then supply the catalyst masks too at no extra cost.
* Decode the target information via interpolation.
* Apply additivity.
-/

open OAI.NumberTheory.Transcendence.Tensor Real
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction

variable {R K L : Type} [CommRing R] [Field K]

/-- A single proposed copy: the system, box data and signal,
site to copy to, bound on relevant sensor sites. -/
public structure Lane (R L : Type) [CommRing R] where
  S : Sensors R L
  b : Box R
  w : L → b.W
  s : Plane
  d : ℝ

namespace Lane

variable (r : Lane R L)

variable (P : Pricing R K) (t : ℝ)

@[expose] public section

/-- Sensors relevant for recovering the copy, used to define the catalyst. -/
abbrev Relevant :=
  {i : r.S.I // r.S.z i = (fun l => (r.w l : R)) ∧ (r.S.tent i).Small r.d}

def catalyst (i : r.Relevant) := (r.S.tent i).catalyst r.s

theorem catalyst_neg (i : r.Relevant) : (r.catalyst i).profile 0 < 0 :=
  (r.S.tent i).catalyst_neg r.s

/-- Price of the independent catalyst system. -/
def catalystPrice :=
  P.maskPrice t ⊥ r.catalyst (fun _ (z : r.b.Z) => (z : R))

end

/-! ### Labels -/

private abbrev Target := Fin r.b.B → L × r.b.Z
private abbrev Source := r.Target × r.b.C

private def out (l : r.Target) (i : Fin r.b.B) := r.w (l i).1

private def lines (l : r.Source) (i : Fin r.b.B) :=
  r.b.line (l.1 i).2 l.2 (r.out l.1 i)

variable (V : View Plane L)

private def base : View Plane r.Target := (V.prod ⊥).pow r.b.B

private def src : View Plane r.Source :=
  (r.base V).comap Prod.fst ⊔
    View.copy (-r.d • axis) Prod.snd ⊔
    View.copy (r.d • axis) Prod.snd ⊔
    View.copy r.s Prod.snd ⊔
    View.copy r.s r.lines

private lemma tgt :
    r.base V ⊔ View.copy r.s r.out =
      ((V ⊔ View.copy r.s r.w).prod ⊥).pow r.b.B := by
  ext
  simp [base, out, funext_iff, forall_and]
  intro
  exact forall_comm

private lemma src_has :
    (r.base V).comap Prod.fst ≤ r.src V ∧
    (r.src V).Has (-r.d • axis) Prod.snd ∧
    (r.src V).Has (r.d • axis) Prod.snd ∧
    (r.src V).Has r.s Prod.snd ∧
    (r.src V).Has r.s r.lines := by
  simp only [← View.copy_le_iff, ← sup_le_iff, ← sup_assoc]
  exact le_rfl

/-! ### Masks and prices at the stages of the construction -/

/-- Amplified masks and signals: original sensors on the label component.
Also used on source via projection. -/
private def original : Fin r.b.B × r.S.I → Mask :=
  fun i => r.S.masks i.2

private def originalSignal : Fin r.b.B × r.S.I → r.Target → R :=
  fun i l => r.S.z i.2 (l i.1).1

private lemma original_neg (i) : (r.original i).profile 0 < 0 := r.S.neg _

/-- Augment by catalyst masks on `Z`. -/
private def combined : Fin r.b.B × (r.S.I ⊕ r.Relevant) → Mask :=
  fun i => Sum.elim r.S.masks r.catalyst i.2

private def combinedSignal : Fin r.b.B × (r.S.I ⊕ r.Relevant) → r.Target → R :=
  fun i l => Sum.elim
    (fun j => r.S.z j ∘ Prod.fst)
    (fun _ (p : L × r.b.Z) => (p.2 : R)) i.2 (l i.1)

private lemma combined_neg (i) : (r.combined i).profile 0 < 0 := by
  rcases i with ⟨_, i|i⟩
  · exact r.S.neg i
  · exact r.catalyst_neg i

variable [Finite L]

private def rawPrice (U : View Plane r.Source) :=
  P.maskPrice t U r.original (fun i => r.originalSignal i ∘ Prod.fst)

private def fullPrice :=
  P.maskPrice t (r.src V) r.combined (fun i => r.combinedSignal i ∘ Prod.fst)

private def finalPrice :=
  P.maskPrice t (r.base V ⊔ View.copy r.s r.out) r.combined r.combinedSignal

variable [Mask.Law] [Nonempty L]
    (hp : ∀ x, P.v x ≤ 1) (hi : Function.Injective P.map)
    {t} (ht : 0 < t)

include ht

private lemma rawPrice_base :
    r.rawPrice P t ((r.base V).comap Prod.fst) = r.b.B * r.S.price V P t := by
  rw [rawPrice, P.maskPrice_fst ht _ r.original_neg, base]
  have h := P.maskPrice_pow ht (V.prod (⊥ : View Plane r.b.Z)) r.S.neg
    (fun i => r.S.z i ∘ Prod.fst) r.b.B
  rw [P.maskPrice_prod_labels ht V _ r.S.neg, Price.center_bot, add_zero] at h
  exact h

private lemma finalPrice_eq :
    r.finalPrice P t V =
      r.b.B * (r.S.price (V ⊔ View.copy r.s r.w) P t + r.catalystPrice P t) := by
  rw [finalPrice, tgt, Sensors.price, catalystPrice,
    ← P.maskPrice_prod ht _ _ r.S.neg _ r.catalyst_neg]
  exact P.maskPrice_pow ht _ (M := Sum.elim r.S.masks r.catalyst)
    (Sum.rec r.S.neg r.catalyst_neg) _ _

include hp in
private lemma rawPrice_src :
    r.rawPrice P t (r.src V) ≤ r.b.B * r.S.price V P t +
      (2 * |r.d| + ‖r.s‖) * log r.b.C.card + r.b.B * (‖r.s‖ * log r.b.Z'.card) := by
  -- Four copy-cost bounds.
  have step {J : Type} [Finite J] {U : View Plane r.Source} {p : Plane} {g : r.Source → J}
      (a : ℝ) (h : r.rawPrice P t U ≤ a) :
      r.rawPrice P t (U ⊔ View.copy p g) ≤ a + ‖p‖ * log (Nat.card J) :=
    (P.maskPrice_copy hp ht U r.original_neg _ p g).trans (add_le_add_left h _)
  rw [src]
  refine le_trans (step _ (step _ (step _ (step _ (r.rawPrice_base P V ht).le)))) ?_
  simp [norm_smul, log_pow]
  exact le_of_eq (by ring)

include hp hi in
private lemma interpolate :
    r.finalPrice P t V ≤ r.fullPrice P t V := by
  classical
  -- Translate the interpolation identity to the coefficient field.
  obtain ⟨D, hD⟩ := exists_decoder (I := Fin r.b.B)
    (f := fun w : r.b.W => P.map w) (hi.comp Subtype.val_injective)
    (s := fun c : r.b.C => P.map c) (hi.comp Subtype.val_injective)
    (fun c h => r.b.zero_notMem_C (by
      have hc : (c : R) = 0 := hi (h.trans (map_zero _).symm)
      rw [← hc]; exact c.2))
    (by simpa using r.b.card)
  obtain ⟨h, _, _, hc, hl⟩ := r.src_has V
  refine P.maskPrice_decode hp ht _ r.combined_neg _ _ _ _ h (fun _ => 1)
    (fun l => D l.2 (fun i => P.map (r.lines l i))) ?_ ?_
  · intro _ _ k
    simp only [hc k, hl k]
  · intro l j
    have hj := hD (r.out l) (fun i => P.map (l i).2) j
    split_ifs at hj ⊢ <;> simpa [lines, Box.line] using hj

omit [Finite L] [Nonempty L] [Mask.Law] ht in
private lemma combined_read (i) :
    ((r.src V).maskBose r.original
      (fun j => r.originalSignal j ∘ Prod.fst)).Read
      (Signal.C (r.combinedSignal i ∘ Prod.fst)) (r.combined i).profile := by
  have h := (r.src V).applied_maskBose r.original
    (fun j => r.originalSignal j ∘ Prod.fst)
  rcases i with ⟨k, i|i⟩
  · exact (h (k, i)).read
  · obtain ⟨_, hn, hp, _, hl⟩ := r.src_has V
    refine i.2.2.read_catalyst (s := r.s) (h (k, i)) (fun l => (l.2 : R))
      (z := fun l => (l.1 k).2) (hn.comp _) (hp.comp _) ?_
    intro x y h
    have hh := congrArg (fun a => ((a k : r.b.Z') : R)) (hl h)
    simpa [originalSignal, i.2.1, lines, out, Box.line] using hh

private lemma full_le :
    r.fullPrice P t V ≤ r.rawPrice P t (r.src V) :=
  P.maskPrice_le_of_read ht _ r.combined_neg _ r.original_neg _ (r.combined_read V)

include hp hi

/-- Amplification inequality. One catalyst per copy; the cost for
the interpolation index is incurred only once. -/
public lemma amplify :
    r.b.B * (r.S.price (V ⊔ View.copy r.s r.w) P t + r.catalystPrice P t) ≤
      r.b.B * r.S.price V P t + (2 * |r.d| + ‖r.s‖) * log r.b.C.card +
      r.b.B * (‖r.s‖ * log r.b.Z'.card) := by
  rw [← r.finalPrice_eq P V ht]
  exact (r.interpolate P V hp hi ht).trans
    ((r.full_le P V ht).trans (r.rawPrice_src P V hp ht))

end Lane
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
