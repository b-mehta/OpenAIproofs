module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Defs
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.TapPL
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Path
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Read
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Approx
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Batch
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Holds
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Holds

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Reach

/-!
# Approximate reach in Bose worlds

Starting point for the realization of radial probe depth.

We want to reason with arbitrary bounds `f` on depth without requiring
them piecewise linear, nonnegative, or even continuous. At realization
time we want an actual read at the positive part of such a bound, to
within some epsilon. The PL witness itself will not be fixed in advance,
so we phrase this locally, for a single Bose world.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

open OAI.NumberTheory.Transcendence.Tensor

variable {R E I J : Type} [CommRing R]

/-- The bound `f`, and also 0, can be reached to within `ε` in `W`.
The zero signal is automatically readable at all PL targets, so in this
case we don't require even a PL profile high enough. -/
def Reach (W : Bose R E I) (x : Signal R E I) (f : Plane → ℝ) (ε : ℝ) : Prop :=
  x = 0 ∨ ∃ v : PL, W.Read x v ∧ ∀ P, max (f P) 0 ≤ v P + ε

namespace Reach

variable {W : Bose R E I} {x y : Signal R E I} {f g : Plane → ℝ} {ε δ : ℝ}

theorem zero : Reach W 0 f ε := .inl rfl

theorem rename (hx : Reach W x f ε)
    {V : Bose R E J} {e : I → J} (h : W.Embeds V e) :
    Reach V (Signal.rename e x) f ε := by
  rcases hx with rfl | ⟨v, hr, hv⟩
  · rw [map_zero]; exact zero
  · exact .inr ⟨v, h.read hr, hv⟩

theorem relax (hx : Reach W x f ε) (h : ε ≤ δ) : Reach W x f δ := by
  rcases hx with rfl | ⟨v, hr, hv⟩
  · exact zero
  · exact .inr ⟨v, hr, fun P ↦ (hv P).trans (add_le_add_right h _)⟩

theorem lower (hx : Reach W x f ε) (h : ∀ P, g P ≤ max (f P) 0) : Reach W x g ε := by
  rcases hx with rfl | ⟨v, hr, hv⟩
  · exact zero
  · exact .inr ⟨v, hr, fun P ↦ (max_le (h P) (le_max_right _ _)).trans (hv P)⟩

theorem sup (hf : Reach W x f ε) (hg : Reach W x g ε) :
    Reach W x (f ⊔ g) ε := by
  rcases hf with rfl | ⟨v, hr, hv⟩
  · exact zero
  rcases hg with rfl | ⟨u, hs, hu⟩
  · exact zero
  refine .inr ⟨_, hr.sup hs, fun P ↦ ?_⟩
  rw [PL.sup_apply, ← max_add_add_right]
  exact max_le
    (max_le_max ((le_max_left _ _).trans (hv P)) ((le_max_left _ _).trans (hu P)))
    (le_max_of_le_left ((le_max_right _ _).trans (hv P)))

theorem smul (hx : Reach W x f ε) (c : R) : Reach W (c • x) f ε := by
  rcases hx with rfl | ⟨v, hr, hv⟩
  · rw [smul_zero]; exact zero
  · exact .inr ⟨v, hr.smul c, hv⟩

theorem add_same (hx : Reach W x f ε) (hy : Reach W y f ε) :
    Reach W (x + y) f ε := by
  rcases hx with rfl | ⟨v, hr, hv⟩
  · rwa [zero_add]
  rcases hy with rfl | ⟨u, hs, hu⟩
  · rw [add_zero]
    exact .inr ⟨v, hr, hv⟩
  refine .inr ⟨_, hr.add hs, fun P ↦ ?_⟩
  rw [PL.inf_apply, ← min_add_add_right]
  exact le_min (hv P) (hu P)

theorem sum {α : Type*} [Fintype α] {z : α → Signal R E I}
    (h : ∀ a, Reach W (z a) f ε) : Reach W (∑ a, z a) f ε :=
  Finset.sum_induction _ (fun x ↦ Reach W x f ε)
    (fun _ _ ↦ add_same) zero (fun a _ ↦ h a)

/-- For genuine signals we can use any read, as central access
takes care of nonnegativity. -/
theorem genuine {z : E → R} {v : PL} (hr : W.Read (Signal.C z) v)
    (hε : 0 ≤ ε) (hf : ∀ P, f P ≤ v P + ε) :
    Reach W (Signal.C z) f ε := by
  have h₀ : W.Read (Signal.C z) 0 := by
    rw [← Pair.pl_zero]; exact .tap (.center z)
  refine .inr ⟨_, hr.sup h₀, fun P ↦ ?_⟩
  rw [PL.sup_apply, PL.zero_apply, ← max_add_add_right]
  exact max_le_max (hf P) (by simpa)

/-- Given any PL cap `u`, obtain a read covering `f` to within ε,
up to that cap. (Useful because the signal could be zero and `f`
even greater than any PL function somewhere.) -/
theorem read (hx : Reach W x f ε) (u : PL) :
    ∃ v : PL, W.Read x v ∧ ∀ P, min (f P) (u P) ≤ v P + ε := by
  rcases hx with rfl | ⟨v, hr, hv⟩
  · refine ⟨u - PL.const ε, .zero _, fun P ↦ ?_⟩
    simp
  · exact ⟨v, hr, fun P ↦
      ((min_le_left _ _).trans (le_max_left _ _)).trans (hv P)⟩

theorem frob (hx : Reach W x f ε) (q j : ℕ) [Fact q.Prime] [CharP R q] :
    Reach W (x ^ q ^ j) (fun P ↦ (q : ℝ) ^ j * f (((q : ℝ) ^ j)⁻¹ • P))
      ((q : ℝ) ^ j * ε) := by
  have hq := (Fact.out : q.Prime).pos
  have h : 0 ≤ (q : ℝ) ^ j := by positivity
  rcases hx with rfl | ⟨v, hr, hv⟩
  · rw [zero_pow (by positivity)]; exact zero
  · refine .inr ⟨_, hr.frob q j, fun P ↦ ?_⟩
    rw [PL.rescale_apply, div_inv_eq_mul, mul_comm (v _), ← mul_add]
    simpa only [mul_max_of_nonneg _ _ h, mul_zero] using
      mul_le_mul_of_nonneg_left (hv (((q : ℝ) ^ j)⁻¹ • P)) h

end Reach

/-! ## Multiplication within a world

For this, we require actual taps as opposed to mere reads. We'll use
masks to decompose general reachable signals into such terms.
-/

/-- Reach via taps rather than just reads. -/
def TapReach (W : Bose R E I) (x : Signal R E I) (f : Plane → ℝ) (ε : ℝ) : Prop :=
  ∃ v : PL, W.Tapped x v ∧ ∀ P, max (f P) 0 ≤ v P + ε

namespace TapReach

variable {W : Bose R E I} {x y : Signal R E I} {f g : Plane → ℝ} {ε δ : ℝ}

theorem reach (hx : TapReach W x f ε) : Reach W x f ε := by
  obtain ⟨v, hr, hv⟩ := hx
  exact .inr ⟨v, hr.read, hv⟩

theorem rename (hx : TapReach W x f ε)
    {V : Bose R E J} {e : I → J} (h : W.Embeds V e) :
    TapReach V (Signal.rename e x) f ε := by
  obtain ⟨v, hr, hv⟩ := hx
  exact ⟨v, h.tapped hr, hv⟩

theorem mul (hx : TapReach W x f ε) (hy : TapReach W y g δ) {k : Plane → ℝ}
    (hk : ∀ P Q, k (P + Q) ≤ f P + g Q) :
    TapReach W (x * y) k (ε + δ) := by
  obtain ⟨v, hr, hv⟩ := hx
  obtain ⟨u, hs, hu⟩ := hy
  have h (P Q) : max (k (P + Q)) 0 ≤ v P + u Q + (ε + δ) := by
    rw [add_add_add_comm]
    exact le_trans (max_le
      ((hk P Q).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      (add_nonneg (le_max_right _ _) (le_max_right _ _))) (add_le_add (hv P) (hu Q))
  have hc : v.FiniteConv u := ⟨-(ε + δ), fun P ↦
    neg_le_iff_add_nonneg.mpr ((le_max_right _ _).trans (h P (-P)))⟩
  refine ⟨_, hr.mul hs hc, fun R ↦ ?_⟩
  obtain ⟨P, Q, rfl, e⟩ := hc.attain R
  rw [e]
  exact h P Q

end TapReach
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
end

end

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Future

/-!
# Free extensions of Bose worlds

A future extension of a Bose world adds masks at zero cost (path budget).
We work over all Bose systems as worlds; the connection to cost will
only be needed at the end, for finite-row worlds. To realize splits
and products of reaches we may need to pass to such extensions.
-/

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

variable {R E I J K : Type} [CommRing R]
variable {W : Bose R E I} {V : Bose R E J} {U : Bose R E K}

/-- `V` is a zero-budget path extension of `W` via `e`. -/
public abbrev Future (W : Bose R E I) (V : Bose R E J) (e : I → J) : Prop :=
  W.Path V e 0

namespace Future

public theorem refl (W : Bose R E I) : Future W W id := Bose.Path.refl W le_rfl

public theorem trans {e : I → J} {d : J → K}
    (h : Future W V e) (g : Future V U d) : Future W U (d ∘ e) := by
  simpa only [add_zero] using Bose.Path.trans h g

/-- A mask with strictly subordinate profile is free. -/
private theorem mask {x : Signal R E I} {v : PL} (hr : W.Read x v) (m : Mask)
    (hm : ∀ P, m.profile P < v P) : Future W (W.mask m x) Sum.inl := by
  have hz (P) : (m.profile P - v P)⁺ = 0 := posPart_eq_zero.mpr (sub_nonpos.mpr (hm P).le)
  exact Bose.Path.mask m hr (hm 0) fun t _ ↦ by simp [hz]

end Future

namespace Reach

variable {x y : Signal R E I} {f g : Plane → ℝ} {ε δ : ℝ}

/-- Decompose into a finite sum of tap-reachable signals. Each piece also
gets the bonus of *one* of the given penalties. The family of penalties may
be chosen arbitrarily as long as one penalty at each point is nonpositive. -/
private theorem decompose (hx : Reach W x f ε) (h : ε < δ)
    {α : Type} [Finite α] [Nonempty α] (p : α → PL) (hp : ∀ P, ∃ i, p i P ≤ 0) :
    ∃ (J : Type) (V : Bose R E J) (e : I → J), Future W V e ∧
      ∃ β : Type, ∃ _ : Fintype β, ∃ z : β → Signal R E J,
        (∑ b, z b) = Signal.rename e x ∧
        ∀ b, ∃ i, TapReach V (z b) (fun P ↦ f P + p i P) δ := by
  rcases hx with rfl | ⟨v, hr, hv⟩
  · exact ⟨_, W, id, .refl W, Empty, inferInstance, Empty.elim, by simp, by simp⟩
  -- Mask with one group of clauses per penalty.
  obtain ⟨m, group, hlo, hhi⟩ := Mask.exists_approx (fun i ↦ v + (p i ⊔ 0)) (sub_pos.mpr h)
  have hm (P) : m.profile P < v P := by
    obtain ⟨i, hi⟩ := hp P
    simpa [hi] using hhi i P
  refine ⟨_, W.mask m x, _, .mask hr m hm, _, inferInstance, m.share Sum.inr _,
    m.sum_share .., fun b ↦ ⟨group b, m.clause b, ?_, fun P ↦ ?_⟩⟩
  · exact (W.applied_mask m x).tappedShare b
  · calc
      _ ≤ max (f P) 0 + max (p (group b) P) 0 :=
        max_le (add_le_add (le_max_left ..) (le_max_left ..))
          (add_nonneg (le_max_right ..) (le_max_right ..))
      _ ≤ _ := by
        have hb := hlo b P
        rw [PL.add_apply, PL.sup_apply, PL.zero_apply] at hb
        linarith only [hv P, hb]

/-- Split a signal along two penalties. -/
public theorem split (hx : Reach W x f ε) (h : ε < δ)
    (p q : PL) (hp : ∀ P, min (p P) (q P) ≤ 0) :
    ∃ (J : Type) (V : Bose R E J) (e : I → J), Future W V e ∧
      ∃ y, Reach V y (fun P ↦ f P + p P) δ ∧
        Reach V (Signal.rename e x - y) (fun P ↦ f P + q P) δ := by
  let r : Bool → PL := fun b ↦ if b then p else q
  have hr (P) : ∃ i, r i P ≤ 0 := (min_le_iff.mp (hp P)).elim
    (fun h ↦ ⟨true, h⟩) (fun h ↦ ⟨false, h⟩)
  obtain ⟨J, V, e, he, β, _, z, hsum, hz⟩ := hx.decompose h r hr
  choose i hi using hz
  refine ⟨_, V, e, he, ∑ b, if i b then z b else 0, sum fun b ↦ ?_, ?_⟩
  · cases hb : i b
    · exact zero
    · exact (hb ▸ hi b).reach
  rw [← hsum, ← Finset.sum_sub_distrib]
  refine sum fun b ↦ ?_
  cases hb : i b
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
    exact (hb ▸ hi b).reach
  · simpa only [↓reduceIte, sub_self] using zero

/-- Multiplication of reaches. Decompose each factor to multiply
pairs of taps instead of multiplying reads directly. -/
public theorem mul (hx : Reach W x f ε) (hy : Reach W y g ε)
    (h : ε < δ / 2) {k : Plane → ℝ}
    (hk : ∀ P Q, k (P + Q) ≤ f P + g Q) :
    ∃ (J : Type) (V : Bose R E J) (e : I → J), Future W V e ∧
      Reach V (Signal.rename e (x * y)) k δ := by
  have hp : ∀ P, ∃ _ : Unit, (0 : PL) P ≤ 0 := fun _ ↦ ⟨(), le_rfl⟩
  obtain ⟨J, V, e, he, β, _, a, ea, ha⟩ := hx.decompose h (fun _ ↦ 0) hp
  obtain ⟨K, U, d, hd, γ, _, b, eb, hb⟩ :=
    (hy.rename he.embeds).decompose h (fun _ ↦ 0) hp
  simp only [exists_const, PL.zero_apply, add_zero] at ha hb
  refine ⟨_, U, _, he.trans hd, ?_⟩
  rw [map_mul, ← Signal.rename_rename, ← ea, map_sum,
      ← Signal.rename_rename, ← eb, Finset.sum_mul]
  apply sum
  intro i
  rw [Finset.mul_sum]
  refine sum fun j ↦ ?_
  simpa only [add_halves] using (((ha i).rename hd.embeds).mul (hb j) hk).reach

end Reach
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

end

/-!
# Forced bounds

Depth semantics on genuine signals. This is what we'll use for cost.

Before building the full depth algebra, we also show that any finitely
many forced bounds can be split, starting in any sufficiently precise world.
The algebra-valued semantics will use indeterminates for all possible
such splits.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

variable {q : ℕ} {E I J : Type}

/-- World based on (the centered) `T` and equipped with reach for
all requests in `X`, to within `ε`. -/
structure Based (T : View Plane E) (X : Batch q E)
    (W : Bose (ZMod q) E I) (ε : ℝ) : Prop where
  label : T.center ≤ W.label.center
  reach : ∀ z ∈ X, Reach W (Signal.C z.1) z.2 ε

/-- The bound `f` is forced on the signal `x`: whenever all the probes
are realized to a sufficiently good precision, we can pass to a future
extension reaching `f` to a given precision. -/
def Forced (T : View Plane E) (X : Batch q E) (x : E → ZMod q) (f : Plane → ℝ) : Prop :=
  ∀ δ > 0, ∃ ε > 0,
    ∀ {I : Type} (W : Bose (ZMod q) E I), Based T X W ε →
      ∃ (J : Type) (V : Bose (ZMod q) E J) (e : I → J),
        Future W V e ∧ Reach V (Signal.C x) f δ

variable {T : View Plane E} {X : Batch q E} {ε δ : ℝ}
  {W : Bose (ZMod q) E I} {V : Bose (ZMod q) E J}
  {x : E → ZMod q}

theorem Based.relax (h : Based T X W ε) (hle : ε ≤ δ) : Based T X W δ :=
  ⟨h.label, fun z hz ↦ (h.reach z hz).relax hle⟩

theorem Based.future (h : Based T X W ε) {e : I → J} (he : Future W V e) :
    Based T X V ε := by
  refine ⟨h.label.trans he.embeds.label, fun z hz ↦ ?_⟩
  simpa only [Signal.rename_C] using (h.reach z hz).rename he.embeds

theorem Forced.mono {f : Plane → ℝ} (h : Forced T X x f)
    {Y} (hXY : X ⊆ Y) : Forced T Y x f := by
  intro δ hδ
  obtain ⟨ε, hε, hf⟩ := h δ hδ
  exact ⟨ε, hε, fun W hW ↦ hf W ⟨hW.label, fun z hz ↦ hW.reach z (hXY hz)⟩⟩

theorem Forced.request {f : PL} (h : (x, f) ∈ X) : Forced T X x f :=
  fun δ hδ ↦ ⟨δ, hδ, fun W hW ↦ ⟨_, W, _, .refl _, hW.reach _ h⟩⟩

theorem Forced.holds [Finite E] {s : Plane} (h : T.center.Holds s x) :
    Forced T X x (fun P ↦ ⟪s, P⟫) := by
  intro δ hδ
  refine ⟨δ, hδ, fun W hW ↦ ⟨_, W, _, .refl _, ?_⟩⟩
  refine .genuine (.tap (.holds (h.mono hW.label))) hδ.le ?_
  simpa using hδ.le

theorem Forced.bottom [Finite E] (T : View Plane E) (X : Batch q E) (x : E → ZMod q) :
    Forced T X x 0 := by
  change Forced T X x (fun _ ↦ 0)
  simpa using (holds (X := X) (T.holds_zero x))

/-- A task of splitting a genuine signal on the strength of a
forced bound, with additional penalties `left`, `right`. -/
structure Slot (T : View Plane E) (X : Batch q E) where
  x : E → ZMod q
  f : Plane → ℝ
  forced : Forced T X x f
  left : PL
  right : PL
  disj : ∀ P, min (left P) (right P) ≤ 0

/-- A slot filled: `y` is a valid left half of a split of `s.x`. -/
def Slot.Filled (s : Slot T X) (W : Bose (ZMod q) E I)
    (y : Signal (ZMod q) E I) (ε : ℝ) : Prop :=
  Reach W y (fun P ↦ s.f P + s.left P) ε ∧
    Reach W (Signal.C s.x - y) (fun P ↦ s.f P + s.right P) ε

variable {s : Slot T X} {y : Signal (ZMod q) E I}

theorem Slot.Filled.relax (h : s.Filled W y ε) (hle : ε ≤ δ) : s.Filled W y δ :=
  ⟨h.1.relax hle, h.2.relax hle⟩

theorem Slot.Filled.rename (h : s.Filled W y ε) {e : I → J} (he : Future W V e) :
    s.Filled V (Signal.rename e y) ε := by
  refine ⟨h.1.rename he.embeds, ?_⟩
  simpa only [map_sub, Signal.rename_C] using h.2.rename he.embeds

/-- Realize any finite set of requested splits. -/
theorem fill_many (σ : Finset (Slot T X)) (hδ : 0 < δ) :
    ∃ ε > 0, ∀ {I : Type} (W : Bose (ZMod q) E I), Based T X W ε →
      ∃ (J : Type) (V : Bose (ZMod q) E J) (e : I → J),
        Future W V e ∧ ∀ s ∈ σ, ∃ y, s.Filled V y δ := by
  classical
  induction σ using Finset.induction_on with
  | empty =>
    exact ⟨δ, hδ, fun W _ ↦ ⟨_, W, _, .refl _, by simp⟩⟩
  | @insert s σ _ ih =>
    obtain ⟨ε, hε, hf⟩ := s.forced (δ / 2) (half_pos hδ)
    obtain ⟨η, hη, hall⟩ := ih
    refine ⟨min ε η, lt_min hε hη, ?_⟩
    intro I W hW
    -- Realize the forced bound first, then split.
    obtain ⟨J, V, e, he, hr⟩ := hf W (hW.relax (min_le_left ..))
    obtain ⟨K, U, d, hd, y, h₁, h₂⟩ := hr.split (half_lt_self hδ) s.left s.right s.disj
    rw [Signal.rename_C] at h₂
    have hy : s.Filled U y δ := ⟨h₁, h₂⟩
    -- Continue from this world to realize the rest.
    obtain ⟨L, Z, g, hg, hσ⟩ := hall U ((hW.future (he.trans hd)).relax (min_le_right ..))
    refine ⟨_, Z, _, (he.trans hd).trans hg, ?_⟩
    rw [Finset.forall_mem_insert]
    exact ⟨⟨_, hy.rename hg⟩, hσ⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
