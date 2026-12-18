module

public import OAI.NumberTheory.Beal.Cut
public import OAI.NumberTheory.Beal.JetBounds.Jet
public import OAI.NumberTheory.Beal.Angle
public import OAI.NumberTheory.Beal.Cone.Sector
public import OAI.NumberTheory.Beal.JetBounds.Frame
public import OAI.NumberTheory.Beal.JetBounds.FullRank
public import OAI.NumberTheory.Beal.JetBounds.Strip
public import OAI.NumberTheory.Beal.Jets.Prism
public import OAI.NumberTheory.Beal.ProbeCalculus.Definitions
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws
public import OAI.NumberTheory.Beal.ProbeCalculus.Series
public import OAI.NumberTheory.Transcendence.Tensor.Price
public import OAI.NumberTheory.Beal.Packet
public import OAI.NumberTheory.Beal.JetBounds.Lower
public import OAI.NumberTheory.Beal.ScaledModel.ProfileClosure
public import OAI.NumberTheory.Beal.Profile.Radial
public import OAI.NumberTheory.Beal.Profile.Rules
public import OAI.NumberTheory.Beal.Residue
public import OAI.NumberTheory.Beal.ScaledModel
public import OAI.NumberTheory.Beal.ScaledModel.ProfileRealization
public import OAI.NumberTheory.Beal.ScaledModel.Series
public import OAI.NumberTheory.Beal.SectorTap.Basic
public import OAI.NumberTheory.Beal.SectorTap.Definitions
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import OAI.NumberTheory.Transcendence.Arith.Place.FixedEmbedding
public import OAI.NumberTheory.Beal.NeutralSubstitution.Denominators

section
-- merged from OAI.NumberTheory.Beal.JetBounds.Gate

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K]

namespace ProbeCalculus.World

variable {c : Cut} {W : World L}

section
variable {X Y : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P Q : BProbe L c.J X} {F : BProbe L c.J Y}
variable {x x' : W.Val X}

/-- Supplied through a cut (focused with floor zero). -/
def Supplies (W : World L) (c : Cut) (P : BProbe L c.J X) (x : W.Val X) : Prop :=
  W.Has (P.raw.focus c.I 0) x

@[simp] theorem supplies_full {I : Sector} {P : BProbe L I X} :
    W.Supplies (.full I) P x ↔ W.Has P.raw x := by
  change W.Has (P.raw.focus I 0) x ↔ _
  rw [Probe.focus_self]

theorem Supplies.mono (hx : W.Supplies c P x) (h : Q ≤ P) : W.Supplies c Q x :=
  Has.mono hx (Probe.focus_mono c.le h)

theorem Supplies.congr (hx : W.Supplies c P x) (h : ∀ᶠ i in u, x i = x' i) :
    W.Supplies c P x' :=
  Has.congr hx h

theorem Supplies.add (hx : W.Supplies c P x) (hx' : W.Supplies c P x') :
    W.Supplies c P (x+x') :=
  Has.add hx hx'

theorem supplies_bot :
    W.Supplies c ⊥ x ↔ W.Has (Probe.tap 0 : Probe L c.I X) x := by
  rw [Supplies, raw_bot, Probe.focus_tap _ c.le]

theorem supplies_pull {f : ∀ i, X i →+ Y i} :
    W.Supplies c (F.pull f) x ↔ W.Supplies c ⊥ x ∧
      W.Supplies c F (fun i w => f i (x i w)) := by
  rw [supplies_bot, Supplies, raw_pull, ← Probe.pull_focus _ _ _ c.le,
    has_pull, Supplies]

theorem Supplies.image {f : ∀ i, X i →+ Y i} (hx : W.Supplies c (F.pull f) x) :
    W.Supplies c F (fun i w => f i (x i w)) :=
  (supplies_pull.mp hx).2

theorem supplies_sup : W.Supplies c (P ⊔ Q) x ↔ W.Supplies c P x ∧ W.Supplies c Q x := by
  simp only [Supplies, raw_sup, Probe.focus_sup _ _ _ c.le, has_sup]

theorem supplies_finset_sup {α : Type*} {S : Finset α} {p : α → BProbe L c.J X}
    (hx : W.Supplies c ⊥ x) :
    W.Supplies c (S.sup p) x ↔ ∀ i ∈ S, W.Supplies c (p i) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hx]
  | insert _ _ _ ih => rw [Finset.sup_insert, supplies_sup, ih, Finset.forall_mem_insert]

end

variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
variable {P : BProbe L c.J X} {x : W.Val X}

theorem Supplies.mul_const (hx : W.Supplies c P x) (h : P.Stable) (d : ∀ i, X i) :
    W.Supplies c P (fun i w => d i * x i w) :=
  (hx.mono (h d)).image

theorem supplies_bot_mul {I J : Sector} (hi : I ≤ c.I) (hj : J ≤ c.I)
    {y : W.Val X}
    (hx : W.Has (Probe.tap 0 : Probe L I X) x)
    (hy : W.Has (Probe.tap 0 : Probe L J X) y) :
    W.Supplies c ⊥ (x * y) :=
  supplies_bot.mpr (has_tap.mpr ⟨(hx.typed.mono hi).mul (hy.typed.mono hj),
    (has_tap.mp hx).2.mul (has_tap.mp hy).2⟩)

end ProbeCalculus.World

namespace Jets

namespace Frame

variable [NumberField K] {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) {s : Slot p K} {f g k : Strip b}
variable {I : Sector} {c : Cut} {a : Angle}

def etaVal (W : World L) (s : Slot p K) : W.Val T.X :=
  fun i _ => T.C.rep (P.eta s) i

variable {W : World L} {x y : W.Val T.X}

theorem supply_eta {A : BProbe L c.J T.X}
    (hx : W.Supplies c (T.C.star (P.eta s) A) x) :
    W.Supplies c A (T.etaVal W s * x) :=
  World.Supplies.image hx

theorem correct (hs : s.1 ≤ b.shifts) (hx : W.Has (T.jet I s 1 f).raw x) :
    ∃ x' e, W.Has (T.F I f).raw x' ∧ W.Has (Probe.tap 0 : Probe L I _) e ∧
      x = x' + T.etaVal W s * e := by
  rw [T.one_eq_ker I hs, Coeff.has_ker] at hx
  obtain ⟨e, h, hx⟩ := hx
  exact ⟨x - T.etaVal W s * e, e, hx, h, (sub_add_cancel ..).symm⟩

theorem gate_F (h : Strip.Gate a f g k)
    (hx : W.Has (T.F a.left f).raw x)
    (hy : W.Has (T.F a.right g).raw y) :
    W.Supplies (Angle.cut a) (T.F a.mid k) (x*y) :=
  T.gate a h hx hy

private theorem mul_expand {d x' y' e z : W.Val T.X}
    (hx : x = x' + d*e) (hy : y = y' + d*z) :
    x*y = x'*y' + d*(e*y + x'*z) := by rw [hx, hy]; ring

theorem gate_one (hs : s.1 ≤ b.shifts) (h : Strip.Gate a f g k)
    (hx : W.Has (T.jet a.left s 1 f).raw x)
    (hy : W.Has (T.jet a.right s 1 g).raw y) :
    W.Supplies (Angle.cut a) (T.jet a.mid s 1 k) (x*y) := by
  obtain ⟨x', e, hx', he, ex⟩ := T.correct hs hx
  obtain ⟨y', z, hy', hz, ey⟩ := T.correct hs hy
  rw [T.mul_expand ex ey]
  refine ((T.gate_F h hx' hy').mono (T.jet_le ..)).add (T.supply_eta ?_)
  rw [T.kill_one _ hs]
  exact (World.supplies_bot_mul (c := Angle.cut a) a.left_le a.right_le he
    (hy.mono (floor _))).add (World.supplies_bot_mul a.left_le a.right_le
      (hx'.mono (floor _)) hz)

theorem gate_two (hs : s.1 ≤ b.shifts)
    (hf : Strip.Gate a f ⊥ k) (hg : Strip.Gate a ⊥ g k)
    (hx : W.Has (T.jet a.left s 1 f).raw x)
    (hy : W.Has (T.jet a.right s 1 g).raw y) :
    W.Supplies (Angle.cut a) (T.jet a.mid s 2 k) (x*y) := by
  obtain ⟨x', e, hx', he, ex⟩ := T.correct hs hx
  obtain ⟨y', z, hy', hz, ey⟩ := T.correct hs hy
  rw [T.mul_expand ex ey]
  have yz : W.Has (T.F a.right ⊥).raw y' := by
    rw [F_bot]
    exact hy'.mono (floor _)
  refine ((T.gate_F hf hx' yz).mono (T.jet_le ..)).add (T.supply_eta ?_)
  rw [cancel]
  refine (T.gate_one hs hg (by rw [jet_bot]; exact he) hy).add
    ((T.gate_F hf hx' ?_).mono (T.jet_le ..))
  rw [F_bot]
  exact hz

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

open OAI.NumberTheory.Transcendence.Arith Profile

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame L.series P b} {x y : W.Val (fun _ => 𝓞 K)}

/-! ## Choosing the budget -/

theorem exists_budget (p : Nat.Primes) (E : ℝ) (s n : ℕ) :
    ∃ b : Budget p, E ≤ b.energy ∧ s ≤ b.shifts ∧ n ≤ b.n := by
  obtain ⟨d, hd⟩ := exists_nat_gt ((p.val:ℝ)^s * max E 1 / Real.log p.val)
  let m := p.val^d * d.factorial
  have hm : 0 < m := mul_pos (pow_pos p.prop.pos d) (Nat.factorial_pos d)
  let l := 4+n+d
  have hl : l ≤ m*l := Nat.le_mul_of_pos_left l hm
  rw [div_lt_iff₀ (NeutralSubstitution.prime_log_pos p)] at hd
  refine ⟨⟨max E 1, lt_max_of_lt_right one_pos, s, m*l, ?_,
    d, ?_, hd.le, dvd_mul_right _ l⟩, le_max_left .., le_rfl, ?_⟩
  all_goals exact le_trans (by dsimp [l]; omega) hl

/-- Our interface with realized frames. -/
structure Ready (T : Frame L.series P b) : Prop where
  pos : 0 < κ
  real : Realized T

theorem available (h : Available v P) (L : ScaledModel v κ) (hk : 0 < κ)
    (E : ℝ) (s n : ℕ) :
    ∃ (b : Budget v.resPrime) (T : Frame L.series P b),
      Ready T ∧ E ≤ b.energy ∧ s ≤ b.shifts ∧ n ≤ b.n := by
  obtain ⟨b, he, hs, hn⟩ := exists_budget v.resPrime E s n
  obtain ⟨T, r⟩ := h L hk b
  exact ⟨b, T, ⟨hk, r⟩, he, hs, hn⟩

/-! ## Embeddings -/

theorem emb_norm (v : FinPlace K) (τ : Gal(K/ℚ)) (x : K) :
    ‖emb v τ x‖ = v.abv (τ⁻¹ x) := by simp [emb_apply]

theorem discr_norm (v : FinPlace K) :
    ‖(discr K : ℂ_[v.resPrime])‖ = v.abv (discr K) := by
  simpa using emb_norm v 1 (discr K)

theorem emb_inj (v : FinPlace K) : Function.Injective (emb v) := by
  intro σ τ h
  rw [← inv_inj]
  ext x
  apply (emb v 1).injective
  simpa [emb_apply] using DFunLike.congr_fun h x

theorem emb_surj (v : FinPlace K) [IsGalois ℚ K] : Function.Surjective (emb v) := by
  refine (Fintype.bijective_iff_injective_and_card (emb v)).mpr ⟨emb_inj v, ?_⟩ |>.surjective
  rw [Embeddings.card, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]

/-! ## Global values -/

variable {c : Cut} {A : BProbe L.series c.J T.X}

namespace Frame

def global (T : Frame L.series P b) (i : L.ι) : 𝓞 K →+* T.X i :=
  (T.literal i).comp (modO _)

def push (T : Frame L.series P b) (W : World L.series) :
    W.Val (fun _ => 𝓞 K) →+* W.Val T.X where
  toFun x i w := T.global i (x i w)
  map_zero' := funext fun i => funext fun _ => map_zero (T.global i)
  map_one' := funext fun i => funext fun _ => map_one (T.global i)
  map_mul' _ _ := funext fun i => funext fun _ => map_mul (T.global i) _ _
  map_add' _ _ := funext fun i => funext fun _ => map_add (T.global i) _ _

theorem push_smul (T : Frame L.series P b) (x : W.Val (fun _ => 𝓞 K)) (a : 𝓞 K) :
    T.push W (a • x) = fun i w => T.global i a * T.push W x i w :=
  funext fun i => funext fun _ => map_mul (T.global i) _ _

theorem supply_smul (h : A.Stable) (hx : W.Supplies c A (T.push W x)) (a : 𝓞 K) :
    W.Supplies c A (T.push W (a • x)) := by
  rw [push_smul]
  exact hx.mul_const h _

theorem supply_star {a : 𝓞 K} (hx : W.Supplies c (T.C.star (P.of a) A) (T.push W x)) :
    W.Supplies c A (T.push W (a • x)) := by
  rw [push_smul]
  exact hx.image.congr <| (T.compatible a).mono fun i hi =>
    funext fun w => congrArg (· * T.push W x i w) hi

theorem supply_exact {t : ℝ} (hc : A.Ceil t) (hx : W.HasTapMod c t 0 x) :
    W.Supplies c A (T.push W x) :=
  (hx.send_exact (fun i => (T.global i).toAddMonoidHom)).mono (Probe.focus_mono c.le hc)

theorem supply_lit (ht : W.Typed c.I x) (hf : W.At 0 x)
    (hx : W.Supplies c A (T.push W x)) :
    W.Supplies c (A.pull T.lit) (fun i w => modO _ (x i w)) :=
  World.supplies_pull.mpr
    ⟨World.supplies_bot.mpr (World.has_tap.mpr ⟨ht.map _, hf.map _⟩), hx⟩

end Frame

/-! ## Shifted frequencies -/

def freq (v : FinPlace K) (κ : ℝ) (m : ℕ) : ℝ :=
  κ * v.resPrime.val ^ m

@[simp] theorem freq_zero : freq v κ 0 = κ := by simp [freq]

theorem freq_pos (hk : 0 < κ) {m : ℕ} : 0 < freq v κ m :=
  mul_pos hk (pow_pos (one_pos.trans (NeutralSubstitution.prime_one_lt _)) _)

theorem scaled_win (hk : 0 < κ) (m : ℕ) (g : Strip b) :
    Window 0 (fun r => g (r / freq v κ m)) := by
  simpa only [div_eq_inv_mul] using g.win.dilate (inv_pos.mpr (freq_pos (v := v) (m := m) hk))

namespace Ready

variable (h : Ready T)
variable {m : ℕ} {τ : Gal(K/ℚ)} {g : Strip b} {f : ℝ → ℝ}
include h

theorem iff_realizesProfile (hm : m ≤ b.shifts) (ht : W.Typed c.I x) (hf : W.At 0 x) :
    W.Supplies c (T.jet c.J (m,emb v τ) 1 g) (T.push W x) ↔
      L.RealizesProfile W c (fun r => g (r / freq v κ m)) (τ⁻¹ • x) := by
  rw [T.one_eq_ghost c.J (s := (m,_)) hm]
  exact h.real hm τ g c x ht hf

omit h in
theorem typed (hx : L.RealizesProfile W c f (τ⁻¹ • x)) : W.Typed c.I x := by
  rw [← smul_inv_smul τ x]
  exact hx.typed.map fun _ x => τ • x

omit h in
theorem floor (hx : L.RealizesProfile W c f (τ⁻¹ • x)) : W.At 0 x := by
  rw [← smul_inv_smul τ x]
  exact hx.floor.map fun _ x => τ • x

variable [Profiles]

theorem of_realizesProfile (hm : m ≤ b.shifts) (hx : L.RealizesProfile W c f (τ⁻¹ • x)) (hw : Window 0 f)
    (le : ∀ r, 0 < r → g r ≤ f (freq v κ m * r)) :
    W.Supplies c (T.jet c.J (m,emb v τ) 1 g) (T.push W x) := by
  apply (h.iff_realizesProfile hm (typed hx) (floor hx)).mpr
  apply hx.mono hw.toRadial (scaled_win h.pos m g).toRadial
  intro r hr
  refine (le _ (div_pos hr (freq_pos h.pos))).trans ?_
  rw [mul_div_cancel₀ _ (freq_pos h.pos).ne']

theorem realizesProfile (hm : m ≤ b.shifts) (ht : W.Typed c.I x) (hf : W.At 0 x)
    (hx : W.Supplies c (T.jet c.J (m,emb v τ) 1 g) (T.push W x))
    (hw : Window 0 f) (le : ∀ r, 0 < r → f (freq v κ m * r) ≤ g r) :
    L.RealizesProfile W c f (τ⁻¹ • x) := by
  refine ((h.iff_realizesProfile hm ht hf).mp hx).mono
    (scaled_win h.pos m g).toRadial hw.toRadial ?_
  intro r hr
  refine le_trans ?_ (le _ (div_pos hr (freq_pos h.pos)))
  rw [mul_div_cancel₀ _ (freq_pos h.pos).ne']

end Ready
end OAI.NumberTheory.Beal.Jets
