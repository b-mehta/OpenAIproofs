module

public import OAI.NumberTheory.Transcendence.Shared.Grid.Vandermonde
public import OAI.NumberTheory.Transcendence.Shared.JetMat
public import OAI.NumberTheory.Transcendence.MatrixApprox.RankErr
public import OAI.NumberTheory.Transcendence.Exponential.Lift.Weyl
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
public import OAI.NumberTheory.Transcendence.Exponential.Lift.Spec
public import OAI.NumberTheory.Transcendence.Groups.RSys.Block
public import OAI.NumberTheory.Transcendence.Shared.ModCyc
public import OAI.NumberTheory.Transcendence.MatrixApprox.Coords
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import OAI.NumberTheory.Transcendence.Exponential.Instructions.Defs
public import OAI.NumberTheory.Transcendence.Exponential.Lift.Grid
public import OAI.NumberTheory.Transcendence.Exponential.Lift.Tile
public import OAI.NumberTheory.Transcendence.MatrixApprox.DFT

section
-- merged from OAI.NumberTheory.Transcendence.Exponential.Lift.Config

/-!
# Fixed data of the lift

Carrier coordinates for the layout are all monomials up to the
seed degree, transported by symmetric powers of affine-linear
transformations. In particular we have an excitation: the shift
by the seed x, taking the zero-evaluation vector to an active vector.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift
open Probe Drive PolyAction Layout
open Matrix

set_option synthInstance.maxSize 1024

structure Config where
  B : Board
  valid : B.Valid
  large : Real.exp 1000 ≤ B.b
  s : Seed B
  κ : (ZMod B.n)ˣ
  activates : s.Activates κ
  pad : B.Pad
  refPad : B.Reference pad
  saves : s.Saves pad
  A : ℕ
  Aeq : A = B.b ^ 5000
  A2 : 2 ≤ A
  cost : ℕ
  cost_le : cost ≤ B.b
  deck : Deck s.F s.ι B.n
  works : deck.Works s.V False 1 cost A
  /-- Power register degree bound. -/
  degree : ℕ
  degree_eq : degree = B.n ^ Fintype.card B.W * B.b ^ 50000

namespace Config

variable (P : Config)

lemma Apos : 0 < P.A := Nat.zero_lt_of_lt P.A2

def pages : ℕ := P.B.n ^ Fintype.card P.B.W

instance : NeZero P.pages := ⟨pow_ne_zero _ (NeZero.ne _)⟩

abbrev V := Mon P.s.ι P.s.d
abbrev Key := (i : P.B.Island) × P.B.Slot × P.B.I i
abbrev T := P.Key × P.V
abbrev Pad := P.B.M → ZMod P.B.n

abbrev L : Layout where
  n := P.B.n
  V := P.V
  T := P.T
  Row := P.B.Row
  Col := P.B.Col
  Pad := P.Pad
  d := P.degree
  m := P.pages

abbrev Zn := ZMod P.B.n
abbrev H := P.deck.H
abbrev Spine (m : ℕ) := P.H × Fin m
abbrev Aux := P.L.book.Lower × P.L.XY
abbrev State (m : ℕ) := P.L.State (P.Spine m)
abbrev Shell (m : ℕ) := P.L.Shell (P.Spine m)
abbrev Model := P.L.Model P.B.Label
abbrev Labels (m : ℕ) := P.B.Sig × P.Aux × P.Spine m

def relabel (m : ℕ) : P.Model × P.Shell m ≃ P.Labels m where
  toFun := fun ((j,s),(xy,h)) => (s ∘ Prod.swap,(j,xy),h)
  invFun := fun (s,(j,xy),h) => ((j,s ∘ Prod.swap),(xy,h))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The exponent weight of a state. -/
def wt {m} (t : P.State m) := P.L.book.weight t.1.1

def wtMax := Fintype.card P.L.Cell * P.pages

lemma wt_le {m} (t : P.State m) : P.wt t ≤ P.wtMax := by
  rw [wt, Book.weight]
  split_ifs
  · exact P.L.book.wt_le _
  · exact Nat.zero_le _

def dust := ((P.B.b : ℝ) ^ 30000)⁻¹
def rate := (P.A : ℝ)⁻¹

lemma dust_pos : 0 < P.dust := by
  have := NeZero.pos P.B.b
  unfold dust; positivity

lemma rate_pos : 0 < P.rate := by
  have := P.Apos
  unfold rate; positivity

/-- Truncation for the low part of Y. -/
def window := min P.B.n ⌈Real.exp ((P.B.b : ℝ) ^ 20)⌉₊

section Carrier

abbrev Gal := GK P.s.F

def C : GL P.V ℂ :=
  AGL.sym P.s.d (AGL.linear P.s.V.P)

def gale : P.Gal →* GL P.V P.Zn :=
  (AGL.sym P.s.d).comp (AGL.linear.comp (P.s.V.galMod P.B.n))

lemma gale_inv_val (σ : P.Gal) :
    (P.gale σ)⁻¹.val = affMat P.s.d (P.s.V.galMod P.B.n σ)⁻¹.val 0 := by
  unfold gale
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_inv, ← map_inv]
  rfl

def e : P.V → ℤ := evalVec P.s.d 0
def w : P.V → ℤ := evalVec P.s.d P.s.x

lemma w_mod :
    (Int.castRingHom P.Zn) ∘ P.w = evalVec P.s.d (fun i => (P.s.x i : P.Zn)) :=
  funext fun _ => map_evalVec (Int.castRingHom P.Zn) _ _

lemma linear_e {R : Type*} [CommRing R] (g : GL P.s.ι R) :
    (AGL.sym P.s.d (AGL.linear g)).val *ᵥ (Int.castRingHom R ∘ P.e) = Int.castRingHom R ∘ P.e := by
  have h : (Int.castRingHom R ∘ P.e) = evalVec P.s.d 0 := by
    ext j
    rw [Function.comp_apply, e, map_evalVec]
    simp; rfl
  rw [h, AGL.sym_mulVec_evalVec]
  simp [AGL.act]

/-- Sign choice; false is forward. -/
def signed {α : Type*} [Neg α] (b : Bool) (x : α) :=
  if b then -x else x

@[simp] lemma signed_false {α : Type*} [Neg α] (x : α) : signed false x = x := rfl
@[simp] lemma signed_true {α : Type*} [Neg α] (x : α) : signed true x = -x := rfl

def pulse (b : Bool) : Cube P.s.ι P.A :=
  ⟨signed b P.s.x, fun i => by
    have ha : P.B.b ≤ P.A :=
      (show ∀ x k : ℕ, k ≠ 0 → P.A = x ^ k → x ≤ P.A from
        fun x k hk h => (Nat.le_self_pow hk x).trans h.ge) _ 5000 (by decide) P.Aeq
    cases b <;> simpa using (P.s.x_le i).trans ha⟩

def move (b : Bool) : GL P.V ℤ :=
  AGL.sym P.s.d (AGL.shift (P.pulse b).1)

lemma move_true : P.move true = (P.move false)⁻¹ := by
  simp [move, pulse, AGL.shift_neg]

lemma move_e : (P.move false).val *ᵥ P.e = P.w := by
  simp [move, pulse, e, AGL.sym_mulVec_evalVec, AGL.act, w]

def jump (m : ℕ) (b : Bool) : Equiv.Perm (P.Spine m) :=
  Equiv.prodCongr (P.deck.move (P.pulse b).1) (.refl _)

lemma jump_true (m : ℕ) : P.jump m true = (P.jump m false)⁻¹ := by
  have hz : P.deck.move 0 = 1 :=
    mul_left_cancel (by rw [← P.works.move_add 0 0, add_zero, mul_one])
  have hn : P.deck.move (-P.s.x) = (P.deck.move P.s.x)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← P.works.move_add, neg_add_cancel, hz])
  simp only [jump, pulse, signed_true, signed_false, hn]
  rfl

def frame (h : P.H) := AGL.sym P.s.d (P.deck.frame h)
def tile (h : P.H) := AGL.sym P.s.d (P.deck.tile P.A h)

lemma frame_gal (σ : P.Gal) (h : P.H) :
    P.frame (P.deck.gal σ h) = P.gale σ * P.frame h := by
  rw [frame, P.works.frame_gal, _root_.map_mul]
  rfl

lemma frame_move (b : Bool) (h : P.H) :
    P.frame (P.deck.move (P.pulse b).1 h) =
      GeneralLinearGroup.map (Int.castRingHom P.Zn) (P.move b) * P.frame h := by
  rw [frame, P.works.frame_move, _root_.map_mul, move, AGL.map_sym, AGL.map_shift]
  rfl

def baseChart : P.L.Chart P.H where
  tile := P.tile
  F := P.frame
  q := fun _ => P.window
  positive := fun _ => lt_min (NeZero.pos _) (by positivity)
  upper := fun _ => min_le_left ..

def chart (m : ℕ) (σ : P.Gal) : P.L.Chart (P.Spine m) where
  tile j := P.tile (P.deck.gal σ j.1)
  F j := P.frame (P.deck.gal σ j.1)
  q := P.baseChart.q
  positive := P.baseChart.positive
  upper := P.baseChart.upper

def F (m : ℕ) (σ : P.Gal) := (P.chart m σ).F

variable (σ : P.Gal) {m : ℕ} (j : P.Spine m)

lemma F_eq :
    P.F m σ j = P.gale σ * P.frame j.1 := P.frame_gal ..

lemma F_one :
    P.F m 1 j = P.frame j.1 := by simp [F_eq]

lemma F_jump (b : Bool) :
    (P.F m 1 (P.jump m b j)).val = castZ[P.Zn] (P.move b).val * (P.F m 1 j).val := by
  rw [F_one, F_one]
  change (P.frame (P.deck.move _ j.1)).val = _
  rw [frame_move]
  rfl

lemma chart_center :
    (P.chart m σ).center j =
      AGL.sym P.s.d (P.deck.center P.A (P.deck.gal σ j.1)) := by
  simp only [chart, Chart.center, tile, frame, Deck.center, _root_.map_mul, map_inv, AGL.map_sym]

end Carrier
end Config
end OAI.NumberTheory.Transcendence.Exponential.Lift
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Exponential.Lift.Signals

/-!
# Two channels of central signals

At the center of the Heisenberg action use a vector of carriers
indexed by keys (position and j). An X-direction embeds the Y
column into these, keyed by a position and weighted by an argument.

* A complex linear functional on the center, using M and displacement
  data T, reads the displacement for interpolation.
* The finite pad reads a phase via another functional using M.
  Its covariance under a mode change uses exactly the `Seed.Rel` identity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker

set_option synthInstance.maxSize 1024

variable (P : Config)

variable {R : Type*} [CommRing R]
variable (i : P.B.Island) (k : P.B.Slot)

def key (j : P.B.I i) : P.Key := ⟨i,k,j⟩

/-- Inject one carrier. -/
def atKey (R : Type*) [Zero R] [One R] (p : P.Key) : Matrix P.T P.V R :=
  .of fun t v => if t = (p,v) then 1 else 0

/-- Inject across keys at one position. -/
def select (u : P.B.I i → ℤ) : Matrix P.T P.V ℤ :=
  ∑ j, u j • P.atKey ℤ (P.key i k j)

/-- X-direction at one position, assembled across rows. -/
def x (u : P.B.Row → P.B.I i → ℤ) : P.L.XDir ℤ :=
  .of fun (a,t) v => P.select i k (u a) t v

lemma vecMul_atKey (l : P.T → R) (p) :
    l ᵥ* P.atKey R p = fun v => l (p,v) := by
  ext v
  simp [vecMul, dotProduct, atKey]

lemma cast_select (u) :
    castZ[R] (P.select i k u) =
      ∑ j, (u j : R) • P.atKey R (P.key i k j) := by
  ext t v
  simp only [select, Matrix.sum_apply, map_apply, Matrix.smul_apply]
  simp [atKey]

lemma vecMul_select (l : P.T → R) (u) :
    l ᵥ* castZ[R] (P.select i k u) =
      ∑ j, (u j : R) • fun v => l (P.key i k j,v) := by
  rw [cast_select, vecMul_sum]
  simp_rw [vecMul_smul, vecMul_atKey]

lemma sense_x (l : P.T → R) (u) (a : P.B.Row) :
    (P.L.sense l * castZ[R] (P.x i k u)).row a =
      ∑ j, (u a j : R) • fun v => l (P.key i k j,v) := by
  rw [← vecMul_select]
  exact funext fun v => P.L.sense_mul _ _ a v

lemma x_neg (u) : P.x i k (-u) = -P.x i k u := by
  ext ⟨a,t⟩ v
  simp [x, select]

lemma copies_atKey (A : GL P.V R) (p) :
    (Groups.glCopies P.Key A).val * P.atKey R p = P.atKey R p * A.val := by
  ext ⟨q,v⟩ w
  simp [Matrix.mul_apply, atKey, Groups.glCopies_val_apply]

  by_cases h : q = p <;> simp [h]

lemma copies_select (A : GL P.V R) (u) :
    (Groups.glCopies P.Key A).val * castZ[R] (P.select i k u) =
      castZ[R] (P.select i k u) * A.val := by
  rw [cast_select, Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [Matrix.mul_smul, Matrix.smul_mul, copies_atKey]

lemma copies_x (A : GL P.V R) (u) :
    (P.L.repeatRows (Groups.glCopies P.Key A)).val * castZ[R] (P.x i k u) =
      castZ[R] (P.x i k u) * A.val := by
  ext ⟨a,t⟩ v
  change _ = (castZ[R] (P.select i k (u a)) * A.val) t v
  rw [← copies_select]
  simp only [repeatRows]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [Matrix.one_apply]
  rfl

/-- Central argument after contraction by M. -/
def arg (u : P.B.I i → ℤ) (v : P.V → ℤ) : P.B.I i → ℤ :=
  ∑ j, u j • (P.s.M i j *ᵥ v)

scoped notation:max "castV[" R "] " x:max => (Int.castRingHom R ∘ x)

lemma cast_arg (u v) :
    castV[R] (P.arg i u v) =
      ∑ j, (u j : R) • (castZ[R] (P.s.M i j) *ᵥ castV[R] v) := by
  ext a
  simp [arg, mulVec, dotProduct, Finset.sum_apply]

lemma cast_mulVec {a b : Type*} [Fintype a] (A : Matrix b a ℤ) (v : a → ℤ) :
    castV[R] (A *ᵥ v) = castZ[R] A *ᵥ castV[R] v :=
  funext ((Int.castRingHom R).map_mulVec A v)

/-- Any functional on T whose components read through M
sees a selected shift just via the corresponding argument. -/
lemma detect (u v) (l : P.T → R) (r : P.B.I i → R)
    (h : ∀ j, (fun w => l (P.key i k j,w)) = r ᵥ* castZ[R] (P.s.M i j)) :
    l ⬝ᵥ castV[R] (P.select i k u *ᵥ v) = r ⬝ᵥ castV[R] (P.arg i u v) := by
  rw [cast_mulVec, dotProduct_mulVec, vecMul_select, sum_dotProduct,
    cast_arg, dotProduct_sum]
  simp_rw [h, smul_dotProduct, dotProduct_smul, dotProduct_mulVec]

lemma arg_w_mod (u) :
    castV[P.Zn] (P.arg i u P.w) = P.κ.val • castV[P.Zn] u := by
  rw [cast_arg, w_mod]
  simp_rw [P.activates i]
  ext j
  simp [Finset.sum_apply, Pi.single_apply, mul_comm]

lemma arg_zero (u) :
    P.arg i u 0 = 0 := by simp [arg]

/-- Interpolation displacement. -/
def offset (u : P.B.I i → ℤ) (v : P.V → ℤ) : P.B.W → ℤ :=
  P.B.T i k *ᵥ P.arg i u v

/-- Exact complex readout (E will be interpolation node data). -/
def link (E : P.B.W → R) : P.T → R
  | (⟨i,k,j⟩,v) =>
    (E ᵥ* castZ[R] (P.B.T i k) ᵥ* castZ[R] (P.s.M i j)) v

lemma link_select (u v) (E : P.B.W → R) :
    P.link E ⬝ᵥ castV[R] (P.select i k u *ᵥ v) =
      E ⬝ᵥ castV[R] (P.offset i k u v) := by
  rw [offset, cast_mulVec (P.B.T i k), dotProduct_mulVec E]
  apply detect
  exact fun _ => rfl

/-! ### Finite pad -/

def padLink (t : P.Pad) : P.T → P.Zn
  | (⟨i,_,j⟩,v) => (P.pad i t ᵥ* castZ[P.Zn] (P.s.M i j)) v

def twist (σ : P.Gal) := Groups.glCopies P.Key (P.gale σ)⁻¹

/-- Complex realization pad rule with a cyclotomic multiplier. -/
def padC (a : P.Znˣ) : P.L.PadRule ℂ :=
  fun z => diagonal (fun t => ZMod.stdAddChar (a.val * (P.padLink t ⬝ᵥ z)))

def cyc (σ : P.Gal) := modCyc P.B.n σ.val

def padQ : P.L.PadRule qbar :=
  fun z => diagonal (fun t => tateChar P.B.n (P.padLink t ⬝ᵥ z))

lemma padC_rep (a) : P.L.PadRep (P.padC a) where
  zero := by simp [padC]
  add := by
    intros
    rw [padC, padC, padC, diagonal_mul_diagonal]
    simp [dotProduct_add, mul_add, AddChar.map_add_eq_mul]

def emb (σ : P.Gal) : qbar →+* ℂ :=
  qbar.val.toRingHom.comp σ.val.toAlgHom.toRingHom

lemma map_padQ (σ : P.Gal) (z) :
    (P.padQ z).map (P.emb σ) = P.padC (P.cyc σ) z := by
  ext s t
  by_cases h : s = t
  · rw [padQ, map_apply, padC, h, diagonal_apply_eq, diagonal_apply_eq]
    change (σ.val _ : ℂ) = _
    rw [gal_tateChar, coe_tateChar]
    rfl
  · simp [padQ, padC, h]

/-- Choice of a pad with compatibility `Rel`, and an embedding at which to decode. -/
structure Mode where
  σ : P.Gal
  fixed : σ.val ∈ GK P.s.K
  pad : P.B.Pad
  τ : P.Znˣ
  rel : ∀ i t, P.s.Rel σ τ i (P.pad i t) (pad i t)

def home : P.Mode where
  σ := 1
  fixed := (GK _).one_mem
  pad := P.pad
  τ := 1
  rel := by simp [Seed.Rel]

def freq (m : P.Mode) := P.cyc m.σ * m.τ

lemma freq_home : P.freq P.home = 1 := by simp [freq, cyc, home]

lemma pad_select (u v) (m : P.Mode) (t) :
    P.padLink t ⬝ᵥ
      ((P.twist m.σ).val *ᵥ castV[P.Zn] (P.select i k u *ᵥ v)) =
        m.τ.val * (m.pad i t ⬝ᵥ castV[P.Zn] (P.arg i u v)) := by
  rw [dotProduct_mulVec, ← smul_eq_mul, ← smul_dotProduct]
  refine P.detect i k u v _ _ (fun j => ?_)
  rw [smul_vecMul, ← m.rel i t j]
  have he :
      (P.padLink t ᵥ* (P.twist m.σ).val) ᵥ* P.atKey P.Zn (P.key i k j) =
      (P.pad i t ᵥ* castZ[P.Zn] (P.s.M i j)) ᵥ* (P.gale m.σ)⁻¹.val := by
    rw [twist, vecMul_vecMul, copies_atKey, ← vecMul_vecMul, vecMul_atKey]
    rfl
  rwa [vecMul_atKey, gale_inv_val] at he

/-! ### Exact complex system -/

variable (E : P.B.W → ℂ) (σ : P.Gal)

def sys : P.L.System where
  C := P.C
  ℓ := P.link E
  twist := P.twist σ
  p := P.padC (P.cyc σ)
  padRep := P.padC_rep _

lemma sys_dx (u) {m : ℕ} (j : P.Spine m) :
    (P.sys E σ).dx (P.x i k u) (P.F m σ j) =
      castZ[P.Zn] (P.x i k u) * (P.frame j.1).val := by
  simp only [System.dx, System.turn, sys, twist, F_eq, Units.val_mul]
  rw [copies_x, Matrix.mul_assoc]
  simp

end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Exponential.Lift.Sense

/-!
# Sensing central commands

Interpolate a selected central step on the full displacement
lattice, then Fourier transform; this exhibits scalar phases read
only via the probes. The estimate is rank distance; costs proportional
to the possible failures of interpolation due to carries, and no
metric error.

The twist used in the pad action, and a unit rescaling of all frequencies,
are set up so that this works in every mode.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker

set_option synthInstance.maxSize 1024

variable (P : Config)


open Fintype

abbrev Nodes := P.B.W → P.Zn

def char (a : P.Znˣ) (x : P.Nodes) : AddChar P.Nodes ℂ where
  toFun y := ZMod.stdAddChar (a.val * (x ⬝ᵥ y))
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by simp [dotProduct_add, mul_add, AddChar.map_add_eq_mul]

lemma char_injective (a : P.Znˣ) : Function.Injective (P.char a) := by
  intro x y h
  ext i
  have hx : P.char a x (Pi.single i 1) = P.char a y (Pi.single i 1) := h ▸ rfl
  change ZMod.stdAddChar _ = ZMod.stdAddChar _ at hx
  simpa using a.mul_right_inj.mp (ZMod.injective_stdAddChar hx)

def charEquiv (a : P.Znˣ) : P.Nodes ≃ AddChar P.Nodes ℂ :=
  .ofBijective _ ((bijective_iff_injective_and_card _).mpr
    ⟨P.char_injective a, (dft P.Nodes).card.symm⟩)

def fourier (a : P.Znˣ) : Coord P.B.Label P.B.Label ℂ :=
  ((dft P.Nodes).kronecker (.refl ℂ P.Pad)).reindex
    (.prodCongr (P.charEquiv a).symm (.refl _)) (.refl _)

lemma fourier_small (a : P.Znˣ) : (P.fourier a).Small 0 := by
  apply Coord.Small.reindex
  simpa using (dft_small P.Nodes).kronecker (Coord.refl_small (m := P.Pad))

def shiftLabel (u : P.Nodes) : Equiv.Perm P.B.Label :=
  .prodCongr (Equiv.addRight u) (.refl _)

lemma fourier_change (a : P.Znˣ) (u : P.Nodes) (w : P.Pad → ℂ) :
    (P.fourier a).change (P.fourier a)
        (basisMap ℂ (P.shiftLabel u) * diagonal (fun x => w x.2)) =
      diagonal (fun x => ZMod.stdAddChar (a.val * (x.1 ⬝ᵥ u)) * w x.2) := by
  classical
  rw [fourier, ← reindex_refl_refl (_ * _), Coord.reindex_change]
  rw [show (P.shiftLabel u : P.B.Label → _) = fun x => (x.1 + u,x.2) from rfl]
  rw [dft_change_idle_weight]
  ext x y
  simp only [reindex_apply, submatrix_apply, diagonal_apply, EmbeddingLike.apply_eq_iff_eq]
  rfl

/-- Interpolation nodes. -/
def node (E : P.B.W → ℂ) (x : P.Nodes) : ℂ := E ⬝ᵥ fun i => (x i).val

abbrev Sep (E : P.B.W → ℂ) := Function.Injective (P.node E)

variable {E : P.B.W → ℂ} (hE : P.Sep E)

def disk (hE : P.Sep E) : Grid.Disk P.pages P.Pad P.B.Label where
  tag := Prod.snd
  val x := P.node E x.1
  card t := by
    let e : {x : P.B.Label // x.2 = t} ≃ P.Nodes :=
      ⟨fun x => x.1.1, fun x => ⟨(x,t),rfl⟩, fun x => by simp [← x.2], fun _ => rfl⟩
    rw [card_congr e, card_fun, ZMod.card, pages]
  separates h e := Prod.ext (hE e) h

/-- Basis for a central cell. -/
def wave (hE : P.Sep E) (a : P.Znˣ) : Coord P.L.Line P.B.Label ℂ :=
  (P.disk hE).coord.comp (P.fourier a).symm

lemma wave_small {h : ℝ} (ht : Grid.Tame h (P.node E)) (a : P.Znˣ) :
    (P.wave hE a).Small (P.pages * (2 * h + 1) + Real.log (card P.B.Label)) := by
  rw [wave, ← add_zero (_ * _)]
  refine ((P.disk hE).small (fun t => ?_)).comp (P.fourier_small a).symm
  refine ⟨ht.nonneg, fun x => ht.norm_le _, fun x y hxy => ht.sep _ _ (fun he => hxy ?_)⟩
  exact Subtype.ext (Prod.ext he (x.2.trans y.2.symm))

abbrev Short (o : P.B.W → ℤ) :=
  ∀ i, 3 * |(o i : ℝ)| ≤ P.dust * P.B.n

lemma wave_decode (a : P.Znˣ) (o : P.B.W → ℤ) (ho : P.Short o) (w : P.Pad → ℂ) :
    RankErr (card P.B.W * P.dust)
      ((P.wave hE a).symm.change (P.wave hE a).symm
        (Grid.shift P.pages (E ⬝ᵥ castV[ℂ] o) ⊗ₖ diagonal w))
      (diagonal (fun x => ZMod.stdAddChar (a.val * (x.1 ⬝ᵥ castV[P.Zn] o)) * w x.2)) := by
  classical
  rw [← P.fourier_change, wave, Coord.comp_symm_eq, Coord.comp_change, Coord.symm_symm]
  apply RankErr.change
  let move := P.shiftLabel (castV[P.Zn] o)
  let good (x : P.B.Label) :=
    P.node E (move x).1 = P.node E x.1 + E ⬝ᵥ castV[ℂ] o
  rw [← Matrix.one_mul (diagonal w), ← basisMap_id]
  refine (P.disk hE).rankErr_weight _ id w move good (fun _ _ => rfl) (fun _ h => h) ?_
  refine Carry.many_full move Prod.fst (fun _ => o) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ => ho) (fun x hx => ?_)
  unfold good
  rw [node, node, ← dotProduct_add]
  refine congrArg _ (funext fun i => ?_)
  simp only [Pi.add_apply, Function.comp_apply, Int.coe_castRingHom]
  exact_mod_cast hx i

variable (m : P.Mode) (i : P.B.Island) (k : P.B.Slot)

/-- Cell phase as a function of the probe. -/
def echo (u : P.B.I i → ℤ) (v : P.V → ℤ) (r : P.B.I i → P.Zn) :=
  ZMod.stdAddChar ((P.freq m).val * (r ⬝ᵥ castV[P.Zn] (P.arg i u v)))

lemma sense_cell (u v) (h : P.Short (P.offset i k u v)) :
    RankErr (card P.B.W * P.dust)
      ((P.wave hE (P.freq m)).symm.change (P.wave hE (P.freq m)).symm
        ((P.sys E m.σ).step (P.select i k u *ᵥ v)))
      (diagonal (fun x => P.echo m i u v (P.B.probe m.pad i k x))) := by
  let w (t : P.Pad) := P.echo m i u v (m.pad i t)
  have padshift :
      P.padC (P.cyc m.σ)
        ((P.twist m.σ).val *ᵥ castV[P.Zn] (P.select i k u *ᵥ v)) = diagonal w := by
    rw [padC]
    simp_rw [P.pad_select i k u v m, ← mul_assoc]
    rfl
  have eq (x : P.B.Label) :
      P.echo m i u v (P.B.probe m.pad i k x) =
        ZMod.stdAddChar ((P.freq m).val * (x.1 ⬝ᵥ castV[P.Zn] (P.offset i k u v))) * w x.2 := by
    rw [echo, Board.probe, add_dotProduct, mul_add, AddChar.map_add_eq_mul,
      offset, cast_mulVec, dotProduct_mulVec]
    rfl
  have hs :
      (P.sys E m.σ).step (P.select i k u *ᵥ v) =
        Grid.shift P.pages (E ⬝ᵥ castV[ℂ] (P.offset i k u v)) ⊗ₖ diagonal w := by
    rw [← padshift, ← link_select]
    rfl
  rw [hs]
  simp_rw [eq]
  exact P.wave_decode hE _ _ h w

def fee := P.L.book.waste + card P.L.Cell * (card P.B.W * P.dust)

lemma fee_nonneg : 0 ≤ P.fee := by
  have := P.L.book.waste_nonneg
  have := P.dust_pos
  unfold fee; positivity

abbrev Hits (u : P.B.Row → P.B.I i → ℤ) (y : P.L.YDir ℤ) :=
  ∀ a c, P.Short (P.offset i k (u a) (y.col c))

/-- Echo product as a function of reads. -/
def response (u : P.B.Row → P.B.I i → ℤ) (y : P.L.YDir ℤ) (r : P.B.Reads i) :=
  ∏ c : P.L.Cell, P.echo m i (u c.2) (y.col c.1) (r c.swap)

def diagResponse (u : P.B.Row → P.B.I i → ℤ) (y : P.L.YDir ℤ) :
    Matrix P.Model P.Model ℂ :=
  diagonal fun z => P.response m i u y (P.B.reads m.pad i k (z.2 ∘ Prod.swap))

def sonde (hE : P.Sep E) (m : P.Mode) :=
  P.L.grid (P.wave hE (P.freq m))

lemma sense (u y) (h : P.Hits i k u y) :
    RankErr P.fee
      ((P.sonde hE m).symm.change (P.sonde hE m).symm ((P.sys E m.σ).ZB (P.x i k u * y)))
      (P.diagResponse m i k u y) := by
  have hc (c : P.L.Cell) := P.sense_cell hE m i k (u c.2) (y.col c.1) (h _ _)
  have hh := (P.sys E m.σ).decode_ZB _ (P.x i k u * y) _ hc
  rw [onCells_diagonal] at hh
  exact hh

end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
end
end

end

/-!
# The column word and its reference action

A request has address (position, column) and an argument.
Use letters X (shear with those row arguments), Y (pulse at that
column), H (exciting translation from the drive), each with either
sign. For the reference comparison use exact motions for H as
well as X and Y; the commutator then gives a central step activating
the column. In the grid basis, up to controlled rank loss, it
is diagonal with the required phase.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker

set_option synthInstance.maxSize 1024

variable (P : Config)


/-- Address (position, column) of a column request. -/
structure Addr where
  i : P.B.Island
  k : P.B.Slot
  c : P.B.Col

instance : Finite P.Addr :=
  Finite.of_injective (fun d => (d.i, d.k, d.c)) (by rintro ⟨⟩ ⟨⟩; simp)

abbrev Addr.Arg {P : Config} (d : P.Addr) := P.B.Arg d.i

variable (m : ℕ) (E : P.B.W → ℂ) (σ : P.Gal)
variable (d : P.Addr) (a : d.Arg) (b : Bool)

def pos := P.B.pos d.i d.k

/-- Signed integer row arguments. -/
def coeff : P.B.Row → P.B.I d.i → ℤ :=
  signed b (fun r j => (a (r,d.c) j).val)

def dirX := P.x d.i d.k (P.coeff d a b)

/-- Y column insertion. -/
def insertY {R : Type*} [Zero R] (v : P.V → R) : P.L.YDir R :=
  .of fun j c => if c = d.c then v j else 0

def dirY := signed b (P.insertY d P.e)
def aim := P.insertY d P.w

lemma coeff_lt (r j) : (P.coeff d a b r j).natAbs < P.B.U := by
  cases b <;> simp [coeff]

lemma dirX_true : P.dirX d a true = -P.dirX d a false := P.x_neg _ _ _

section
variable {R : Type*} [CommRing R]

lemma cast_insertY (v) :
    castZ[R] (P.insertY d v) = P.insertY d (castV[R] v) := by
  ext
  simp [insertY]

lemma mul_insertY (A : Matrix P.V P.V R) (v) :
    A * P.insertY d v = P.insertY d (A *ᵥ v) := by
  ext j c
  by_cases h : c = d.c
  · simp [Matrix.mul_apply, insertY, h, mulVec, dotProduct]
  · simp [Matrix.mul_apply, insertY, h]

lemma linear_dirY (g : GL P.s.ι R) :
    (AGL.sym P.s.d (AGL.linear g)).val * castZ[R] (P.dirY d b) =
      castZ[R] (P.dirY d b) := by
  cases b
  · rw [dirY, signed_false, cast_insertY, mul_insertY, linear_e]
  · rw [dirY, signed_true, Matrix.map_neg, Matrix.mul_neg, cast_insertY,
      mul_insertY, linear_e]
    simp

end

lemma move_dirY :
    (P.move false).val * P.dirY d b = signed b (P.aim d) := by
  cases b <;> simp [dirY, aim] <;> rw [mul_insertY, move_e]

lemma response_aim (r : P.B.Reads d.i) :
    P.response P.home d.i (P.coeff d a false) (P.aim d) r =
      Instructions.colPhase P.κ d.i d.c a r := by
  rw [response, Fintype.prod_prod_type, Fintype.prod_eq_single d.c]
  swap
  · intro c hc
    have hz : (P.aim d).col c = 0 := by ext; simp [aim, insertY, hc]
    simp [echo, hz, arg_zero, Function.comp_def]
  have hw : (P.aim d).col d.c = P.w := by ext; simp [aim, insertY]
  simp only [echo, hw, arg_w_mod, freq_home, Units.val_one, one_mul]
  have map_sum (s : Finset P.B.Row) (f : P.B.Row → P.Zn) :
      ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
    induction s using Finset.induction_on <;> simp [*, AddChar.map_add_eq_mul]
  rw [Instructions.colPhase, Finset.mul_sum, map_sum]
  refine Finset.prod_congr rfl fun i _ => congrArg _ ?_
  rw [dotProduct_smul]
  simp [dotProduct, coeff, mul_comm]

inductive Letter
  | X : Bool → Letter
  | Y : Bool → Letter
  | H : Bool → Letter

/-- Commutator word. -/
def word : List Letter :=
  [.X true, .H false, .Y true, .H true,
   .X false, .H false, .Y false, .H true]

lemma word_length : word.length = 8 := rfl
def play {M : Type*} [Monoid M] (g : Letter → M) := (word.map g).prod

lemma play_eq {M : Type*} [Monoid M] (g : Letter → M) :
    play g = g (.X true) * (g (.H false) * g (.Y true) * g (.H true)) *
      (g (.X false) * (g (.H false) * g (.Y false) * g (.H true))) := by
  simp [play, word, mul_assoc]

lemma play_count (r : ℝ) : (word.map (fun _ => r)).sum = 8 * r := by
  rw [List.map_const', word_length, List.sum_replicate]; simp

abbrev GateMat (m : ℕ) (R : Type*) := Matrix (P.State m) (P.State m) R
abbrev ModelMat (m : ℕ) := Matrix (P.Labels m) (P.Labels m) ℂ
abbrev Decoder (m : ℕ) := Coord (P.Labels m) (P.State m) ℂ


/-- Exact command family using a parameterized motion for H. -/
def cmd (motion : Bool → P.GateMat m ℂ) : Letter → P.GateMat m ℂ
  | .X b => (P.sys E σ).X (P.F m σ) (P.dirX d a b)
  | .Y b => (P.sys E σ).Y (P.F m σ) (P.dirY d b)
  | .H b => motion b

def refMotion := (P.sys E 1).refH (P.move b) (P.jump m b)

lemma excited :
    P.refMotion m E false * (P.sys E 1).Y (P.F m 1) (P.dirY d b) * P.refMotion m E true =
      (P.sys E 1).Y (P.F m 1) (signed b (P.aim d)) := by
  rw [refMotion, refMotion, move_true, jump_true,
    System.refH_Y_inv _ _ _ _ _ (fun j => P.F_jump j false), move_dirY]

lemma ref_exact :
    play (P.cmd m E 1 d a (P.refMotion m E)) =
      (P.sys E 1).Z (P.Spine m) (P.dirX d a false * P.aim d) := by
  rw [play_eq]
  simp only [cmd]
  rw [excited, excited, signed_true, signed_false, dirX_true, System.commutator]

/-- Reorder putative labels to the target `Labels` shape. -/
abbrev parade := reindex (P.relabel m) (P.relabel m) (α := ℂ)

abbrev decoder
    (g : Coord (P.State m) (P.Model × P.Shell m) ℂ) : P.Decoder m :=
  g.symm.reindex (P.relabel m) (.refl _)

lemma decode
    (g : Coord (P.State m) (P.Model × P.Shell m) ℂ) (A : P.GateMat m ℂ) :
    (P.decoder m g).change (P.decoder m g) A = P.parade m (g.symm.change g.symm A) :=
  g.symm.reindex_change g.symm (P.relabel m) (.refl _) (P.relabel m) (.refl _) A

def refPlan : P.ModelMat m :=
  diagonal fun z => Instructions.colPhase P.κ d.i d.c a (P.B.reads P.pad d.i d.k z.1)

lemma refPlan_eq :
    P.refPlan m d a =
      P.parade m (blockDiagonal fun _ =>
        P.diagResponse P.home d.i d.k (P.coeff d a false) (P.aim d)) := by
  ext x y
  obtain ⟨⟨u,s⟩, rfl⟩ := (P.relabel m).surjective x
  obtain ⟨⟨v,t⟩, rfl⟩ := (P.relabel m).surjective y
  simp only [refPlan, diagonal_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, parade,
    reindex_apply, submatrix_apply, Equiv.symm_apply_apply, blockDiagonal_apply, diagResponse,
    response_aim]
  simp only [and_comm (a := u = v), ite_and]
  rfl

variable {E}

def refDecoder (hE : P.Sep E) : P.Decoder m :=
  P.decoder m (Coord.blockDiagonal fun _ => P.sonde hE P.home)

lemma ref_decodes (hE : P.Sep E) (h : P.Hits d.i d.k (P.coeff d a false) (P.aim d)) :
    RankErr P.fee
      ((P.refDecoder m hE).change (P.refDecoder m hE)
        (play (P.cmd m E 1 d a (P.refMotion m E))))
      (P.refPlan m d a) := by
  rw [ref_exact, refDecoder, decode, refPlan_eq]
  apply RankErr.reindex
  rw [blockDiagonal_symm, System.Z, Coord.blockDiagonal_change]
  exact RankErr.blockDiagonal fun _ => P.sense hE P.home _ _ _ _ h

end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
