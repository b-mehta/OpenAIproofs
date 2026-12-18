module

public import OAI.NumberTheory.Beal.Sensor.PowerSensors
public import OAI.NumberTheory.Beal.Sensor.Curve
public import OAI.NumberTheory.Beal.Bose
public import OAI.NumberTheory.Beal.ScaledModel
public import OAI.NumberTheory.Beal.Cone.Price
public import OAI.NumberTheory.Beal.Asymptotic
public import OAI.NumberTheory.Beal.Bose.SeedBasic
public import OAI.NumberTheory.Beal.Cone.Environment
public import OAI.NumberTheory.Beal.Cone.Sector
public import OAI.NumberTheory.Beal.Sensor.Multiplexing
public import OAI.NumberTheory.Beal.WindowPrice.Test
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import OAI.NumberTheory.Beal.ProbeCalculus.Definitions
public import OAI.NumberTheory.Beal.ProbeCalculus.Series
public import OAI.NumberTheory.Beal.WindowPrice.Read
public import OAI.NumberTheory.Beal.ScaledModel.Series
public import OAI.NumberTheory.Beal.PowerPrice.Cost
public import OAI.NumberTheory.Beal.Cone.PriceModel
public import OAI.NumberTheory.Beal.LocalModel
public import OAI.NumberTheory.Beal.Sensor.Slots

section
-- merged from OAI.NumberTheory.Beal.Sensor.Baseline

/-! The baseline for sensor prices (). -/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.Mux

open Cone Sensor MeasureTheory OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type} [Field K] {X : Type} {A : Env X} {J D : Type} {N : ℕ}
  (P : Mux K A J D N)

def curve (h T : ℝ) (γ : Fin (N+1) → ℝ) (i : D) (a : P.Piece i) : Curve N where
  H := height h T
  Q := P.floorScore h T i
  level j := P.level h T ⟨i,j,a⟩
  slope j := P.coeffScore h T i j + γ j

variable [Fintype J] [Fintype D] [Finite X]

/-- Stage baseline. Depends on seed parameter and radial measures. -/
def baseCost (h T b : ℝ) (μ : Sector → Measure ℝ) : ℝ :=
  (∑ s, A.drift (up (P.off s * (h*T)))) +
  (∑ u : P.Noise, (Env.atom u.2.2.val (Seed b)).drift (up (P.level h T u))) +
  ∑ i, ∑ a, ∫ r, (P.curve h T 0 i a).resid r ∂(μ a.val)

variable [NumberField K] {v : FinPlace K} {κ : ℝ}

/-- Baseline, possibly unbounded through zoom. -/
def baseline (h T : ℝ) (L : ScaledModel v κ) (b : L.I → ℝ) : Asymptotic L.u :=
  Asymptotic.mk L.u fun k => P.baseCost h T (b k) (fun I => (L.lab k).μ I (L.b k))

end OAI.NumberTheory.Beal.WindowPrice.Mux
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Sensor.TapRead

/-! Interpretation of bare taps. -/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.TapList

open ProbeCalculus Cone

variable {ι : Type} {u : Ultrafilter ι} (L : Series u) {X : Type} [Finite X] [Nonempty X]
  (A : Env X)

/-- Joint reading of all taps. -/
def read (t : TapList X) : Read L (fun _ => A) :=
  (t.map (fun b => Read.tap (up b.h) (fun _ => b.f))).sup

@[simp] theorem read_zero : (0 : TapList X).read L A = ⊥ := by simp [read]

@[simp] theorem read_ask {Y : Type} (f : X → Y) (h : ℝ) :
    (ask f h).read L A = Read.tap (up h) (fun _ => f) := by simp [read, ask]

@[simp] theorem read_add (s t : TapList X) :
    (s + t).read L A = s.read L A ⊔ t.read L A := by simp [read]

end OAI.NumberTheory.Beal.WindowPrice.TapList
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Sensor.Read

/-! Protocol price. -/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.Mux

open Cone ProbeCalculus OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {J D : Type} {N : ℕ} (P : Mux K A J D N)
  {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (δ : D → ℝ)

/-- One requested window within the protocol. The shift `δ` is added to
the slope (determined by denominator, place and temperature). -/
def slot (i : D) (j : Fin N) : Read L.series (fun _ => A) :=
  (P.win i).read L (P.band i j) (P.top i j) (δ i + (P.win i).slope v κ)

variable [Fintype D]

/-- What is read on one sheet. -/
def read (s : J) : Read L.series (fun _ => A) :=
  (P.tap s).read L.series A ⊔
    Finset.univ.sup (fun i => Finset.univ.sup (fun j =>
      if P.page i j = s then P.slot L δ i j else ⊥))

/-- Total price of the protocol. -/
def cost [Fintype J] : ℝ :=
  ∑ s, Asymptotic.st (P.read L δ s).cost

end OAI.NumberTheory.Beal.WindowPrice.Mux
end
end

end

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice

open Cone OAI.NumberTheory.Transcendence.Arith Asymptotic Sensor Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {J D : Type} [Fintype J] [Fintype D] {N : ℕ} (P : Mux K A J D N)

namespace Mux

/-- The amount subtracted from (baseline plus protocol price). Per
sensor this is proportional to the slope plus a geometrically weighted average. -/
def correction (v : FinPlace K) (κ : ℝ) (β : D → Fin (N+1) → ℝ) : ℝ :=
  ∑ i, P.weight i * ((∑ j, prob (P.base i) j * β i j) + (P.win i).slope v κ)

def raw {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    {v : FinPlace K} {κ : ℝ} (h T : ℝ) (live : Bool)
    (L : ScaledModel v κ) (b : L.I → ℝ) (e : K →+* F) (σ : F →+* L.B)
    (z : L.I → ∀ i, P.Term i → L.B) : Asymptotic L.u :=
  Asymptotic.mk L.u fun k => (P.rig e h T live (b k)).cost (L.lab k).toPriceAt σ (z k)

/-- Compute the raw cost to within ε for all sufficiently large T,
uniformly in the laboratory.

The seed parameter `b` need only agree with the zoom up to a
positive factor. `z` gives the sensor variables; any realizations at the
specified valuations will do.
-/
def Formula : Prop :=
  ∀ (v : FinPlace K) (κ : ℝ) {h : ℝ}, 0 < h →
    ∀ (δ : D → ℝ) (β : D → Fin (N+1) → ℝ) {ε : ℝ}, 0 < ε →
      ∀ᶠ T in atTop, ∀ (live : Bool)
        (L : ScaledModel v κ) (b : L.I → ℝ), (∃ g > 0, ∀ k, L.b k = g * b k) →
        ∀ {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
          (e : K →+* F) (σ : F →+* L.B), σ.comp e = L.emb →
          ∀ (z : L.I → ∀ i, P.Term i → L.B),
            (∀ k i t, (L.lab k).av (z k i t) = Real.exp (-(P.score h T δ β i t / L.b k))) →
              |P.raw h T live L b e σ z - P.baseline h T L b -
                const L.u ((if live then P.cost L δ else 0) - P.correction v κ β)| ≤
                const L.u ε

/-- Uniform bound on protocol price. -/
def Bounded : Prop :=
  ∀ (v : FinPlace K) (κ : ℝ) (δ : D → ℝ), ∃ M : ℝ, ∀ L : ScaledModel v κ, |P.cost L δ| ≤ M

end Mux

def SensorFormula : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {J D : Type} [Fintype J] [Fintype D] {N : ℕ} (P : Mux K A J D N),
    P.Formula ∧ P.Bounded

end OAI.NumberTheory.Beal.WindowPrice
