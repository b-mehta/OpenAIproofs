module
public import OAI.NumberTheory.Beal.Profile.Rules
public import OAI.NumberTheory.Beal.Asymptotic.Iteration
public import OAI.NumberTheory.Beal.Bose
public import OAI.NumberTheory.Beal.Bose.Query
public import OAI.NumberTheory.Beal.Cone.AtSite
public import OAI.NumberTheory.Beal.Cone.Body
public import OAI.NumberTheory.Beal.Cone.Environment
public import OAI.NumberTheory.Beal.Cone.PriceModel
public import OAI.NumberTheory.Beal.Cone.Sector
public import OAI.NumberTheory.Beal.Degree.Power
public import OAI.NumberTheory.Beal.LocalModel
public import OAI.NumberTheory.Beal.ProbeCalculus.Definitions
public import OAI.NumberTheory.Beal.ProbeCalculus.Pack
public import OAI.NumberTheory.Beal.ProbeCalculus.Series
public import OAI.NumberTheory.Beal.ProbeCalculus.SeriesProducts
public import OAI.NumberTheory.Beal.ProbeCalculus.TensorAction
public import OAI.NumberTheory.Beal.Profile.Definitions
public import OAI.NumberTheory.Beal.Profile.Shape
public import OAI.NumberTheory.Beal.ScaledModel
public import OAI.NumberTheory.Beal.ScaledModel.Series
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import OAI.NumberTheory.Transcendence.Tensor.Price

public section
noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter MeasureTheory

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} [WindowLaws Z] [Bose]

variable {I : Sector} {t s : ℝ}

lemma realizes_hinge (hs : 0 < s)
    {u : Z.I → Z.B} (hu : ∀ᶠ i in Z.u, (Z.lab i).av (u i) = Real.exp (-(s / Z.b i)))
    {X : Z.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    {A : ∀ j, Env (X j)}
    {x : ∀ j, X j → Z.B}
    (hx : ∀ᶠ j in Z.U, (A j).Typed I (x j) ∧ ∀ z, x j z ∈ (Z.lab j.1).S j.2) :
    ((Z.win I .id 0 (fun r => max 0 (t - s / r))).read (fun j z => Z.red j (x j z))
        : Read Z.series A).Realizes
      (fun j => (Leg.power (Z.series.lab j) (fun z => u j.1 * x j z)).atSite (up t)) := by
  rw [win_hinge hs]
  rw [← Read.pack_read
    (A := fun i k => A (i, k))
    (f := fun i k z => Z.red (i, k) (x (i, k) z))]
  · simp only [up_zero]
    refine Read.realizes_pack
      (b := fun i k => (Leg.power ((Z.lab i).series.lab k)
        (fun z => u i * x (i, k) z)).atSite (up t)) ?_
    filter_upwards [hu, Z.eventually_iff.mp hx] with i hu hx
    exact (Z.lab i).bose.realizes_read_ask hx hu (div_pos hs (Z.b_pos i)).le
  · filter_upwards [Z.eventually_iff.mp hx] with i hx
    filter_upwards [hx] with k hx
    intro z z' h
    exact congrArg _ (hx.1 h)

end OAI.NumberTheory.Beal.ScaledModel
