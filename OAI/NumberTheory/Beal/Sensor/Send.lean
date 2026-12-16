module

public import OAI.NumberTheory.Beal.Sensor.Lift
public import OAI.NumberTheory.Beal.Sensor.Listening
import OAI.NumberTheory.Beal.Profile.Hinge
public import OAI.NumberTheory.Beal.Asymptotic
public import OAI.NumberTheory.Beal.Asymptotic.Iteration
public import OAI.NumberTheory.Beal.Bose
public import OAI.NumberTheory.Beal.Bose.SeedBasic
public import OAI.NumberTheory.Beal.Cone.AtSite
public import OAI.NumberTheory.Beal.Cone.Body
public import OAI.NumberTheory.Beal.Cone.Environment
public import OAI.NumberTheory.Beal.Cone.Leg
public import OAI.NumberTheory.Beal.Cone.Price
public import OAI.NumberTheory.Beal.Cone.PriceModel
public import OAI.NumberTheory.Beal.Cone.Sector
public import OAI.NumberTheory.Beal.Cone.Tap
public import OAI.NumberTheory.Beal.Cut
public import OAI.NumberTheory.Beal.Degree.Power
public import OAI.NumberTheory.Beal.LocalModel
public import OAI.NumberTheory.Beal.PowerPrice.Cost
public import OAI.NumberTheory.Beal.PowerPrice.PowerSensors
public import OAI.NumberTheory.Beal.ProbeCalculus.Definitions
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws
public import OAI.NumberTheory.Beal.ProbeCalculus.Sector
public import OAI.NumberTheory.Beal.ProbeCalculus.Series
public import OAI.NumberTheory.Beal.ProbeCalculus.TensorAction
public import OAI.NumberTheory.Beal.Profile.Definitions
public import OAI.NumberTheory.Beal.Profile.Rules
public import OAI.NumberTheory.Beal.Profile.Shape
public import OAI.NumberTheory.Beal.ScaledModel
public import OAI.NumberTheory.Beal.ScaledModel.Series
public import OAI.NumberTheory.Beal.Sensor.BaseReading
public import OAI.NumberTheory.Beal.Sensor.Bracket
public import OAI.NumberTheory.Beal.Sensor.Formula
public import OAI.NumberTheory.Beal.Sensor.Multiplexing
public import OAI.NumberTheory.Beal.Sensor.Parts
public import OAI.NumberTheory.Beal.Sensor.Phase
public import OAI.NumberTheory.Beal.Sensor.PowerSensors
public import OAI.NumberTheory.Beal.Sensor.Readings
public import OAI.NumberTheory.Beal.WindowPrice.Test
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import OAI.NumberTheory.Transcendence.Tensor.Price

/-! Identification of the full transcript with the sensor rig. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

variable [Fintype J] [Fintype D] [Finite X] [Nonempty X]
variable [Profiles]

theorem send_full (i : D) :
    R.send i (R.full i) =
      (L.win (P.win i).cut.I .id 0 (R.full i (P.core i))).read (R.mix i) := by
  refine Read.ext fun W x hx => ?_
  simp only [send, World.sees_finset_sup, World.sees_read (R.mix_typed i), hx,
    Finset.mem_univ, true_and, forall_true_left]
  exact (has_full_iff (P.win i).cut.partition_parts ⟨P.core i⟩ (R.radial_full i (P.core i))).symm

def signalBody (i : D) (k : L.ι) : Body (L.series.lab k) (R.Data k) :=
  (Leg.power (L.series.lab k) (R.sensed i k.1)).atSite (up (height S.h T))

variable [Bose]

theorem realizes_send (i : D) :
    (R.send i (R.full i)).Realizes (R.signalBody i) := by
  have hl : ∀ᶠ k in L.U, R.mix i k = fun x => L.red k (R.lifted i k x) :=
    (R.lift i).mono fun _ hk => funext fun x => (hk x).2.symm
  rw [send_full, Probe.read_congr (R.mix_typed i) hl]
  have hu := Eventually.of_forall (f := L.u.toFilter) (R.av_gauge i)
  have hx := (R.lift i).mono fun k hk => And.intro (R.typed_lifted i k) (fun x => (hk x).1)
  refine (L.realizes_hinge (t := height S.h T)
    (P.floorScore_pos S.pos R.ok.t_pos i) hu hx).congr ?_
  exact .of_forall fun k => by simp only [R.scaled i k, signalBody]

theorem cost_full :
    (R.transcript R.full).cost = outer L.u (LocalModel.U L.B) R.raw := by
  have h := R.realizes_base.sup (Read.realizes_finset_sup
    (d := Finset.univ) (fun i _ => R.realizes_send i))
  rw [transcript, h.cost, raw, Mux.raw, outer_mk]
  congr 1
  funext k
  rw [← add_assoc, add_comm (Body.tap ..), PowerPrice.Rig.absorb_tap]
  exact ((R.hardware k.1).cost_eq_power _ _ _ (fun i => R.sensed_integral i k.1)).symm

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
