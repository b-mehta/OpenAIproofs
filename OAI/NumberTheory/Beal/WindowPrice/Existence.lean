module

public import OAI.NumberTheory.Beal.WindowPrice.ProtocolBounds
public import OAI.NumberTheory.Beal.WindowProtocol.Main
import OAI.NumberTheory.Beal.Gauss.Zoom
import OAI.NumberTheory.Transcendence.Arith.Place.Padic
public import OAI.NumberTheory.Beal.Bose.Gauss
public import OAI.NumberTheory.Beal.Cone.Costs
public import OAI.NumberTheory.Beal.Cone.Environment
public import OAI.NumberTheory.Beal.Degree.DegreeBound
public import OAI.NumberTheory.Beal.Gauss.System
public import OAI.NumberTheory.Beal.Gauss.Valid
public import OAI.NumberTheory.Beal.Profile.Rules
public import OAI.NumberTheory.Beal.Sensor.Formula
public import OAI.NumberTheory.Beal.WindowPrice.System
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs

set_option autoImplicit false
namespace OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith

public theorem from_inputs
    [Cone.Costs] [Degree.PenaltyTheory] [UnivBose] [Profiles]
    (g : Gauss.Existence) (h : SensorFormula)
    (K : Type) [Field K] [NumberField K] :
    Nonempty (System K) := by
  have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  obtain ⟨S, hs⟩ := g (algebraMap K (AlgebraicClosure K))
  obtain ⟨Z⟩ := Gauss.exists_zoom S
  let v : PPlace K 2 := Classical.ofNonempty
  exact exists_system_of_sheet Z v.val (Z.sheet hs h)

end OAI.NumberTheory.Beal.WindowPrice
