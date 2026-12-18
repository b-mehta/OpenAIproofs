module

public import OAI.NumberTheory.Vojta.Geometry.WittTransition.JacobianPolynomial
import OAI.NumberTheory.Vojta.Geometry.Jacobian.WittRetraction
import OAI.NumberTheory.ABC.Witt.Basic
import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
import OAI.NumberTheory.ABC.Witt.Eval
import OAI.NumberTheory.ABC.Witt.WeightsSubst

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient
open OAI.NumberTheory.Transcendence.Arith MvPolynomial OAI.NumberTheory.ABC.Witt Filter

variable {I A : Type} (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ)

-- ambient variables: input, and one output tuple for each chart
open Sum (inl inr)

-- Equations of the graph, i.e. errors giving correction E/Z to each row.
-- Weighted cost allowance per row = indicator of that chart block plus error.
private lemma zEval {T : Type} [CommRing T] (x : I → ℤ) (g : MvPolynomial I ℤ) :
    aeval (fun i => (x i : T)) g = ↑(eval x g) := by
  rw [← aeval_eq_eval]
  exact (zmap (Int.castRingHom T) ..).symm

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient
