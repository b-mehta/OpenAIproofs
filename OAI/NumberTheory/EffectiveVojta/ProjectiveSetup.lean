module

public import OAI.NumberTheory.EffectiveVojta.Problem
import OAI.NumberTheory.Vojta.Comparison.GeneralType

/-!
# Projective input data

On a projective variety the identity serves as the modification. Transporting
a height presentation along a bundle isomorphism preserves the generating sections.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta

namespace OAI.NumberTheory.EffectiveVojta

variable {K : Type} [Field K] {X Y : Scheme.{0}} {π : X ⟶ sp K}

theorem isProper_of_projective (h : OAI.NumberTheory.Vojta.Projective π) : IsProper π :=
  have := (Comparison.projective_iff _).mp h
  IsProjective.isProper π

theorem Problem.properY (P : Problem) : IsProper (P.f ≫ P.π) :=
  isProper_of_projective P.projective

theorem Problem.proper_f (P : Problem) : IsProper P.f :=
  have := P.properY
  have := P.proper
  IsProper.of_comp P.f P.π

end OAI.NumberTheory.EffectiveVojta
