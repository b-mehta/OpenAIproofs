module

public import OAI.NumberTheory.Transcendence.Arith.Place.LocalGlobal
public import OAI.NumberTheory.Transcendence.Arith.Adele.Norm
public import Mathlib.NumberTheory.NumberField.ClassNumber

/-!
# Global norms and Galois groups

Diagonal compatibility for idele norms; norm by product over the group.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Filter Topology NumberField
open scoped RestrictedProduct Classical

variable {K : Type*} [Field K] [NumberField K]

namespace Idele

variable (K) {L : Type*} [Field L] [NumberField L] [Algebra K L]

lemma normMap_diag (y : Lˣ) :
    normMap (algebraMap K L) (diag y) = diag (Units.map (Algebra.norm K) y) :=
  ext (fun v => Place.prod_normMap v y)

end Idele
end OAI.NumberTheory.Transcendence.Arith
