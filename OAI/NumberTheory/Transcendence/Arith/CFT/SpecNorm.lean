module

public import OAI.NumberTheory.Transcendence.Arith.Adele.Norm

/-! Interface for the cyclic lower norm bound. -/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.Arith.CFT

structure NormBoundAt (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] : Prop where
  isOpen : IsOpen ((Idele.normMap (algebraMap K L)).range : Set (Idele K))
  index [IsCyclic Gal(L/K)] :
    let k := ((Idele.diag (K := K)).range ⊔
      (Idele.normMap (algebraMap K L)).range).index
    k ≠ 0 ∧ Module.finrank K L ∣ k

def NormBound : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L], NormBoundAt K L

end OAI.NumberTheory.Transcendence.Arith.CFT
