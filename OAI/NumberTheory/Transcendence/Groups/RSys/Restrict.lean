module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import OAI.NumberTheory.Transcendence.Groups.RSys.Defs

/-!
# Restriction of slots, extension of fields

The functor `X.restrict L r` from systems over K with slots I to systems
over L with slots J, given K ≤ L and r : J → I. It preserves morphisms,
subobjects, tensor operations and subquotients; the group shrinks.
-/

@[expose] public section
noncomputable section

open Matrix
namespace OAI.NumberTheory.Transcendence.Groups

variable {K L : IntermediateField ℚ ℂ}

section

variable {X : Type} [HasSigma X]

lemma Fixes.weaken {σ : GalC} (h : Fixes σ L) (hKL : K ≤ L) : Fixes σ K :=
  fun x => h ⟨_, hKL x.prop⟩

lemma IsRationalPoint.weaken {x : X} (h : IsRationalPoint K x) (hKL : K ≤ L) :
    IsRationalPoint L x :=
  fun σ hσ => h σ (hσ.weaken hKL)

end

namespace RSys

variable {I J : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {X : RSys K I n} {Y : RSys K I m}

lemma IsHom.restrict {f : Matrix m n ℂ} (h : X.IsHom Y f)
    (hKL : K ≤ L) (r : J → I) :
    (X.restrict L r).IsHom (Y.restrict L r) f where
  rat := h.rat
  rat_dR := h.rat_dR.weaken hKL
  comm j := h.comm (r j)

lemma Subquotient.restrict (h : X.Subquotient Y)
    (hKL : K ≤ L) (r : J → I) :
    (X.restrict L r).Subquotient (Y.restrict L r) := by
  obtain ⟨u, Z, i, p, hi, hi', hp, hp'⟩ := h
  exact ⟨u, Z.restrict L r, i, p, hi.restrict hKL r, hi', hp.restrict hKL r, hp'⟩

lemma Pred.TensorClosed.pre_restrict {p : Pred L J} (h : p.TensorClosed)
    (hKL : K ≤ L) (r : J → I) :
    Pred.TensorClosed (K := K) (fun {_} _ _ X => p (X.restrict L r)) where
  unit := h.unit
  sum {_ _} _ _ _ _ {_ _} ha hb := h.sum ha hb
  tens {_ _} _ _ _ _ {_ _} ha hb := h.tens ha hb
  dual {_} _ _ {_} ha := h.dual ha
  subquotient {_ _} _ _ _ _ {_ _} hb hsub := h.subquotient hb (hsub.restrict hKL r)

lemma Pred.Generate.restrict {p : Pred K I} {q : Pred L J} (h : p.Generate X)
    (hKL : K ≤ L) (r : J → I)
    (hp : ∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n] ⦃A : RSys K I n⦄,
      p A → q.Generate (A.restrict L r)) :
    q.Generate (X.restrict L r) :=
  generate_le (fun _ _ _ _ ha => hp ha) (q.tensorClosed_generate.pre_restrict hKL r) _ _ _ _ h

end RSys

end OAI.NumberTheory.Transcendence.Groups
