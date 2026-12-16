module

public import OAI.NumberTheory.EffectiveVojta.PolynomialEncoding
public import Mathlib.Computability.Primrec.List

/-!
# Primitive recursive operations on polynomial codes

These are used to compile finite presentation data. In particular,
`offset` and `trunc` allow applying formulas that take blocks of arguments.
-/

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Poly

open Primrec

variable {F : Type} [Field F]

def add (p q : Poly) : Poly := p ++ q

theorem eval_add (p q : Poly) (β : F) (xs : List F) :
    (p.add q).eval β xs = p.eval β xs + q.eval β xs := by
  simp [add, Poly.eval]

def Xneg (i : ℕ) : Poly := [([i], [(-1, 1)])]

theorem eval_Xneg (i : ℕ) (β : F) (xs : List F) :
    (Xneg i).eval β xs = -(xs[i]?.getD 0) := by
  simp [Xneg, Poly.eval, Coeff.eval]

/-- Remove terms with a variable outside the first block. -/
def trunc (p : Poly) (n : ℕ) : Poly :=
  p.filter fun z => decide (∀ i ∈ z.1, i < n)

theorem eval_trunc (p : Poly) (β : F) (xs ys : List F) :
    (p.trunc xs.length).eval β (xs ++ ys) = p.eval β xs := by
  unfold trunc
  induction p with
  | nil => simp [eval_nil]
  | cons z p ih =>
    simp only [List.filter_cons, decide_eq_true_eq]
    split
    · rename_i h
      rw [eval_cons, eval_cons, ih]
      congr 3
      refine List.map_congr_left fun i hi => ?_
      rw [List.getElem?_append_left (h i hi)]
    · rename_i h
      push Not at h
      obtain ⟨i, hi, hle⟩ := h
      have hp : 0 ∈ z.1.map (fun j => xs[j]?.getD 0) :=
        List.mem_map.mpr ⟨i, hi, by simp [List.getElem?_eq_none hle]⟩
      rw [eval_cons, ih, List.prod_eq_zero hp, mul_zero, zero_add]

end OAI.NumberTheory.EffectiveVojta.Poly
