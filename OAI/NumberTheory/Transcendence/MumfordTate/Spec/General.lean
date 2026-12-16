module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Statement
import Mathlib.Data.Finsupp.Encodable
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Very general embeddings
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Function

variable {K : Type} [Field K] [CharZero K]
variable {r : ℕ}
local notation "P" => MvPolynomial (Fin r) ℂ


local instance countable_Mv {ι : Type*} [Countable ι] : Countable (MvPolynomial ι ℚ) :=
  AddMonoidAlgebra.coeffEquiv.injective.countable

lemma dense_avoid {E : Set P} (hc : E.Countable) (h : 0 ∉ E) :
    Dense {x | Avoid E x} := by
  have := hc.to_subtype
  let s (p : E) := {x | p.val.eval x ≠ 0}
  refine (dense_iInter_of_isOpen (f := s)
    (fun p => isOpen_ne_fun p.val.continuous_eval continuous_const)
    (fun p => ?_)).mono (fun x hx q hq => Set.mem_iInter.mp hx ⟨q, hq⟩)
  rw [dense_iff_inter_open]
  rintro U ho ⟨x, hx⟩
  obtain ⟨ε, he, hu⟩ := Metric.isOpen_iff.mp ho _ hx
  rw [ball_pi x he] at hu
  by_contra hn
  have eq : p.val = 0 := by
    refine MvPolynomial.funext_set (fun i => Metric.ball (x i) ε)
      (fun i => infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ he)) (fun y hy => ?_)
    rw [map_zero]
    exact not_not.mp (fun ne => hn ⟨y, hu hy, ne⟩)
  exact h (eq ▸ p.prop)


/-- Generic predicate on affine space. -/
def Most (p : (Fin r → ℂ) → Prop) : Prop :=
  ∃ E : Set P, E.Countable ∧ 0 ∉ E ∧ ∀ x, Avoid E x → p x

namespace Most

variable {p q : (Fin r → ℂ) → Prop}

lemma mono (h : Most p) (g : ∀ x, p x → q x) : Most q := by
  obtain ⟨_, hc, h0, hp⟩ := h
  exact ⟨_, hc, h0, fun x hx => g x (hp x hx)⟩

lemma of_all (h : ∀ x, p x) : Most p :=
  ⟨∅, Set.countable_empty, Set.notMem_empty _, fun x _ => h x⟩

lemma eval_ne {f : P} (hf : f ≠ 0) : Most (fun x => f.eval x ≠ 0) :=
  ⟨{f}, Set.countable_singleton _, hf.symm, fun _ h => h _ rfl⟩

lemma all {ι : Sort*} [Countable ι] {p : ι → (Fin r → ℂ) → Prop}
    (h : ∀ i, Most (p i)) : Most (fun x => ∀ i, p i x) := by
  choose E hc h0 hp using h
  exact ⟨_, Set.countable_iUnion hc, fun e => by obtain ⟨i, hi⟩ := Set.mem_iUnion.mp e; exact h0 i hi,
    fun x hx i => hp i x (fun _ hf => hx _ (Set.mem_iUnion_of_mem i hf))⟩

lemma ai : Most (fun x : Fin r → ℂ => AlgebraicIndependent ℚ x) := by
  simp_rw [algebraicIndependent_iff]
  apply all
  intro p
  by_cases hp : p = 0
  · exact of_all fun _ _ => hp
  have hm : p.map (algebraMap ℚ ℂ) ≠ 0 := by
    rw [← map_zero (MvPolynomial.map (algebraMap ℚ ℂ))]
    exact (MvPolynomial.map_injective _ (algebraMap ℚ ℂ).injective).ne hp
  apply mono (eval_ne hm)
  intro x hx e
  rw [MvPolynomial.eval_map] at hx
  exact (hx e).elim

end Most

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
