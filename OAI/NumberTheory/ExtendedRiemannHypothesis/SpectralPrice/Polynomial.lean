module

public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Labels
import Mathlib.LinearAlgebra.Lagrange

/-!
# Polynomial degeneration for TensorRate prices

Given a polynomial curve of tensors, if the tensors away from 0 come from
one tensor by local maps, the tensor at 0 also cannot cost more. This is
the special case of Zariski degeneration needed for `t:margdeg`. Interpolate
the nth tensor power from a polynomial number of nodes. The ordinary sum
inequality charges for the number of nodes logarithmically, hence costing
only o(n).
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice Filter

variable {K S X : Type} [Field K]

/-- Tensor power interpolation identity. -/
private theorem interpolate {I : Type} [Fintype I] [DecidableEq I]
    (v : I → K) (hv : Function.Injective v)
    (f : X → Polynomial K)
    (D : ℕ) (hd : ∀ x, (f x).natDegree ≤ D)
    (n : ℕ) (hn : n * D < Fintype.card I) :
    tpow (fun x => (f x).eval 0) n =
      ∑ i : I, fun y => tpow (fun x => (f x).eval (v i)) n y *
        (Lagrange.basis Finset.univ v i).eval 0 := by
  funext y
  let p := ∏ j, f (y j)
  have hpd : p.natDegree ≤ n * D := by
    calc
      _ ≤ ∑ j, (f (y j)).natDegree := Polynomial.natDegree_prod_le ..
      _ ≤ ∑ _ : Fin n, D := Finset.sum_le_sum (fun _ _ => hd _)
      _ = _ := by simp
  have hp : p.degree < (Finset.univ : Finset I).card := by
    apply Polynomial.degree_le_natDegree.trans_lt
    rw [Finset.card_univ]
    exact_mod_cast hpd.trans_lt hn
  have e := congrArg (Polynomial.eval 0) (Lagrange.eq_interpolate hv.injOn hp)
  simpa only [p, Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_prod, tpow_apply, Finset.sum_apply] using e

/-- Polynomial degeneration cannot increase price. -/
public theorem polynomial_curve [Finite X]
    (p : Price K S) (u : Obj K S) (M : Layout S X) (f : X → Polynomial K)
    (hf : {t | u.Res (Raw.of M (fun x => (f x).eval t)).obj}.Infinite)
    (hz : (Raw.of M (fun x => (f x).eval 0)).obj ≠ 0) :
    u ≠ 0 ∧ p (Raw.of M (fun x => (f x).eval 0)).obj ≤ p u := by
  let := Fintype.ofFinite X
  let g := (Subtype.val : M.finite_supp.toFinset → S)
  have hw := p.width_nonneg g
  let r (t : K) := Raw.of M (fun x => (f x).eval t)
  suffices h : ∀ ε > (0 : ℝ), u ≠ 0 ∧ p (r 0).obj ≤ p u + (p.width g + 1) * ε from
    ⟨(h 1 one_pos).1, le_of_forall_pos_le_add fun ε he => by
      simpa [field] using (h (ε / (p.width g + 1)) (by positivity)).2⟩
  intro ε he
  let D := Finset.univ.sup (fun x => (f x).natDegree)
  obtain ⟨n, hn, hbits⟩ := ((eventually_gt_atTop D).and (eventually_bits_types (Fin 2) he)).exists
  let I := Fin 2 → Fin (n + 1)
  let v := (Encodable.encode' I).trans ((hf.natEmbedding _).trans (Function.Embedding.subtype _))
  let t (i : I) y := tpow (fun x => (f x).eval (v i)) n y * (Lagrange.basis Finset.univ v i).eval 0
  have e : (Raw.of (M.pow n) (∑ i, t i)).obj = (r 0).obj ^ n := (interpolate v v.injective f D
    (fun x => Finset.le_sup (f := fun x => (f x).natDegree) (Finset.mem_univ x)) n
    (by simpa [I] using (show n * D < (n + 1) ^ 2 by nlinarith)) : _ = ∑ i, t i) ▸ (r 0).power_obj n
  obtain ⟨i, hi, hp⟩ := p.sum_hit _ t g ((M.supp_pow n).trans (by simp [g])) (e ▸ pow_ne_zero _ hz)
  have hri : (u ^ n).Res (Raw.of (M.pow n) (t i)).obj :=
    ((hf.natEmbedding _ (Encodable.encode i)).2.pow n).trans
    ((r (v i)).power_obj n ▸ Obj.res_obj.mpr (Layout.res_mul _ ((M.pow n).pure_const _)))
  exact ⟨fun h => hri.ne hi (by rw [h, zero_pow (by omega)]),
    by nlinarith [p.res hri, mul_le_mul_of_nonneg_left hbits hw, p.pow u n, bits_nonneg I,
      e ▸ hp, p.pow (r 0).obj n, (by exact_mod_cast hn.pos : (0 : ℝ) < n)]⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice
