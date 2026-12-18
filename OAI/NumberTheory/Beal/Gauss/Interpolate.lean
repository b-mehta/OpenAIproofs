module

public import OAI.NumberTheory.Beal.Gauss.Lift
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Defs
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft
public import OAI.NumberTheory.Transcendence.Tensor.Flat.Defs
public import OAI.NumberTheory.Transcendence.Tensor.Layout
public import OAI.NumberTheory.Transcendence.Tensor.Price

section
-- merged from OAI.NumberTheory.Beal.Gauss.Generic

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Filter Topology Set

private theorem generic {X I : Type} [TopologicalSpace X] {f : I → X} (hf : DenseRange f)
    (x : X) :
    ∃ u : Ultrafilter I, Tendsto f u (𝓝 x) ∧
      ∀ s, IsOpen s → Dense s → ∀ᶠ i in u, f i ∈ s := by
  let l : Filter I := {
    sets := {p | ∃ s t, IsOpen s ∧ Dense s ∧ IsOpen t ∧ x ∈ t ∧
      ∀ i, f i ∈ s → f i ∈ t → i ∈ p}
    univ_sets := ⟨univ,univ,isOpen_univ,dense_univ,isOpen_univ,trivial,fun _ _ _ => trivial⟩
    sets_of_superset := by
      rintro _ _ ⟨s,t,a,b,c,d,e⟩ h
      exact ⟨s,t,a,b,c,d,fun i hs ht => h (e i hs ht)⟩
    inter_sets := by
      rintro _ _ ⟨s,t,a,b,c,d,e⟩ ⟨s',t',a',b',c',d',e'⟩
      exact ⟨s ∩ s', t ∩ t', a.inter a', b.inter_of_isOpen_left b' a, c.inter c',
        ⟨d,d'⟩, fun i hs ht => ⟨e i hs.1 ht.1, e' i hs.2 ht.2⟩⟩
  }
  have : l.NeBot := by
    rw [neBot_iff, Ne, ← empty_mem_iff_bot]
    rintro ⟨s,t,a,b,c,d,e⟩
    obtain ⟨i,ht,hs⟩ := hf.exists_mem_open (c.inter a) (b.inter_open_nonempty _ c ⟨x,d⟩)
    exact e i hs ht
  refine ⟨Ultrafilter.of l, ?_, ?_⟩
  · intro s hs
    rw [mem_map]
    obtain ⟨t,ht,ho,hx⟩ := mem_nhds_iff.mp hs
    exact Ultrafilter.of_le l ⟨univ,t,isOpen_univ,dense_univ,ho,hx,fun _ _ h => ht h⟩
  · intro s ho hd
    exact Ultrafilter.of_le l ⟨s,univ,ho,hd,isOpen_univ,trivial,fun _ h _ => h⟩

variable {ν ι : Type}

private theorem dense_neq {d d' : ν →₀ ℕ} (hne : d ≠ d') (c c' : ℝ)
    {e : ν → ι} (he : Function.Injective e) :
    Dense {x | wt d (x ∘ e) + c ≠ wt d' (x ∘ e) + c'} := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, d j ≠ d' j := by
    by_contra! h
    exact hne (Finsupp.ext h)
  let y : ι → ℝ := fun i => if e j = i then 1 else 0
  have hy (d : ν →₀ ℕ) : wt d (y ∘ e) = d j := by
    simp [wt, y, he.eq_iff, mul_ite, Finsupp.sum_ite_eq]
    intro hz; simp [hz]
  apply dense_iff_inter_open.mpr
  rintro s hs ⟨x,hx⟩
  by_cases h : wt d (x ∘ e) + c = wt d' (x ∘ e) + c'
  · have hlim : Tendsto (fun t : ℝ => x + t • y) (𝓝[>] 0) (𝓝 x) := by
      have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
      simpa using ((h.smul_const y).const_add x)
    obtain ⟨t,ht,hts⟩ := ((eventually_mem_nhdsWithin).and (hlim.eventually (hs.mem_nhds hx))).exists
    refine ⟨x + t • y,hts,?_⟩
    change wt d (x ∘ e + t • (y ∘ e)) + c ≠ wt d' (x ∘ e + t • (y ∘ e)) + c'
    simp only [map_add,map_smul,hy,smul_eq_mul]
    rw [add_right_comm _ (t * (d j : ℝ)), add_right_comm _ (t * (d' j : ℝ)), h]
    simp [(show 0 < t from ht).ne', hj]
  exact ⟨x,hx,h⟩

variable {A : Type} [Field A] {I : Type}

public structure Orthogonal (v : AbsoluteValue A ℝ) (u : Filter I)
    (x : I → ν → A) (w : ν → ℝ) : Prop where
  variable_lim (j : ν) : Tendsto (fun i => v (x i j)) u (𝓝 (Real.exp (w j)))
  mon_lim (d : ν →₀ ℕ) : Tendsto (fun i => v (mon d (x i))) u (𝓝 (Real.exp (wt d w)))
  dom (D : Finset (ν →₀ ℕ)) (a : D → A) (d : D)
      (c : ℝ) (hc : c < Real.exp (wt d w) * v (a d)) :
    ∀ᶠ i in u, c < v (∑ t, mon t.val (x i) * a t)

public theorem orthogonal_eval (v : AbsoluteValue A ℝ) (hv : IsNonarchimedean v)
    (hd : DenseRange (fun a : Aˣ => Real.log (v a))) (w : ι → ℝ) :
    ∃ u : Ultrafilter (ι → Aˣ),
      ∀ {ν : Type} (e : ν → ι), Function.Injective e →
        Orthogonal v u (fun (i : ι → Aˣ) j => i (e j)) (w ∘ e) := by
  let f (i : ι → Aˣ) (j : ι) := Real.log (v (i j))
  have df : DenseRange f := DenseRange.piMap (fun _ => hd)
  obtain ⟨u,hu,hgen⟩ := generic df w
  refine ⟨u, ?_⟩
  intro ν e he
  let r (x : ι → ℝ) := x ∘ e
  have cr : Continuous r := continuous_pi fun j => continuous_apply _
  let x (i : ι → Aˣ) (j : ν) : A := i (e j)
  have val (i j) : v (x i j) = Real.exp (r (f i) j) :=
    (Real.exp_log (v.pos (i _).ne_zero)).symm
  have hlim (d : ν →₀ ℕ) :
      Tendsto (fun i => v (mon d (x i))) u (𝓝 (Real.exp (wt d (r w)))) :=
    (((continuous_wt d).tendsto _).comp ((cr.tendsto w).comp hu)).rexp.congr
      (fun i => (mon_radius (val i) d).symm)
  refine ⟨fun j => ((tendsto_pi_nhds.mp ((cr.tendsto w).comp hu)) j).rexp.congr
    (fun i => (val i j).symm), hlim, ?_⟩
  intro D a d c hc
  let term i (t : D) := mon t.val (x i) * a t
  rcases lt_or_ge c 0 with hneg | hnon
  · exact Eventually.of_forall fun _ => hneg.trans_le (v.nonneg _)
  have low : ∀ᶠ i in u, c < v (term i d) := by
    simp only [term,map_mul]
    exact (((hlim d.val).mul_const (v (a d)))).eventually (lt_mem_nhds hc)
  have dist (t s : D) : ∀ᶠ i in u, t ≠ s → 0 < v (term i t) → v (term i t) ≠ v (term i s) := by
    by_cases h : t = s
    · simp [h]
    let g (t : D) (y : ι → ℝ) := wt t.val (r y) + Real.log (v (a t))
    have cg (t) : Continuous (g t) := ((continuous_wt t.val).comp cr).add continuous_const
    have log (t i) (hp : 0 < v (term i t)) : Real.log (v (term i t)) = g t (f i) := by
      simp only [term,map_mul,mon_radius (val i)] at hp ⊢
      rw [Real.log_mul (left_ne_zero_of_mul hp.ne') (right_ne_zero_of_mul hp.ne'), Real.log_exp]
    filter_upwards [hgen _ (isOpen_ne_fun (cg t) (cg s))
      (dense_neq (Subtype.val_injective.ne h) _ _ he)] with i hi _ hp eq
    apply hi
    rw [← log _ _ hp, eq, log _ _ (eq ▸ hp)]
  have : Nonempty ↥D := ⟨d⟩
  filter_upwards [low,eventually_all.mpr (fun t => eventually_all.mpr (dist t))]
    with i hi hdist
  obtain ⟨t,ht⟩ := Finite.exists_max (fun t => v (term i t))
  have hp : 0 < v (term i t) := (hnon.trans_lt hi).trans_le (ht d)
  change c < v (∑ t, term i t)
  rw [hv.apply_sum_eq_of_lt (term i) v.map_neg (Finset.mem_univ t)
    (fun s _ h => lt_of_le_of_ne (ht s) (hdist t s h.symm hp).symm)]
  exact hi.trans_le (ht d)

end OAI.NumberTheory.Beal.Gauss
end

end

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Filter Topology Matrix

variable {A : Type} [Field A] {v : AbsoluteValue A ℝ}

section
variable {D : Type} [Fintype D] [DecidableEq D]

private theorem det_row {M : Matrix D D A} (h : IsUnit M.det)
    (d : D) (x : D → A) :
    (M.updateRow d x).det = (∑ k, x k * M⁻¹ k d) * M.det := by
  let c := x ᵥ* M⁻¹
  have hc : ∑ k, c k • M k = x := by
    have h1 : c ᵥ* M = x := by
      unfold c
      rw [vecMul_vecMul, nonsing_inv_mul _ h, vecMul_one]
    exact Eq.trans (funext fun _ => Finset.sum_apply _ _ _) h1
  exact (congrArg (fun y => (M.updateRow d y).det) hc.symm).trans
    (M.det_updateRow_sum d c)

private theorem matrix {S : Set (D → A)} {r : D → ℝ} (hr : ∀ d, 0 < r d)
    {C : ℝ} (hb : ∀ x ∈ S, ∀ d, v (x d) ≤ C)
    (h : ∀ a : D → A, ∀ d c, c < r d * v (a d) → ∃ x ∈ S, c < v (∑ k, x k * a k))
    {t : ℝ} (ht : 1 < t) :
    ∃ M : Matrix D D A, (∀ j, M j ∈ S) ∧ IsUnit M.det ∧
      ∀ d j, r d * v (M⁻¹ d j) ≤ t := by
  have seed (s : Finset D) : ∃ M : Matrix D D A, IsUnit M.det ∧ ∀ j ∈ s, M j ∈ S := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert j s _ ih =>
      obtain ⟨M,hd,hrw⟩ := ih
      obtain ⟨d,hn⟩ : ∃ d, M⁻¹ d j ≠ 0 := by
        by_contra! hz
        have e := congrArg (fun m : Matrix D D A => m j j) (mul_nonsing_inv M hd)
        simp [Matrix.mul_apply,hz] at e
      obtain ⟨x,hx,hpos⟩ := h (fun k => M⁻¹ k j) d 0 (mul_pos (hr d) (v.pos hn))
      refine ⟨M.updateRow j x, ?_, ?_⟩
      · rw [det_row hd]
        exact (isUnit_iff_ne_zero.mpr (fun e => hpos.ne' (v.eq_zero.mpr e))).mul hd
      · intro k hk
        by_cases e : k = j
        · rw [e, updateRow_self]
          exact hx
        rw [updateRow_ne e]
        exact hrw _ ((Finset.mem_insert.mp hk).resolve_left e)
  let R := (fun M : Matrix D D A => v M.det) '' {M | ∀ j, M j ∈ S}
  have b : BddAbove R :=
    ⟨_, by rintro _ ⟨M,hM,rfl⟩; exact det_le (fun i => hb _ (hM i))⟩
  have hstart : ∃ a ∈ R, 0 < a := by
    obtain ⟨M,hd,hM⟩ := seed Finset.univ
    exact ⟨_,⟨M, fun j => hM j (Finset.mem_univ _),rfl⟩,v.pos hd.ne_zero⟩
  obtain ⟨a,ha,hpos⟩ := hstart
  have hp : 0 < sSup R := hpos.trans_le (le_csSup b ha)
  obtain ⟨_,⟨M,hM,rfl⟩,hm⟩ := exists_lt_of_lt_csSup ⟨a,ha⟩ (div_lt_self hp ht)
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hd : IsUnit M.det := isUnit_iff_ne_zero.mpr (fun e =>
    ((div_pos hp ht0).trans hm).ne' (v.eq_zero.mpr e))
  refine ⟨M,hM,hd,fun d j => ?_⟩
  by_contra! ht'
  obtain ⟨x,hx,hpos⟩ := h (fun k => M⁻¹ k j) d t ht'
  have hle : v (M.updateRow j x).det ≤ sSup R := by
    apply le_csSup b
    refine ⟨_, ?_, rfl⟩
    intro k
    by_cases e : k = j
    · rw [e,updateRow_self]
      exact hx
    rw [updateRow_ne e]
    exact hM k
  rw [det_row hd, map_mul] at hle
  exact ((div_lt_iff₀' ht0).mp hm).not_ge
    ((mul_le_mul_of_nonneg_right hpos.le (v.nonneg _)).trans hle)

end

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {ν I X : Type} {u : Filter I} {x : I → ν → A} {w : ν → ℝ}

public theorem Orthogonal.interpolate [Finite X] [u.NeBot]
    (h : Orthogonal v u x w) (p : PlanePrice v)
    {L : Layout Plane X} {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {P : X → MvPolynomial ν A} {D : Finset (ν →₀ ℕ)} (hD : ∀ z, (P z).support ⊆ D)
    {d} (hd : coeff P d ≠ 0)
    {b : ℝ} (hb : Tendsto (fun i => p.real L (MvPolynomial.eval (x i) ∘ P)) u (𝓝 b)) :
    p.real L (coeff P d) + wt d w ≤ b + Flat.width s * Real.log D.card := by
  classical
  let d' : D := ⟨d, coeff_mem hD hd⟩
  let r (k : D) := Real.exp (wt k.val w)
  let row i (k : D) := mon k.val (x i)
  let T i := MvPolynomial.eval (x i) ∘ P
  obtain ⟨C,hC⟩ := (Set.finite_range r).bddAbove
  have he : ∀ᶠ i in u, ∀ k, v (row i k) ≤ C + 1 :=
    eventually_all.mpr fun k => (h.mon_lim k.val).eventually
      (ge_mem_nhds (lt_of_le_of_lt (hC ⟨k,rfl⟩) (lt_add_one C)))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let S := row '' {i | (∀ k, v (row i k) ≤ C + 1) ∧ p.real L (T i) ≤ b + ε/2}
  have hdom : ∀ a : D → A, ∀ d c, c < r d * v (a d) → ∃ y ∈ S, c < v (∑ k, y k * a k) := by
    intro a d c hc
    obtain ⟨i,⟨h1,h2⟩,h3⟩ := ((he.and
      (hb.eventually (ge_mem_nhds (lt_add_of_pos_right b (half_pos hε))))).and
      (h.dom D a d c hc)).exists
    exact ⟨_,⟨i,⟨h1,h2⟩,rfl⟩,h3⟩
  obtain ⟨M,hM,hdet,hinv⟩ := matrix (fun _ => Real.exp_pos _)
    (by rintro _ ⟨i,⟨h1,_⟩,rfl⟩; exact h1) hdom (Real.one_lt_exp_iff.mpr (half_pos hε))
  choose i hi hr using hM
  have recon : coeff P d = ∑ j, M⁻¹ d' j • T (i j) := by
    funext z
    rw [Finset.sum_apply]
    have hm : (fun j => T (i j) z) = M *ᵥ (fun k => (P z).coeff k.val) := by
      funext j
      rw [mulVec, ← hr j]
      exact expand (hD z) (RingHom.id _) _
    change (P z).coeff d = (M⁻¹ *ᵥ (fun j => T (i j) z)) d'
    rw [hm,mulVec_mulVec,nonsing_inv_mul _ hdet,one_mulVec]
  have bound : p.real L (coeff P d) ≤
      (ε/2 - wt d w + (b + ε/2)) + Flat.width s * Real.log (Fintype.card D) := by
    rw [← WithBot.coe_le_coe, ← p.val_eq_real _ hd, recon, WithBot.coe_add]
    refine p.val_sum_le hs hL (fun j => ?_)
    rw [p.val_smul, WithBot.coe_add]
    refine add_le_add ?_ ((p.val_le_real _ _).trans (WithBot.coe_le_coe.mpr (hi j).2))
    rw [← logBot_exp, Real.exp_sub]
    exact logBot_mono (v.nonneg _)
      ((le_div_iff₀' (Real.exp_pos _)).mpr (hinv d' j))
  rw [Fintype.card_coe] at bound
  linarith only [bound]

end OAI.NumberTheory.Beal.Gauss
