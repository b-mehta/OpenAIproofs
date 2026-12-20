module

public import OAI.NumberTheory.Beal.Degree.Gain
public import OAI.NumberTheory.Beal.Degree.Determinant
import OAI.NumberTheory.Beal.Degree.Interpolation
import OAI.NumberTheory.Beal.Degree.Multinomial
public import OAI.Combinatorics.WeakComposition
public import OAI.NumberTheory.Beal.Degree.SingularValues
public import OAI.NumberTheory.Beal.Cone.AtSite
public import OAI.NumberTheory.Beal.Cone.Costs
public import OAI.NumberTheory.Beal.Cone.Leg
public import OAI.NumberTheory.Beal.Cone.Price
public import OAI.NumberTheory.Beal.Cone.PriceModel
public import OAI.NumberTheory.Beal.Degree.Power
public import OAI.NumberTheory.Beal.Cone.Projection
public import OAI.NumberTheory.Beal.Cone.Environment
public import OAI.NumberTheory.Beal.Cone.Sector
public import OAI.NumberTheory.Beal.Degree.LegSum
public import OAI.NumberTheory.Beal.LocalModel
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Defs
public import OAI.NumberTheory.Transcendence.Tensor.Price
public import Mathlib.Algebra.Order.Module.Field
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Topology.Algebra.Ring.Real
public import OAI.NumberTheory.Beal.Asymptotic.Iteration
import Mathlib.Analysis.Calculus.Deriv.Slope
public import OAI.NumberTheory.Beal.Asymptotic
public import OAI.NumberTheory.Beal.Bose.Cost
public import OAI.NumberTheory.Beal.Degree.DegreeBound

attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

section
-- merged from OAI.NumberTheory.Beal.Degree.Span

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Degree

open OAI.Combinatorics
open Matrix Real

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}
variable {I : Type} {n : ℕ} {S : Subring K}

/-- Tuples of isometries with entries in the stage ring.
We don't require the inverse entries to be in the ring. -/
def Mixes (v : AbsoluteValue K ℝ) (S : Subring K) (G : I → GL (Fin n) K) : Prop :=
  ∀ i, Iso v (G i) ∧ ∀ a b, G i a b ∈ S

abbrev Mixers (v : AbsoluteValue K ℝ) (S : Subring K) (I : Type) (n : ℕ) :=
  {G : I → GL (Fin n) K // Mixes v S G}

theorem Mixes.mul {G H : I → GL (Fin n) K}
    (hg : Mixes v S G) (hv : IsNonarchimedean v) (hh : Mixes v S H) :
    Mixes v S (G * H) :=
  fun i => ⟨(hg i).1.mul hv (hh i).1, fun _ _ => by
    rw [Pi.mul_apply, Units.val_mul, Matrix.mul_apply]
    exact S.sum_mem (fun _ _ => S.mul_mem ((hg i).2 ..) ((hh i).2 ..))⟩

private theorem mat_mem (A : Matrix (Fin n) (Fin n) K) (ha : ∀ a b, A a b ∈ S)
    (d : ℕ) (a b : WeakComposition n d) : Homog.mat d A a b ∈ S := by
  let B : Matrix (Fin n) (Fin n) S := of fun i j => ⟨A i j, ha i j⟩
  change Homog.mat d (B.map S.subtype) a b ∈ S
  rw [← Homog.mat_map, Matrix.map_apply]
  exact (Homog.mat d B a b).property

theorem rep_iso [Fintype I] [DecidableEq I] (O : Subring K)
    (ho : ∀ x, x ∈ O ↔ v x ≤ 1)
    (d : I → ℕ) (G : I → GL (Fin n) K) (hg : ∀ i, Iso v (G i)) :
    Iso v (rep d G) := by
  have h (H : I → GL (Fin n) K) (hh : ∀ i, Size v (H i) 1) : Size v (rep d H) 1 := by
    intro a b
    rw [← ho, rep_apply]
    exact O.prod_mem (fun i _ => mat_mem _ (fun p q => (ho _).mpr (hh i p q)) _ _ _)
  refine ⟨h G (fun i => (hg i).1), ?_⟩
  rw [← map_inv]
  exact h _ (fun i => (hg i).2)

/-! ## Matrices for hub transitions -/

private theorem mixes_involution (hs : ∀ x ∈ S, v x ≤ 1)
    (A : Matrix (Fin n) (Fin n) K) (ha : A*A = 1) (hm : ∀ i j, A i j ∈ S) :
    ∃ G : Mixers v S I n, ∀ i, (G.val i).val = A := by
  let U : GL (Fin n) K := ⟨A,A,ha,ha⟩
  have h : Size v U 1 := fun i j => hs _ (hm i j)
  exact ⟨⟨fun _ => U, fun _ => ⟨⟨h,h⟩,hm⟩⟩, fun _ => rfl⟩

private theorem hub_actions [NeZero n] (hs : ∀ x ∈ S, v x ≤ 1) :
    ∃ G H : Mixers v S I n, (∀ i a, G.val i a 0 = 1) ∧ (∀ i a, H.val i 0 a = 1) := by
  let A : Matrix (Fin n) (Fin n) K :=
    of fun i j =>
      (if 0 = j then 1 + (if i = 0 then 1 else 0) else 0) - (if i = j then 1 else 0)
  have am i j : A i j ∈ S := by
    simp only [A, of_apply]
    apply S.sub_mem
    · split
      · apply S.add_mem S.one_mem
        split <;> simp
      · exact S.zero_mem
    · split <;> simp
  have aa : A*A = 1 := by
    have row j : A 0 j = if 0 = j then 1 else 0 := by by_cases h : 0 = j <;> simp [A,h]
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    conv_lhs => enter [2,k,1]; unfold A; rw [of_apply]
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, one_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [row]
    simp [A]
  have col i : A i 0 = 1 := by simp [A]
  obtain ⟨G,hg⟩ := mixes_involution (I := I) hs A aa am
  obtain ⟨H,hh⟩ := mixes_involution (I := I) hs Aᵀ
    (by rw [← transpose_mul, aa, transpose_one]) (fun _ _ => am ..)
  exact ⟨G,H,by simp [hg,col], by simp [hh,col]⟩

private theorem diag_action (hv : IsNonarchimedean v)
    (x : I → Fin n → K) (hx : ∀ i j, x i j ∈ S ∧ v (x i j) = 1) :
    ∃ G : Mixers v S I n, ∀ i, (G.val i).val = diagonal (x i) := by
  let D i := dia fun j => Units.mk0 (x i j) (v.pos_iff.mp (by rw [(hx i j).2]; norm_num))
  have hd i : (D i).val = diagonal (x i) := rfl
  refine ⟨⟨D,fun i => ⟨Iso.mk hv ?_ ?_, ?_⟩⟩,hd⟩
  · intro j k
    rw [hd, diagonal_apply]
    split
    · exact (hx i j).2.le
    · simp
  · rw [hd, det_diagonal, map_prod]
    exact Finset.prod_eq_one fun j _ => (hx i j).2
  · intro j k
    rw [hd, diagonal_apply]
    split
    · exact (hx i j).1
    · exact S.zero_mem

variable [Fintype I] [DecidableEq I]
variable (hv : IsNonarchimedean v)
variable (hs : ∀ x ∈ S, v x ≤ 1)
variable {a : ℝ} (ha : 0 < a) (hu : ∃ uniformizer ∈ S, v uniformizer = exp (-a))
variable (d : I → ℕ)

include hv hs ha hu

private theorem select (c : Keys n d → K) {b : ℝ}
    (hc : ∀ (G : I → GL (Fin n) K) (w : Keys n d → K), Mixes v S G →
      (rep d G).val = diagonal w → v (∑ i, c i * w i) ≤ exp b)
    (m : Keys n d) :
    v (c m) ≤ exp (b + 2*a*∑ i, (d i:ℝ)) := by
  rw [← Nat.cast_sum]
  refine interpolate hv hs ha hu (fun i (j : I × Fin n) => (i j.1).val j.2)
    ?_ _ ?_ c ?_ m
  · intro i k h
    exact funext fun j => Subtype.ext (funext fun l => congrFun h (j,l))
  · intro i
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ => (i j).property
  · intro x hx
    obtain ⟨G,hg⟩ := diag_action hv (fun i j => x (i,j)) (fun i j => hx (i,j))
    simp_rw [Fintype.prod_prod_type]
    exact hc _ _ G.property (rep_diagonal d _ _ hg)

private theorem pick
    (z : Keys n d → Keys n d → K) {b : ℝ}
    (hz : ∀ G : Mixers v S I n, v (∑ i, ∑ j, z i j * rep d G.val i j) ≤ exp b)
    (m l h : Keys n d) (G H : Mixers v S I n) :
    v (z m l * (rep d G.val m h * rep d H.val h l)) ≤ exp (b + 6*a*∑ i, (d i:ℝ)) := by
  let δ := 2*a*∑ i, (d i:ℝ)
  have row F (hf : Mixes v S F) :
      v (∑ j, z m j * rep d F m j) ≤ exp (b + δ) := by
    refine select hv hs ha hu d (fun i => ∑ j, z i j * rep d F i j) ?_ m
    intro D w hd he
    apply le_trans _ (hz ⟨_, hd.mul hv hf⟩)
    dsimp only
    rw [map_mul, Units.val_mul, he]
    refine le_of_eq (congrArg v (Finset.sum_congr rfl fun i _ => ?_))
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [diagonal_mul, mul_assoc, mul_comm (w i)]
  have col F (hf : Mixes v S F) :
      v (z m l * rep d F m l) ≤ exp (b + δ + δ) := by
    refine select hv hs ha hu d (fun j => z m j * rep d F m j) ?_ l
    intro D w hd he
    apply le_trans _ (row _ (hf.mul hv hd))
    rw [map_mul, Units.val_mul, he]
    simp [mul_assoc]
  rw [show b + 6*a*∑ i, (d i:ℝ) = b + δ + δ + δ by unfold δ; ring]
  refine select hv hs ha hu d (fun i => z m l * (rep d G.val m i * rep d H.val i l)) ?_ h
  intro D w hd he
  apply le_trans _ (col _ (G.property.mul hv (hd.mul hv H.property)))
  rw [map_mul (rep d), map_mul (rep d), Units.val_mul, Units.val_mul, he, Matrix.mul_apply, Finset.mul_sum]
  refine le_of_eq (congrArg v (Finset.sum_congr rfl fun i _ => ?_))
  rw [diagonal_mul]
  ring

theorem rep_span [CharZero K] [NeZero n] {p : ℕ} (hp : p.Prime) (hl : v p < 1)
    {t : ℝ} (ht : 0 < t) :
    SpanTest v (fun G : Mixers v S I n => rep d G.val)
      (∑ i, (6*a*d i - (n*t + d i / t) * log (v p))) := by
  intro z b hz m l
  obtain ⟨G,H,hg,hh⟩ := hub_actions (I := I) (n := n) hs
  let h : Keys n d := fun i => Homog.hub (d i)
  have left : rep d G.val m h = 1 := by
    rw [rep_apply]
    exact Finset.prod_eq_one fun i _ => Homog.toHub _ _ (hg i) _
  have right : exp (∑ i, (n*t + d i / t) * log (v p)) ≤ v (rep d H.val h l) := by
    rw [rep_apply, map_prod, exp_sum]
    apply Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le)
    intro i _
    rw [show h i = Homog.hub (d i) from rfl, Homog.fromHub _ _ (hh i)]
    simpa only [Finset.card_univ, Fintype.card_fin, WeakComposition.sum_val] using
      av_multinomial hv hp hl Finset.univ (l i).val ht
  have e := pick hv hs ha hu d z hz m l h G H
  rw [left, one_mul, map_mul] at e
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← add_sub_assoc, exp_sub, le_div_iff₀ (exp_pos _)]
  exact (mul_le_mul_of_nonneg_left right (v.nonneg _)).trans e

end OAI.NumberTheory.Beal.Degree
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Degree.OrdinaryDeterminant

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree

open Cone Real Matrix
open scoped BigOperators

variable {L : PriceModel} {X I J : Type} {n : ℕ}

/-- Isometries are nonexpanding. -/
theorem close_mul {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v)
    {M : GL (Fin n) K} (hm : Iso v M) {x y : Fin n → K} {t : ℝ}
    (ht : 0 ≤ t) (h : ∀ r, v (x r - y r) ≤ t) (r : Fin n) :
    v ((M.val *ᵥ x) r - (M.val *ᵥ y) r) ≤ t := by
  rw [← Pi.sub_apply, ← mulVec_sub]
  unfold mulVec dotProduct
  refine av_sum_le hv ht (fun i _ => ?_)
  rw [map_mul]
  exact (mul_le_of_le_one_left (v.nonneg _) (hm.1 _ _)).trans (h i)

namespace Scene
variable [Finite X] (C : Scene L X I J)

/-- Any mixer induces an approximate symmetry on assignments. -/
def Symmetry (q : ℝ) (S : Subring L.K) : Prop :=
  ∀ (n : ℕ) (G : Mixers L.av S I n),
    ∃ e : Equiv.Perm (Fin n → X), Cone.Proof.power C.base n ≤ (Cone.Proof.power C.base n).comap e ∧
      ∀ x i r, L.av (((G.val i).val *ᵥ C.data n x i) r - C.data n (e x) i r) ≤ exp (-q)

variable {C} {q : ℝ} {S : Subring L.K} {w : Data L X I n}
variable [Fintype I] [DecidableEq I]

theorem Symmetry.act (h : C.Symmetry q S) (hw : C.Near q w)
    (s : I → J → ℝ) (d : J → I → ℕ) (G : Mixers L.av S I n) :
    ∃ w' : {w : Data L X I n // C.Near q w}, ∃ e : Equiv.Perm (Fin n → X),
      ((C.stage n).c.comap e).Sim L.int (C.stage n).c ∧
      ∀ j x, (block s d w).act (fun j => rep (d j) G.val) j x =
        block s d w'.val j (e x) := by
  obtain ⟨e,he,hg⟩ := h n G
  let m i := (G.val i).val
  let w' : Data L X I n := fun x i => m i *ᵥ w (e.symm x) i
  have ne : C.Near q w' := by
    intro y i r
    obtain ⟨x,rfl⟩ := e.surjective y
    unfold w'
    rw [e.symm_apply_apply, ← sub_add_sub_cancel _ ((m i *ᵥ C.data n x i) r)]
    exact (L.ultra _ _).trans (max_le
      (close_mul L.ultra (G.2 i).1 (exp_pos _).le (hw x i) _) (hg x i r))
  have g := C.stage_gen n
  refine ⟨⟨w',ne⟩,e,(g.le_iff (g.comap e)).mp he,fun j x => ?_⟩
  rw [Lines.act, block_eq, block_eq, rep_action]
  simp [w',m,mulVec_smul]

end Scene

variable [Fintype I] [DecidableEq I] [NeZero n]

/-- Uniform-composition expected gain. -/
def mean (d : I → ℕ) (n : ℕ) [NeZero n] (g : (I → ℕ) → ℝ) : ℝ :=
  𝔼 m : Keys n d, g (parts m 0)

theorem expect_gain (d : I → ℕ) (g : (I → ℕ) → ℝ) (r : Fin n) :
    (𝔼 m : Keys n d, g (parts m r)) = mean d n g := by
  let σ := Equiv.swap 0 r
  let f (m : Keys n d) : Keys n d := fun i =>
    ⟨(m i).val ∘ σ, (Equiv.sum_comp σ (m i).val).trans (m i).property⟩
  have inv : Function.Involutive f := fun m => funext fun i =>
    Subtype.ext (funext fun r => by simp [f,σ])
  refine Fintype.expect_equiv (Function.Involutive.toPerm f inv) _ _ fun m => ?_
  change g (parts m r) = g (parts m (σ 0))
  rw [Equiv.swap_apply_left]

namespace Scene

theorem lcd_mat (d : J → I → ℕ) (g : J → (I → ℕ) → ℝ) (j : J) :
    lcd L.av (mat L g n d j) / Fintype.card (Keys n (d j)) = n * mean (d j) n (g j) := by
  rw [mat, lcd_dia, ← Fintype.expect_eq_sum_div_card]
  simp only [factor, sp_prod]
  rw [Finset.expect_sum_comm]
  simp [sp, expect_gain]

variable [Finite X] [Nonempty X] [Fintype J] [Costs] [CharZero L.K]
variable {C : Scene L X I J} {s : I → J → ℝ} {d : J → I → ℕ}

def loss (n : ℕ) (d : I → ℕ) (a t w : ℝ) : ℝ :=
  (∑ i, (6*a*d i - (n*t + d i / t) * w)) / n

theorem Good.gain {q ε a t : ℝ}
    (h : C.Good s ε n d)
    (hq : 0 < q) {S : Subring L.K} (hs : S ≤ L.int)
    (sym : C.Symmetry q S)
    (ha : 0 < a) (hu : ∃ x ∈ S, L.av x = exp (-a))
    {p : ℕ} (hp : p.Prime) (hl : L.av p < 1)
    (ht : 0 < t)
    (M : J → Leg L X) (g : J → (I → ℕ) → ℝ)
    (load : ∀ j, Load (M j) C.z (net s g j))
    (hm : ∀ j, Monotone (net s g j)) :
    (C.body (C.raw s)).ord - ε +
      ∑ j, (mean (d j) n (g j) - loss n (d j) a t (log (L.av p))) ≤
    (C.body M).ord + budget I C.d C.h q := by
  have nw : C.Near q (C.data n) := by
    intro x i r
    simpa [data] using (exp_pos (-q)).le
  have b := (C.stage n).det
    (fun w : {w : Data L X I n // C.Near q w} => block s d w.val)
    (fun G : Mixers L.av S I n => fun j => rep (d j) G.val)
    (fun G j => rep_iso L.int (fun _ => Iff.rfl) _ _ (fun i => (G.2 i).1))
    (fun w G => sym.act w.2 s d G)
    _ (fun j => rep_span L.ultra (fun _ hx => hs hx) ha hu (d j) hp hl ht)
    (mat L g n d) ⟨_,nw⟩ h
    (fun w => Near.val_bound w.2 hq M load hm d)
  simp_rw [lcd_mat] at b
  have pn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [← mul_le_mul_iff_right₀ pn, mul_add, Finset.mul_sum]
  simp only [mul_sub (n:ℝ) (mean _ n _), loss, mul_div_cancel₀ _ pn.ne']
  exact b

end Scene
end OAI.NumberTheory.Beal.Degree
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Degree.Rear

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Degree.Rear

open Cone Body Real Matrix

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable (L : LocalModel B p) (k : LocalModel.ι B)

private theorem action {n : ℕ} (G : GL (Fin n) B)
    (h : Iso L.av G) (m : ∀ r s, G r s ∈ L.S k) :
    ∃ e : Equiv.Perm (Fin n → L.R k), ∀ x r,
      L.av ((G.val *ᵥ (L.lift k ∘ x)) r - L.lift k (e x r)) ≤ L.threshold k := by
  let z x := G.val *ᵥ (L.lift k ∘ x)
  have hz x r : z x r ∈ L.S k := by
    unfold z mulVec dotProduct
    exact (L.S k).sum_mem (fun s _ => (L.S k).mul_mem (m r s) (L.lift_mem (x s)))
  let f x := L.red k ∘ z x
  have hf : Function.Injective f := by
    intro x y he
    funext r
    rw [← L.red_lift (x r), ← L.red_lift (y r),
      L.red_eq_iff (L.lift_mem _) (L.lift_mem _)]
    have b s := (L.red_eq_iff (hz x s) (hz y s)).mp (congrFun he s)
    simpa [z] using close_mul L.ultra h.inv (L.threshold_pos k).le b r
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), ?_⟩
  intro x r
  exact (L.red_eq_iff (hz x r) (L.lift_mem (f x r))).mp (L.red_lift _).symm

variable {I J : Type} [Fintype I]

def rows (S : I → Sector) : Rows (I → L.R k) where
  ι := I
  tag := S
  α _ := L.R k
  equiv := .refl _

variable (S : I → Sector) (d : Plane) (h : J → Plane) (r : ℝ)

def scene : Scene L.lab (I → L.R k) I J where
  c := view L.lab ((rows L k S).backs r)
  h := h
  z i x := L.lift k (x i)
  d := d
  int _ _ := L.lift_av _

theorem symmetry {q : ℝ} (hq : L.threshold k ≤ exp (-q)) :
    (scene L k S d h r).Symmetry q (L.S k) := by
  intro n G
  choose g hg using fun i => action L k (G.val i) (G.2 i).1 (G.2 i).2
  let c := Equiv.piComm (fun (_ : Fin n) (_ : I) => L.R k)
  let e := c.trans ((Equiv.piCongrRight g).trans c.symm)
  refine ⟨e,?_,fun x i s => (hg i _ s).trans hq⟩
  rw [Scene.copies_base, comap_add, comap_tap]
  apply add_le_add _ (tap_mono _ _ (fun _ _ he => e.injective he))
  simp only [Cone.Proof.power, scene, comap_view, ← view_join]
  apply view_mono
  intro a x y he s a' ha i hi
  have ee : c x i = c y i :=
    (g i).injective (funext fun t => he t a' ha i hi)
  exact congrFun ee s

variable [Fintype J]

def front (M : J → Leg L.lab (I → L.R k)) : Body L.lab (I → L.R k) :=
  tap L.lab d id + ∑ j, (M j).atSite (h j)

def cost (M : J → Leg L.lab (I → L.R k)) : ℝ :=
  (front L k d h M).cost (.pi fun i => Env.atom (S i) _)

open Filter Topology

theorem tendsto [Costs] (M : J → Leg L.lab (I → L.R k)) :
    Tendsto (fun r => ((scene L k S d h r).body M).ord - r * (rows L k S).base)
      atTop (𝓝 (cost L k S d h M)) := by
  have hF : (front L k d h M).Sep := (sep_tap _).add_right _
  refine (Costs.tendsto_cost (rows L k S) hF).congr ?_
  intro r
  simp only [Scene.body, Scene.base, scene, backed, front]
  rw [add_comm (_ + _) (view ..), add_assoc]

def oneBody (s : J → ℝ) : Body L.lab (L.R k) :=
  tap L.lab d id + ∑ j, (Leg.power L.lab (L.lab.scl (s j) • L.lift k)).atSite (h j)

theorem cost_raw [Costs] (s : I → J → ℝ) (hs : 0 ≤ s) :
    cost L k S d h ((scene L k S d h r).raw s) =
      ∑ i, (oneBody L k d h (s i)).cost (Env.atom (S i) _) := by
  have hb (i) : (oneBody L k d h (s i)).Sep := (sep_tap _).add_right _
  rw [cost, ← Costs.cost_pi _ hb]
  congr 1
  simp only [front, Scene.raw, Leg.place_sum, oneBody, comap_add, comap_sum, comap_tap,
    Function.id_comp, Leg.comap_atSite, Finset.sum_add_distrib, tap_pi]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Leg.comap_power]
  · rfl
  · exact fun x => L.int.mul_mem (L.lab.scl_mem_int.mpr (hs i j)) (L.lift_av x)

end OAI.NumberTheory.Beal.Degree.Rear
end
end

end

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree

open Filter Topology Cone Real

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {Ω I J : Type} [Fintype I] [Fintype J]

theorem cost_plain [Costs] (u : Ultrafilter Ω) (L : Ω → LocalModel B p) (b : Ω → ℝ)
    (rate : Rate u L b)
    (S : I → Sector) (d : Plane) (h : J → Plane)
    (s : I → J → ℝ) (hs : 0 ≤ s) :
    multiCost u L S d h (plain L b s) =
      ∑ i, oneCost u L b (S i) d h (s i) := by
  unfold multiCost oneCost
  rw [← Asymptotic.mk_sum]
  apply Asymptotic.mk_congr
  apply (eventually_tensor _ _).mpr
  filter_upwards [rate.1.eventually (eventually_ge_atTop 0)] with ω hb
  exact Eventually.of_forall fun k =>
    Rear.cost_raw (L ω) k S d h 0 (fun i j => s i j / b ω)
      (fun i j => div_nonneg (hs i j) hb)

private theorem expose {X : Type} {u : Filter X}
    (A : X → ℝ) {a : ℝ} {f : ℝ → ℝ} (hf : HasDerivAt f (-a) 0) (h0 : f 0 = 0)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ r : X → ℝ,
      Tendsto r u (𝓝 (f t)) ∧ ∀ᶠ x in u, -(A x) * t ≤ r x) :
    Tendsto A u (𝓝 a) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    have e := (tendsto_order.mp hf.tendsto_slope_zero_right).2 _ (neg_lt_neg hb)
    obtain ⟨t, ht, (hp : 0 < t), r, hr, he⟩ :=
      (e.and ((eventually_mem_nhdsWithin).and (h.filter_mono nhdsWithin_le_nhds))).exists
    have fh : f t < -b*t := (div_lt_iff₀ hp).mp (by simpa [h0,div_eq_inv_mul] using ht)
    filter_upwards [he, (tendsto_order.mp hr).2 _ fh] with x hx hxe
    exact neg_lt_neg_iff.mp ((mul_lt_mul_iff_left₀ hp).mp (hx.trans_lt hxe))
  · intro b hb
    have e := (tendsto_order.mp hf.tendsto_slope_zero_left).1 _ (neg_lt_neg hb)
    obtain ⟨t, ht, (hp : t < 0), r, hr, he⟩ :=
      (e.and ((eventually_mem_nhdsWithin).and (h.filter_mono nhdsWithin_le_nhds))).exists
    have fh : f t < -b*t := (lt_div_iff_of_neg hp).mp (by simpa [h0,div_eq_inv_mul] using ht)
    filter_upwards [he, (tendsto_order.mp hr).2 _ fh] with x hx hxe
    exact neg_lt_neg_iff.mp ((mul_lt_mul_right_of_neg hp).mp (hx.trans_lt hxe))

/-- Setup with positive scores and exposure information. -/
structure Trial (B : Type) [Field B] [CharZero B] (p : Nat.Primes)
    (Ω I J : Type) [Fintype J] [DecidableEq J] where
  u : Ultrafilter Ω
  L : Ω → LocalModel B p
  b : Ω → ℝ
  rate : Rate u L b
  S : I → Sector
  d : Plane
  h : J → Plane
  s : I → J → ℝ
  hs : ∀ i j, 0 < s i j
  a : I → J → ℝ
  ex : ∀ i, Exposed u L b (S i) d h (s i) (a i)

namespace Trial

abbrev Sample (B Ω : Type) := (Ω × LocalModel.ι B) × ℝ
abbrev rear : Ultrafilter ℝ := Ultrafilter.of atTop

variable [DecidableEq J] (T : Trial B p Ω I J)

section
omit [Fintype I]
abbrev full : Ultrafilter (Sample B Ω) :=
  tensor (flat B T.u) rear

theorem tendsto_flat :
    Tendsto (fun z : Sample B Ω => z.1) T.full (flat B T.u) := by
  refine tendsto_def.mpr (fun s h => (eventually_tensor ..).mpr ?_)
  filter_upwards [h] with i hi
  exact Eventually.of_forall fun _ => hi

theorem tendsto_outer :
    Tendsto (fun z : Sample B Ω => z.1.1) T.full T.u := by
  refine tendsto_def.mpr (fun s h => (eventually_tensor ..).mpr ((eventually_tensor ..).mpr ?_))
  filter_upwards [h] with i hi
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => hi

abbrev zoom (z : Sample B Ω) := T.b z.1.1

theorem large : Tendsto T.zoom T.full atTop := T.rate.1.comp T.tendsto_outer

theorem pos : ∀ᶠ z in T.full, 0 < T.zoom z :=
  T.large.eventually (eventually_gt_atTop 0)

abbrev scores (ω : Ω) : I → J → ℝ := fun i j => T.s i j / T.b ω

end

abbrev scene (z : Sample B Ω) := Rear.scene (T.L z.1.1) z.1.2 T.S T.d T.h z.2

abbrev raw := plain T.L T.b T.s

abbrev cost (M : Legs J I T.L) := multiCost T.u T.L T.S T.d T.h M

def diff (M : Legs J I T.L) (z : Sample B Ω) :=
  ((T.scene z).body (M z.1)).ord - ((T.scene z).body (T.raw z.1)).ord

variable [Costs]

theorem diff_outer (M : Legs J I T.L) :
    Asymptotic.outer _ rear (T.cost M - T.cost T.raw) = Asymptotic.mk T.full (T.diff M) := by
  unfold cost multiCost
  rw [← Asymptotic.mk_sub, ← Asymptotic.pack_const]
  refine Eq.trans ?_ (Asymptotic.pack_mk _ _ (fun i r => T.diff M (i,r)))
  congr 1
  funext i
  symm
  rw [Asymptotic.mk_eq_const]
  have t := Rear.tendsto (T.L i.1) i.2 T.S T.d T.h
  refine (((t (M i)).sub (t (T.raw i))).mono_left (Ultrafilter.of_le _)).congr ?_
  intro r
  exact sub_sub_sub_cancel_right ..

structure Report (I J : Type) where
  n : ℕ
  [nz : NeZero n]
  D : J → I → ℕ

attribute [instance] Report.nz

instance : Nonempty (Report I J) := ⟨⟨1,0⟩⟩

def Valid (r : Sample B Ω → Report I J) : Prop :=
  ∀ᶠ z in T.full, (T.scene z).Good (T.scores z.1.1) (1/T.zoom z) (r z).n (r z).D

theorem valid : ∃ r, T.Valid r := by
  have e : ∀ᶠ z in T.full, ∃ r : Report I J,
      (T.scene z).Good (T.scores z.1.1) (1/T.zoom z) r.n r.D := by
    filter_upwards [T.pos] with z hz
    obtain ⟨n,hn,D,hd⟩ := (T.scene z).good (s := T.scores z.1.1)
      (fun i j => div_nonneg (T.hs i j).le hz.le) (one_div_pos.mpr hz)
    let : NeZero n := ⟨hn.ne'⟩
    exact ⟨⟨n,D⟩,hd⟩
  refine ⟨fun z => Classical.epsilon _, e.mono fun z hz => Classical.epsilon_spec hz⟩

variable {T} {r : Sample B Ω → Report I J}

def Report.frac (r : Report I J) (b : ℝ) (j : J) (i : I) : ℝ :=
  (r.D j i : ℝ)/r.n/b

theorem Valid.scale (hr : T.Valid r) (i : I) (j : J) :
    Tendsto (fun z => (r z).frac (T.zoom z) j i) T.full (𝓝 (T.a i j)) := by
  classical
  obtain ⟨f,hf,h⟩ := T.ex i j
  have h0 : f 0 = 0 := by
    have e := h.self_of_nhds
    simp at e
    exact Asymptotic.const_eq_zero.mp e.symm
  apply expose _ hf h0
  have pos := T.hs i j
  filter_upwards [h, le_mem_nhds (neg_lt_zero.mpr pos)] with t ht ht'
  let s := T.s + Pi.single i (Pi.single j t)
  have hs : 0 ≤ s := by
    intro u v
    have := T.hs u v
    by_cases hi : u = i
    · by_cases hj : v = j
      · subst u v
        simpa [s] using (neg_le_iff_add_nonneg'.mp ht')
      simpa [s,hi,hj] using this.le
    simpa [s,hi] using this.le
  let M := plain T.L T.b s
  have eq : T.cost M - T.cost T.raw = Asymptotic.const _ (f t) := by
    rw [cost, cost, cost_plain _ _ _ T.rate _ _ _ _ hs,
      cost_plain _ _ _ T.rate _ _ _ _ (fun u v => (T.hs u v).le),
      ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simpa [s] using ht
    · intro u _ hu; simp [s,hu]
  have lim : Tendsto (T.diff M) T.full (𝓝 (f t)) := by
    rw [← Asymptotic.mk_eq_const, ← T.diff_outer, eq, Asymptotic.outer_const]
  refine ⟨_, add_zero (f t) ▸ lim.add (T.large.const_div_atTop 1), ?_⟩
  filter_upwards [hr, T.pos] with z hz hp
  dsimp only [diff]
  rw [sub_add, le_sub_iff_add_le']
  have p := hz.perturb (t := fun i j => s i j / T.zoom z)
    (fun i j => div_nonneg (hs i j) hp.le)
  apply le_trans _ p
  refine add_le_add le_rfl ?_
  simp only [scores, zoom, s, Pi.add_apply, add_div, sub_add_cancel_left]
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Pi.single_eq_same, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [Pi.single_eq_same, Report.frac]
      exact le_of_eq (by ring)
    · intro x _ h; simp [h]
  · intro x _ h; simp [h]

variable (T)

abbrev cut (z : Sample B Ω) := 1 / (T.zoom z)^2
abbrev logp (z : Sample B Ω) := log ((T.L z.1.1).av p.val)

def loss (r : Sample B Ω → Report I J) (j : J) (z : Sample B Ω) :=
  Scene.loss (r z).n ((r z).D j) (T.cut z) √(T.zoom z) (T.logp z)

omit [Fintype I] [Costs] in
private theorem squeeze :
    Tendsto (fun z => √(T.zoom z) * T.logp z) T.full (𝓝 0) := by
  obtain ⟨C,hC⟩ := T.rate.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((tendsto_sqrt_atTop.comp T.large).const_div_atTop (-C))
    (tendsto_const_nhds (x := (0:ℝ))) ?_ ?_
  · filter_upwards [T.pos, T.tendsto_outer.eventually hC] with z hz h
    rw [Function.comp_apply, div_le_iff₀' (sqrt_pos.mpr hz),
      ← mul_assoc, mul_self_sqrt hz.le, neg_le]
    simpa only [mul_neg] using h
  · exact Eventually.of_forall fun z => mul_nonpos_of_nonneg_of_nonpos
      (sqrt_nonneg _) (log_nonpos ((T.L _).av_p_pos.le) ((T.L _).av_p_lt.le))

variable {T} in
theorem Valid.loss (hr : T.Valid r) (j : J) :
    Tendsto (T.loss r j) T.full (𝓝 0) := by
  have one (i : I) : Tendsto (fun z =>
      6 / T.zoom z * (r z).frac (T.zoom z) j i -
        (√(T.zoom z) * T.logp z) * (1 + (r z).frac (T.zoom z) j i))
      T.full (𝓝 0) := by
    simpa only [zero_mul, sub_self] using
      ((T.large.const_div_atTop 6).mul (hr.scale i j)).sub
        (T.squeeze.mul ((hr.scale i j).const_add 1))
  have h := tendsto_finsetSum Finset.univ (fun i _ => one i)
  rw [Finset.sum_const_zero] at h
  apply h.congr'
  filter_upwards [T.pos] with z hz
  have hn : 0 < ((r z).n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [Trial.loss, Scene.loss, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold cut Report.frac
  field_simp
  have eq := sq_sqrt hz.le
  generalize √(T.zoom z) = t at eq ⊢
  rw [← eq]
  ring

omit [Costs] in
theorem wire : Tendsto (fun z => Scene.budget I T.d T.h (T.zoom z)) T.full (𝓝 0) := by
  simpa [Scene.budget] using tendsto_finsetSum Finset.univ
    (fun j _ => tendsto_finsetSum (Finset.univ (α := I)) (fun _ _ =>
      (boseCost_tendsto_atTop (dist T.d (T.h j))).comp T.large))

omit [Costs] [Fintype I] in
private theorem eventually_ok : ∀ᶠ z in T.full,
    let L := T.L z.1.1
    L.threshold z.1.2 ≤ exp (-T.zoom z) ∧
    ∃ x ∈ L.S z.1.2, L.av x = exp (-T.cut z) := by
  refine (eventually_tensor _ _).mpr ((eventually_tensor _ _).mpr ?_)
  filter_upwards [T.rate.1.eventually (eventually_gt_atTop 0)] with ω hb
  obtain ⟨x,hx⟩ := (T.L ω).onto _ (exp_pos (-(1 / (T.b ω)^2)))
  have hxO := (T.L ω).mem_O_of_lt (x := x) (by rw [hx, exp_lt_one_iff, neg_lt_zero]; positivity)
  filter_upwards [(T.L ω).eventually_mem_S hxO,
    (T.L ω).tendsto_threshold.eventually (ge_mem_nhds (exp_pos (-T.b ω)))] with i hi he
  exact Eventually.of_forall fun _ => ⟨he,x,hi,hx⟩

/--
Exposed-score determinant estimate. For raw bodies at fixed positive
scores `s`, the fresh cost gain of passing to legs `M` is at least the sum
of `G j` over the lines `j`, evaluated at their exposures.
Here `g` records the monomial bonuses (`Bonus`), assumed monotone-net,
and `G` lower bounds their uniform-composition expectations.
-/
theorem gain [DecidableEq I]
    (M : Legs J I T.L)
    (g : Ω → J → (I → ℕ) → ℝ) (G : J → (ℝ × (I → ℝ)) → ℝ)
    (ct : ∀ j, ContinuousAt (G j) (0, fun i => T.a i j))
    (bonus : Bonus T.u T.L T.b T.s M g)
    (ok : ∀ᶠ ω in T.u, ∀ j,
      Monotone (net (T.scores ω) (g ω) j) ∧
      ∀ (d : I → ℕ) (n : ℕ) [NeZero n],
        G j (1/T.b ω, fun i => (d i:ℝ)/n/T.b ω) ≤ mean d n (g ω j)) :
    Asymptotic.const _ (∑ j, G j (0, fun i => T.a i j)) ≤ T.cost M - T.cost T.raw := by
  obtain ⟨r,hr⟩ := T.valid
  let target j := G j (0, fun i => T.a i j)
  let term j z := G j (1/T.zoom z, (r z).frac (T.zoom z) j) - T.loss r j z
  have lim j : Tendsto (term j) T.full (𝓝 (target j)) := by
    rw [← sub_zero (target j)]
    exact ((ct j).tendsto.comp ((T.large.const_div_atTop 1).prodMk_nhds
      (tendsto_pi_nhds.mpr (fun i => hr.scale i j)))).sub (hr.loss j)
  have t := ((tendsto_finsetSum _ (fun j (_ : j ∈ Finset.univ) => lim j)).sub
    (T.large.const_div_atTop 1)).sub T.wire
  rw [sub_zero, sub_zero] at t
  change Asymptotic.const _ (∑ j, target j) ≤ _
  rw [← Asymptotic.outer_le (v := rear), Asymptotic.outer_const, diff_outer,
    ← Asymptotic.mk_eq_const.mpr t]
  apply Asymptotic.mk_mono
  filter_upwards [hr, T.pos, T.tendsto_flat.eventually bonus, T.tendsto_outer.eventually ok,
    T.eventually_ok] with z hz hp bonus ok he
  rw [diff, sub_le_iff_le_add, sub_add_eq_add_sub, le_sub_iff_add_le,
    sub_add_eq_add_sub, add_comm (∑ _, _), ← sub_add_eq_add_sub]
  let L := T.L z.1.1
  let : CharZero L.lab.K := inferInstanceAs (CharZero B)
  have cut_pos : 0 < T.cut z := by unfold cut; positivity
  have bound := hz.gain hp ((L.S_le_O z.1.2).trans L.O_le_int)
    (Rear.symmetry _ _ _ _ _ _ he.1)
    cut_pos he.2 p.property L.av_p_lt (sqrt_pos.mpr hp) (M z.1) (g z.1.1)
    (fun j => (load_net ..).mpr (bonus j)) (fun j => (ok j).1)
  exact le_trans (add_le_add le_rfl (Finset.sum_le_sum fun j _ => sub_le_sub ((ok j).2 ..)
    le_rfl)) bound

end Trial
end OAI.NumberTheory.Beal.Degree
