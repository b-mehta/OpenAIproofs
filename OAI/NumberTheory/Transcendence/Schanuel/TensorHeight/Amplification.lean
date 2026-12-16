module

public import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Defect
public import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Comparison
public import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Boundary
public import OAI.NumberTheory.Transcendence.Schanuel.Cube.Basic

/-!
# No tile discount

The square estimates, the boundary coupons, and transaction
finance give a short-selling contradiction if there's a discount.
This proves the height obstruction on all finite sets of sites.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice Cube
open scoped Classical

set_option maxHeartbeats 50000

variable {K S B : Type} [Field K]

private lemma bond_sparse [NumberField K] (r : Raw K S)
    (ind : ∀ x, r.val x = 0 ∨ r.val x = 1) {n : ℕ}
    (sp : (Function.support r.val).ncard ≤ 2 ^ n)
    {I : Type*} (P : WeightedPrices K S I) :
    PowerBound P r.obj n (fun i => P.price i r.obj) := by
  let := Fintype.ofFinite r.X
  have solid : IntegralEntries r.val := fun x => by
    rcases ind x with h | h <;> simp [h, isIntegral_zero, isIntegral_one]
  refine PowerBound.of_fits (L:=r.lay) solid ?_
  rintro (_ | σ)
  · exact fun x => (DyadicBound.of_int (solid x)).mono (by positivity)
  rw [Set.ncard_eq_toFinset_card] at sp
  let s := (Function.support r.val).toFinite.toFinset
  calc
    ∑ x, ‖σ (r.val x)‖ ^ 2 = ∑ x ∈ s, ‖σ (r.val x)‖ ^ 2 :=
      (Finset.sum_subset (Finset.subset_univ s) fun x _ hx => by simp_all [s]).symm
    _ ≤ ∑ _x ∈ s, (1 : ℝ) := Finset.sum_le_sum fun x _ => by rcases ind x with h | h <;> simp [h]
    _ ≤ (2:ℝ) ^ (n:ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Real.rpow_natCast]
      exact_mod_cast sp
    _ ≤ _ := by
      rw [sq]
      exact le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow (by norm_num) (Nat.cast_nonneg _))

private def grid (d : Device K S B) (z : Obj K S) : Obj K (B ⊕ d.X) :=
  d.scaffold.obj * ∏ i, d.place i z

private lemma placed {d : Device K S B} {z : Obj K S} (hz : z ≠ 0) (i) :
    d.place i z ≠ 0 := by simpa [Device.place] using hz

private lemma grid_live (d : Device K S B) {z : Obj K S} (hz : z ≠ 0) :
    grid d z ≠ 0 :=
  mul_ne_zero d.live (Finset.prod_ne_zero_iff.mpr fun i _ => placed hz i)

private lemma grid_price (d : Device K S B) {z : Obj K S} (hz : z ≠ 0)
    (q : Price K (B ⊕ d.X)) :
    q (grid d z) = q d.scaffold.obj + ∑ i, q (d.place i z) := by
  have live := grid_live d hz
  unfold grid at *
  rw [q.mul d.live (right_ne_zero_of_mul live),
    q.prod _ _ (fun i _ => placed hz i)]

section Square
variable {H : Price K Plane} {w : Outline H} {s : S → Plane}
  {z : Obj K S} {L : Finset (Obj K S)} {d : Device K S w.B}
  {D C Y : Menu K w.B}

private lemma lower (h : Good w s z L d) (hz : z ≠ 0)
    (q : Price K (w.B ⊕ d.X))
    (off : BoundaryBound w.U (w.β + H.pull s z) w.C D C Y (q.pull Sum.inl)) :
    d.J * ((q.pull Sum.inl).pay D - (q.pull Sum.inl).pay C) ≤
      q (grid d z) := by
  rcases off with ⟨t, ht, mem, low, _⟩ | ⟨low, _⟩
  · have g := h.lower (q.scale t ht.le) mem
    rw [← grid_price d hz, q.scale_apply] at g
    apply (mul_le_mul_iff_right₀ ht).mp
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (by linarith only [low]) (Nat.cast_nonneg _)).trans g
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (sub_nonpos.mpr low)).trans (q.nonneg _)

private lemma rates {I : Type} [Fintype I] {N J : ℕ}
    (card : Fintype.card I = N*J) (npos : 0 < N)
    {t : ℝ} (ht : 0 < t)
    {e : I → ℝ} (he : (∑ i, e i) ≤ (N:ℝ)*J)
    (x : ℝ) :
    t * ∑ i, (t⁻¹ * (N:ℝ)⁻¹ * (x - 20) + 2 * (t⁻¹ * (N:ℝ)⁻¹ * e i)) ≤
      J * (x - 18) := by
  have np : (0:ℝ) < N := by positivity
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card,
    nsmul_eq_mul, Nat.cast_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  calc
    _ ≤ t * ((N:ℝ) * J * (t⁻¹ * (N:ℝ)⁻¹ * (x - 20)) +
        2 * (t⁻¹ * (N:ℝ)⁻¹ * (N*J))) := by gcongr
    _ = _ := by
      rw [show (N:ℝ) * J * (t⁻¹ * (N:ℝ)⁻¹ * (x - 20)) +
          2 * (t⁻¹ * (N:ℝ)⁻¹ * (N*J)) =
          t⁻¹ * ((N:ℝ) * (N:ℝ)⁻¹ * (J * (x - 18))) by ring,
        mul_inv_cancel₀ np.ne', one_mul, mul_inv_cancel_left₀ ht.ne']

/-- Upper estimate / budget of an extending price.
Its pullback is tested on scaffold and placements.
The scale and error here are already in the units needed
for the tile discount lemma. -/
private lemma upper (h : Good w s z L d)
    [Finite B] (f : w.B → B) (p : Price K B)
    (off : BoundaryBound w.U (w.β + H.pull s z) w.C D C Y (p.pull f)) :
    ∃ (q' : Price K (B ⊕ d.X)) (scale : ℝ) (err : d.Tile → ℝ),
      q'.pull Sum.inl = p ∧ 0 ≤ scale ∧
      let q := q'.pull (Sum.map f id)
      (∀ i, ∀ x ∈ L, q (d.place i x) ≤ scale * H.pull s x + err i) ∧
      q d.scaffold.obj +
        ∑ i, (scale * (H.pull s z - 20) + 2 * err i) ≤
          d.J * ((p.pull f).pay Y - (p.pull f).pay C) := by
  have jp : (0:ℝ) ≤ d.J := Nat.cast_nonneg _
  rcases off with ⟨t, ht, mem, _, yield⟩ | ⟨_, yield⟩
  · obtain ⟨q', ext, sp, e, _, he, low⟩ := h.upper f (p.scale t ht.le) mem
    refine ⟨q'.scale t⁻¹ (by positivity), t⁻¹ * (d.N:ℝ)⁻¹,
      (fun i => t⁻¹ * (d.N:ℝ)⁻¹ * e i), ?_, by positivity, fun i x hx => ?_, ?_⟩
    · change (q'.pull Sum.inl).scale t⁻¹ (by positivity) = p
      ext
      simp [ext, inv_mul_cancel_left₀ ht.ne']
    · exact (mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ (by exact_mod_cast d.Npos)).mpr
        (low i x hx)) (inv_nonneg.mpr ht.le)).trans_eq (by ring)
    change t⁻¹ * q'.pull (Sum.map f id) d.scaffold.obj + _ ≤ _
    apply (mul_le_mul_iff_right₀ ht).mp
    rw [mul_add, mul_inv_cancel_left₀ ht.ne']
    refine (add_le_add sp (rates d.card d.Npos ht he _)).trans ?_
    rw [← mul_add, mul_left_comm t]
    exact mul_le_mul_of_nonneg_left (by linarith only [yield]) jp
  · obtain ⟨q', ext, sp, low⟩ := h.rough f p
    refine ⟨q', 0, fun _ => 0, ext, le_rfl, fun i x _ => by rw [low, zero_mul, add_zero], ?_⟩
    rw [Price.width_pull, Function.comp_id] at yield
    simp only [zero_mul, mul_zero, add_zero, Finset.sum_const_zero]
    exact sp.trans (by linarith [mul_le_mul_of_nonneg_left yield jp])

end Square

variable [NumberField K]
variable {H : Price K Plane} {w : Outline H} {s : S → Plane}
  {D C Y : Menu K w.B}

private lemma grid_finance (sale : PriceDefect (H.pull s))
    (supply : ∀ t : ℕ, ∃ d, t ≤ d.N ∧ Good w s sale.tile sale.tests d)
    (off : ∀ p, BoundaryBound w.U (w.β + H.pull s sale.tile) w.C D C Y p)
    [Finite B] (f : w.B → B) :
    Finance (Menu.map f D) (Menu.map f Y) := by
  refine Finance.credit (Menu.map f C) fun a => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ((w.C:ℝ) - a)
  obtain ⟨d, nd, h⟩ := supply n
  have ha : (w.C:ℝ) - d.N ≤ a := sub_le_comm.mp (hn.le.trans (Nat.cast_le.mpr nd))
  let F := Sum.map f (id : d.X → d.X)
  choose q scale err ext nn track hi using fun p => upper h f p (off (p.pull f))
  let P : WeightedPrices K (B ⊕ d.X) (Price K B) :=
    ⟨q, (fun p => scale p * sale.slope), fun p => mul_nonneg (nn p) sale.nonneg⟩
  have live : Obj.map F (grid d sale.tile) ≠ 0 := by simpa using grid_live d sale.live
  refine ⟨d.J, d.Jpos, _, inferInstance, Sum.inl, Sum.inl_injective, P, ext,
    Menu.single _ live, UniformBound.singleton ?_, fun q' => ?_⟩
  · have tiles (i : d.Tile) :
        PowerBound P (Obj.map F (d.place i sale.tile)) (-1)
          (fun p => scale p * (H.pull s sale.tile - 20) + 2 * err p i) := by
      rw [Device.place, Obj.map_map]
      exact sale.bond _ P scale (fun p => err p i) nn (fun _ => rfl) fun p x hx => by
        rw [← Obj.map_map]
        exact track p i x hx
    rw [grid, map_mul, map_prod]
    refine ((bond_sparse (d.scaffold.map F) d.indicator h.sparse P).mul
      (PowerBound.prod _ _ _ _ (fun i _ => tiles i))).mono ?_ fun p => ?_
    · rw [Finset.sum_const, Finset.card_univ, d.card, nsmul_eq_mul,
        Nat.cast_mul, Nat.cast_mul]
      linarith only [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg d.J)]
    · dsimp only
      rw [← p.pay_pull, ← p.pay_pull]
      exact hi p
  · dsimp only
    rw [q'.pay_single, ← Price.pay_pull, ← Price.pay_pull, ← q'.pull_comp,
      show Sum.inl ∘ f = F ∘ Sum.inl from rfl, q'.pull_comp]
    exact lower h sale.live (q'.pull F) (off _)

/-- The fence on all finite arrangements from a square price. -/
theorem fence_square [Laws] (H : Price K Plane) (metric : H.d = dist)
    (sq : Square H) [Finite S] [Nonempty S] (s : S → Plane) :
    FiniteObstruction K S (H.pull s) := by
  apply fence_of_no_discount
  intro sale
  obtain ⟨w, supply⟩ := sq s sale.tile sale.tests
  obtain ⟨a, b, unit⟩ := w.unit
  have one : (H.pull w.b).d a b = 1 := by rw [H.d_pull, metric, unit]
  obtain ⟨D, C, Y, gap, off⟩ := coupons _ one w.nhds
    (add_nonneg w.nonneg ((H.pull s).nonneg sale.tile)) w.C
  apply gap.not_ge
  apply Price.pay_tx
  apply Finance.tx
  intro T _ _ f
  exact grid_finance sale supply off f

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
