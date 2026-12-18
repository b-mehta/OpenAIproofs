module

public import OAI.NumberTheory.Beal.Cone.Projection
import OAI.NumberTheory.Beal.Cone.Costs
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry
public import OAI.NumberTheory.Beal.Cone.Back
public import OAI.NumberTheory.Beal.Cone.AtSite
public import OAI.NumberTheory.Beal.Cone.Environment
public import OAI.NumberTheory.Beal.Cone.Ordinary
public import OAI.NumberTheory.Beal.Cone.Price
public import OAI.NumberTheory.Beal.Cone.PriceModel
public import OAI.NumberTheory.Beal.Cone.Sector
public import OAI.NumberTheory.Transcendence.Tensor.Flat.Defs
public import OAI.NumberTheory.Transcendence.Tensor.Price
public import OAI.NumberTheory.Beal.Cone.Geometry
public import OAI.NumberTheory.Beal.Cone.Limit
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Expansion
public import OAI.NumberTheory.Transcendence.Tensor.Layout

section
-- merged from OAI.NumberTheory.Beal.Cone.Concentration

section
-- merged from OAI.NumberTheory.Beal.Cone.Deficit

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {L : PriceModel} {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

private theorem log_rows (R : Rows X) :
    Real.log (Nat.card X) = ∑ i, Real.log (Nat.card (R.α i)) := by
  rw [Nat.card_congr R.equiv, Nat.card_pi,Nat.cast_prod]
  exact Real.log_prod fun _ _ => (Nat.cast_pos.mpr Nat.card_pos).ne'

/-- For full taps, restricting assignments drops a known amount of price.
This guaranteed drop persists when adding backs, since for each row the
tap upper bound (on the cost of adding the back copies) is sharp with
the unrestricted assignments. -/
private theorem deficit_full (L : PriceModel) (R : Rows X)
    {S : Finset Plane} (hs : S.Nonempty) (r : ℝ)
    {e : Y → X} (he : Function.Injective e) :
    Flat.width S * (Real.log (Nat.card X) - Real.log (Nat.card Y)) ≤
      ((taps L S id).backed R r).ord - (((taps L S id).backed R r).comap e).ord := by
  let f i := coord R i ∘ e
  let T i := tail (R.tag i) r
  have h (i : R.ι) (c : Body L Y) :
      (taps L S id + c + taps L (T i) (f i)).ord ≤ (taps L S id + c).ord +
        (Flat.width (S ∪ T i) - Flat.width S) * Real.log (Nat.card (R.α i)) :=
    ord_taps_le ((sep_taps hs).add_right _) hs
      ((holds_taps.right c).mono (taps_mono L Finset.Subset.rfl
        (fun _ _ => congrArg (f i)))) _
  have k := price_add_sum ord _ h
  rw [ord_taps L Y hs] at k
  simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,← log_rows R] at k
  have eq : ((taps L S id).backed R r).comap e =
      taps L S id + ∑ i, taps L (T i) (f i) := by
    have e' : taps L S e = taps L S id := taps_congr (fun _ _ => he.eq_iff)
    simp only [backed,comap_add,back_sum,comap_sum,comap_taps,Function.id_comp,e',T,f]
  rw [eq,ord_backed_taps]
  linear_combination k

private theorem deficit_std (L : PriceModel) (R : Rows X) {r : ℝ} (hr : 0 ≤ r)
    {e : Y → X} (he : Function.Injective e) :
    r * (Real.log (Nat.card X) - Real.log (Nat.card Y)) ≤
      ((tap L 0 id).backed R r).ord - (((tap L 0 id).backed R r).comap e).ord := by
  have eq : (taps L {0,up (-r)} id).backed R r = (tap L 0 id).backed R r := by
    rw [taps_insert,taps_singleton,backed,add_right_comm]
    exact ((holds_common L R r).left _).eq
  have w : Flat.width {0,up (-r)} = r := by
    rw [Flat.Cap.width_pair]
    simp [up, abs_of_nonneg hr]
  have h := deficit_full L R (Finset.insert_nonempty 0 {up (-r)}) r he
  rwa [w,eq] at h

/-- Conversion to and from the standard body. -/
private theorem deficit_frame (R : Rows X) {b : Body L X} {u v : ℝ}
    (h : b.FrameLE (tap L 0 id) u) (k : (tap L 0 id).FrameLE b v)
    {r : ℝ} (hr : 0 ≤ r) {e : Y → X} (he : Function.Injective e) :
    r * (Real.log (Nat.card X) - Real.log (Nat.card Y)) ≤
      (b.backed R r).ord - ((b.backed R r).comap e).ord + (u+v) := by
  have p : ((b.backed R r).comap e).ord ≤ (((tap L 0 id).backed R r).comap e).ord + u := by
    rw [backed,backed,comap_add,comap_add,add_comm (b.comap e),add_comm ((tap ..).comap e)]
    exact h _ _ ((sep_view (R.backs_separates r)).comap he)
  linear_combination deficit_std L R hr he + p + k.stage R r

/-- Log-size loss on power batches translates to price loss with coefficient r,
up to an O(n) error uniform in r. -/
theorem deficit {b : Body L X} (R : Rows X) (hb : b.Sep) :
    ∃ K : ℝ, ∀ {r : ℝ}, 0 ≤ r → ∀ {n : ℕ} {s : Finset (Fin n → X)}, s.Nonempty →
      r * (n * Real.log (Nat.card X) - Real.log (Nat.card s)) ≤
      n * (b.backed R r).ord - ((b.backed R r).batch s).ord + n * K := by
  obtain ⟨u,h⟩ := exists_frame (sep_tap 0) b
  obtain ⟨v,k⟩ := exists_frame hb (tap L 0 id)
  refine ⟨u+v,?_⟩
  intro r hr n s hs
  have := hs.to_subtype
  have hn := frame_power h n
  have kn := frame_power k n
  rw [power_tap] at hn kn
  have p := deficit_frame (words R n) hn kn hr
    (Subtype.val_injective (p := (· ∈ s)))
  rw [Nat.card_fun,Nat.card_fin,Nat.cast_pow,Real.log_pow,
    ← power_backed,ord_power (sep_backed ..)] at p
  rw [batch_power,mul_add _ u]
  exact p

end OAI.NumberTheory.Beal.Cone.Proof
end
end

end

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

open Filter
variable {n : ℕ} {X : Type} [Fintype X]

/-- If a collection `Z` of words has cost at most `B` per word,
its log size is bounded in terms of `B` and the single-letter Kraft sum. -/
theorem kraft {Z : Type} [Finite Z] [Nonempty Z]
    {e : Z → Fin n → X} (he : Function.Injective e)
    (c : X → ℝ) {d B : ℝ} (hc : ∑ x, Real.exp (-c x) ≤ Real.exp d)
    (h : ∀ z, ∑ i, c (e z i) ≤ B) :
    Real.log (Nat.card Z) ≤ B + n * d := by
  let := Fintype.ofFinite Z
  let W (w : Fin n → X) := ∏ i, Real.exp (-c (w i))
  have hw : ∑ w, W w ≤ Real.exp d ^ n := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hc n)
    exact le_of_eq (by simpa [W] using
      (Fintype.prod_sum (fun (_ : Fin n) x => Real.exp (-c x))).symm)
  rw [Real.log_le_iff_le_exp (Nat.cast_pos.mpr Nat.card_pos),Real.exp_add,Real.exp_nat_mul,
    ← div_le_iff₀' (Real.exp_pos B), div_eq_mul_inv,← Real.exp_neg]
  calc
    _ = ∑ _z : Z, Real.exp (-B) := by simp [Nat.card_eq_fintype_card]
    _ ≤ ∑ z, W (e z) := by
      refine Finset.sum_le_sum (fun z _ => ?_)
      unfold W
      rw [← Real.exp_sum,Finset.sum_neg_distrib]
      exact Real.exp_le_exp.mpr (neg_le_neg (h z))
    _ = ∑ w ∈ Finset.univ.image e, W w := (Finset.sum_image he.injOn).symm
    _ ≤ ∑ w, W w := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le))
    _ ≤ _ := hw

/-! ### A large color class must have good payoff control -/

private def ind (x y : X) : ℝ := if y = x then 1 else 0

private def Bad (ε : ℝ) (w : Fin n → X) (x : X) : Prop :=
  n * ((1+ε) / Nat.card X) < ∑ i, ind x (w i)

/-- Color words by one violation, if any. -/
private def color (ε : ℝ) (n : ℕ) (w : Fin n → X) : Option X :=
  if h : ∃ x, Bad ε w x then some h.choose else none

variable {ε : ℝ} {w : Fin n → X}

private theorem color_bad {x : X} (h : color ε n w = some x) : Bad ε w x := by
  unfold color at h
  split at h
  · rename_i k
    rw [← Option.some.inj h]; exact k.choose_spec
  · contradiction

private theorem color_good (h : color ε n w = none)
    (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ i, f (w i) ≤ n * (1+ε) * ((∑ x, f x) / Nat.card X) := by
  have hb (x : X) : ¬ Bad ε w x := by
    intro k
    rw [color, dite_eq_left (show ∃ x, Bad ε w x from ⟨_,k⟩)] at h
    contradiction
  calc
    _ = ∑ i, ∑ x, ind x (w i) * f x := by simp [ind]
    _ ≤ ∑ x, n * ((1+ε)/Nat.card X) * f x := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum (fun x _ => ?_)
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (le_of_not_gt (hb x)) (hf x)
    _ = _ := by rw [← Finset.mul_sum]; ring

private theorem small_bad (X : Type) [Fintype X] [Nonempty X] (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} (s : Finset (Fin n → X)), s.Nonempty → ∀ x : X,
      (∀ w ∈ s, color ε n w = some x) →
      n * δ ≤ n * Real.log (Nat.card X) - Real.log (Nat.card s) := by
  let N : ℝ := Nat.card X
  have hN : 0 < N := Nat.cast_pos.mpr Nat.card_pos
  let t := Real.log (1+ε)
  have ht : 0 < t := Real.log_pos (by linarith)
  have et : Real.exp t = 1+ε := Real.exp_log (by positivity)
  refine ⟨(t*(1+ε) - ε)/N,div_pos ?_ hN, ?_⟩
  · have h := mul_lt_mul_of_pos_right (Real.add_one_lt_exp (neg_ne_zero.mpr ht.ne'))
      (Real.exp_pos t)
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero,et] at h
    linear_combination h
  intro n s hs x hx
  have := hs.to_subtype
  let c (y : X) := -t * ind x y
  have hc : ∑ y, Real.exp (-c y) ≤ Real.exp (Real.log N + ε/N) := by
    have e (y : X) : Real.exp (-c y) = 1 + (if y = x then ε else 0) := by
      by_cases he : y = x <;> simp [c,ind,he,et]
    have e' : ∑ y, Real.exp (-c y) = N + ε := by
      simp [e,N,Nat.card_eq_fintype_card,Finset.sum_add_distrib]
    rw [e',Real.exp_add,Real.exp_log hN]
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (ε/N)) hN.le
    rwa [mul_add,mul_div_cancel₀ _ hN.ne',mul_one, add_comm] at h
  have hc' (w : s) : ∑ i, c (w.val i) ≤ -t * (n * ((1+ε)/N)) := by
    simp only [c, ← Finset.mul_sum]
    exact mul_le_mul_of_nonpos_left (le_of_lt (color_bad (hx w w.2))) (neg_nonpos.mpr ht.le)
  change (n:ℝ) * _ ≤ n * Real.log N - _
  linear_combination kraft Subtype.val_injective c hc hc'

/-! ### Concentration -/

variable [Nonempty X] {L : PriceModel}

theorem concentration {b : Body L X} (R : Rows X) (hb : b.Sep) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∃ (n : ℕ) (s : Finset (Fin n → X)),
      0 < n ∧ s.Nonempty ∧
      n * ((b.backed R r).ord - ε) ≤ ((b.backed R r).batch s).ord ∧
      ∀ w ∈ s, ∀ f : X → ℝ, (∀ x, 0 ≤ f x) →
        ∑ i, f (w i) ≤ n * (1+ε) * ((∑ x, f x) / Nat.card X) := by
  obtain ⟨K,hK⟩ := deficit R hb
  obtain ⟨δ,hδ,hbad⟩ := small_bad X hε
  filter_upwards [eventually_ge_atTop 0, eventually_gt_atTop ((K+ε)/δ)] with r hr hlarge
  obtain ⟨n,s,clr,hn,hs,hc,hnear⟩ := monochromatic (b.sep_backed R r) (color ε) hε
  refine ⟨n,s,hn,hs,hnear,?_⟩
  cases clr with
  | none => exact fun w hw => color_good (hc w hw)
  | some x =>
    exfalso
    have h := mul_lt_mul_of_pos_left ((div_lt_iff₀ hδ).mp hlarge)
      (show (0:ℝ) < n from Nat.cast_pos.mpr hn)
    apply lt_irrefl (0:ℝ)
    linear_combination h + mul_le_mul_of_nonneg_left (hbad s hs x hc) hr + hK hr hs + hnear

end OAI.NumberTheory.Beal.Cone.Proof
end
end

end

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

open Filter Topology
variable {L : PriceModel} {X Y Z : Type}
variable {I : Sector} {S : Finset Plane} {f : X → Y}
variable {r : ℝ} {R : Rows X} {b : Body L X} {n : ℕ}

private def diff (I : Sector) (S T : Finset Plane) (r : ℝ) :=
  Flat.width (S ∪ T ∪ tail I r) - Flat.width (S ∪ tail I r)

private theorem diff_nonneg (I : Sector) (S T : Finset Plane) (r : ℝ) : 0 ≤ diff I S T r :=
  sub_nonneg.mpr (width_mono ((tail_ne ..).mono Finset.subset_union_right)
    (Finset.union_subset_union Finset.subset_union_left Finset.Subset.rfl))

private theorem diff_limit (I : Sector) (hs : S.Nonempty) (T : Finset Plane) :
    Tendsto (diff I S T) atTop (𝓝 (I.w (S ∪ T) - I.w S)) :=
  width_tail_sub I (hs.mono Finset.subset_union_left) hs

/-- Ordinary bound on a projection. Pay width difference with tail, since there's
a free rear copy. Use only the label image on the projection. -/
private theorem ord_diff [Finite X] [Finite Z] [Nonempty Z] {e : Z → X}
    (hf : R.env.Typed I f) (htap : Holds b (taps L S f)) (T : Finset Plane)
    (hr : 0 ≤ r) (he : Function.Injective e) :
    (((b + taps L T f).backed R r).comap e).ord ≤
      ((b.backed R r).comap e).ord + diff I S T r * Real.log (Nat.card (Set.range (f ∘ e))) := by
  let d := (b.backed R r).comap e
  let d' := d + taps L (tail I r) (f ∘ e)
  have hd : d.Sep := (sep_backed ..).comap he
  have hfree : d'.ord ≤ d.ord := free_rear hr hd ((holds_view.left b).comap e) hf
  have h : Holds d (taps L S (f ∘ e)) := by
    rw [← comap_taps]
    exact (htap.right _).comap e
  have h' : Holds d' (taps L (S ∪ tail I r) (f ∘ e)) :=
    (h.right _).union (holds_taps.left _)
  have k := ord_taps_image (hd.add_right _) ((tail_ne ..).mono Finset.subset_union_right) h' T
  rw [Finset.union_right_comm] at k
  rw [backed,add_right_comm,← backed,comap_add,comap_taps]
  exact (ord_mono (hd.add_right _) (add_le_add (d.le_add _) le_rfl)).trans
    (k.trans (add_le_add hfree le_rfl))

theorem cost_taps_eq [Finite X] [Nonempty X] {A : Env X} (hb : b.Sep)
    (hf : A.Typed I f) (hs : S.Nonempty) (htap : b + taps L S f ≤ b) (T : Finset Plane)
    (ht : ∀ s ∈ I, ∀ a ∈ T, temp s a ≤ topTemp S s) :
    (b + taps L T f).cost A = b.cost A := by
  refine le_antisymm ?_ (cost_mono A hb (hb.add_right _) (b.le_add _))
  obtain ⟨R,rfl⟩ := A.rows_exists
  have he : I.w (S ∪ T) = I.w S := by
    apply Sector.width_congr
    intro s hs'
    exact le_antisymm (topTemp_le (hs.mono Finset.subset_union_left) fun a ha =>
      (Finset.mem_union.mp ha).elim (fun k => le_topTemp k s) (ht s hs' a))
      (topTemp_mono hs Finset.subset_union_left s)
  have hl := (diff_limit I hs T).mul_const (Real.log (Nat.card (Set.range f)))
  rw [he,sub_self,zero_mul] at hl
  rw [← sub_nonpos]
  refine le_of_tendsto_of_tendsto (tendsto_delta R (hb.add_right _) hb) hl ?_
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [sub_le_iff_le_add']
  simpa only [Body.comap_id,Function.comp_id] using
    ord_diff hf htap T hr Function.injective_id

private theorem batch_diff [Finite X]
    (hf : R.env.Typed I f) (htap : Holds b (taps L S f)) (T : Finset Plane)
    (hr : 0 ≤ r) {s : Finset (Fin n → X)} (hs : s.Nonempty) :
    (((b + taps L T f).backed R r).batch s).ord ≤
      ((b.backed R r).batch s).ord + diff I S T r *
        Real.log (Nat.card (Set.range (word f n ∘ (Subtype.val : s → _)))) := by
  have := hs.to_subtype
  have h : (words R n).env.Typed I (word f n) := by
    rw [words,Rows.env_pi]
    exact fun _ _ k => funext fun i => hf (k i)
  have k := htap.power n
  rw [power_taps] at k
  rw [batch_power,batch_power,power_backed,power_backed,power_add,power_taps]
  exact ord_diff h k T hr Subtype.val_injective

private theorem cost_entropy [Fintype X] [Nonempty X] [Fintype Y] (hb : b.Sep)
    (hf : R.env.Typed I f) (hs : S.Nonempty) (htap : Holds b (taps L S f))
    (T : Finset Plane) (c : Y → ℝ) (hc : ∑ y, Real.exp (-c y) ≤ 1) :
    (b + taps L T f).cost R.env ≤ b.cost R.env +
      (I.w (S ∪ T) - I.w S) * ((∑ x, c (f x)) / Nat.card X) := by
  have hc0 (y : Y) : 0 ≤ c y :=
    neg_nonpos.mp <| Real.exp_le_one_iff.mp <| le_trans
      (Finset.single_le_sum (f := fun y => Real.exp (-c y))
        (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ y)) hc
  let C := (∑ x, c (f x)) / Nat.card X
  have ht : Tendsto (fun ε => (I.w (S ∪ T) - I.w S) * ((1+ε)*C) + ε)
      (𝓝[>] 0) (𝓝 ((I.w (S ∪ T) - I.w S) * C)) := by
    have t : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (((t.const_add 1).mul_const C).const_mul (I.w (S ∪ T) - I.w S)).add t
  rw [← sub_le_iff_le_add']
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  refine le_of_tendsto_of_tendsto (tendsto_delta R (hb.add_right _) hb)
    (((diff_limit I hs T).mul_const ((1+ε)*C)).add_const ε) ?_
  -- At a sufficiently late stage, take a near-full projection post-increment.
  filter_upwards [concentration R (hb.add_right (taps L T f)) ε hε,
    eventually_ge_atTop 0] with r k hr
  obtain ⟨n,s,hn,hs',hnear,hpay⟩ := k
  have := hs'.to_subtype
  -- The projected f-word alphabet has controlled size.
  have hbnd : Real.log (Nat.card (Set.range (word f n ∘ (Subtype.val : s → _)))) ≤
      n * (1+ε)*C := by
    refine (kraft Subtype.val_injective c (d := 0) (by rwa [Real.exp_zero])
      (B := n * (1+ε)*C) ?_).trans (by rw [mul_zero,add_zero])
    rintro ⟨_,w,rfl⟩
    exact hpay w.val w.2 (fun x => c (f x)) (fun _ => hc0 _)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n from Nat.cast_pos.mpr hn)
  linear_combination hnear + batch_diff hf htap T hr hs' + ord_batch_le b R r hs' +
    mul_le_mul_of_nonneg_left hbnd (diff_nonneg I S T r)

theorem cost_taps_le [Finite X] [Nonempty X] {A : Env X} (hb : b.Sep)
    (hf : A.Typed I f) (hs : S.Nonempty) (htap : b + taps L S f ≤ b) (T : Finset Plane)
    (c : Y → ℝ)
    (hc : ∀ y : Finset Y, (y : Set Y) ⊆ Set.range f → ∑ z ∈ y, Real.exp (-c z) ≤ 1) :
    (b + taps L T f).cost A ≤ b.cost A +
      (I.w (S ∪ T) - I.w S) * ((∑' x, c (f x)) / Nat.card X) := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  let := Fintype.ofFinite X
  have he (S) : taps L S f = taps L S (Set.rangeFactorization f) :=
    taps_congr (fun _ _ => by rw [Subtype.ext_iff]; rfl)
  rw [he] at htap ⊢
  have h : R.env.Typed I (Set.rangeFactorization f) := fun _ _ k => Subtype.ext (hf k)
  rw [tsum_fintype]
  apply cost_entropy hb h hs htap T (fun y => c y.val)
  let S' := Finset.univ.image (Subtype.val : Set.range f → Y)
  have k : (S' : Set Y) ⊆ Set.range f := by
    intro y hy
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hy
    exact z.2
  have k' := hc S' k
  unfold S' at k'
  rwa [Finset.sum_image Subtype.val_injective.injOn] at k'

/-- Below a separating view, each view-observation taps for free. -/
theorem free_low [Finite X] (hb : b.Sep) (I : Sector) :
    ∃ h : ℝ, ∀ {Y : Type} [Finite Y] [Nonempty Y] {A : Env Y} {f : Y → X},
      A.Typed I f → ∀ c : Body L Y, (c + b.comap f).Sep → ∀ T : Finset Plane,
      (∀ a ∈ T, ∀ s ∈ I, temp s a ≤ h) →
      (c + b.comap f + taps L T f).cost A = (c + b.comap f).cost A := by
  obtain ⟨V,hb,hV⟩ := hb
  let := V.finite_supp.fintype
  let g (p : V.supp) (x : X) := V.encode x p.val
  have hg (p : V.supp) : Holds b (taps L {p.val} (g p)) := by
    rw [taps_singleton]
    apply Holds.mono hb
    apply view_mono
    intro a x y k ha
    subst a
    exact (V.rel_layout_encode ..).mpr k
  choose t ht using (fun p : V.supp =>
    I.isCompact.bddBelow_image (continuous_temp p.val).continuousOn)
  obtain ⟨h,hh⟩ := Finite.exists_ge t
  use h
  intro Y _ _ A f hf c hc T hT
  refine le_antisymm ?_ (cost_mono A hc (hc.add_right _) (le_add ..))
  have e (x y : Y) : f x = f y ↔ ∀ p, (g p ∘ f) x = (g p ∘ f) y := by
    refine ⟨fun k p => congrArg (g p) k,fun k => hV _ _ (fun a => ?_)⟩
    by_cases ha : a ∈ V.supp
    · exact (V.rel_layout_encode ..).mp (k ⟨a,ha⟩)
    · exact V.rel_of_notMem ha _ _
  rw [taps_split _ e]
  refine price_free_sum (fun v => cost v A) _ (fun p d => ?_)
  have hhold := (((hg p).comap f).left c).right d
  rw [comap_taps] at hhold
  refine (cost_taps_eq (hc.add_right d) (hf.post _) (Finset.singleton_nonempty _)
    hhold T ?_).le
  intro s hs a ha
  rw [topTemp_singleton]
  exact (hT a ha s hs).trans ((hh p).trans (ht p ⟨s,hs,rfl⟩))

end OAI.NumberTheory.Beal.Cone.Proof
