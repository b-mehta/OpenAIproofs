module

public import OAI.NumberTheory.Beal.Cone.Ordinary
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic
public import OAI.NumberTheory.Beal.Cone.Batch
public import OAI.NumberTheory.Beal.Cone.AtSite
public import OAI.NumberTheory.Beal.Cone.Price
public import OAI.NumberTheory.Beal.Cone.PriceModel
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Expansion
public import OAI.NumberTheory.Transcendence.Tensor.Flat.Defs
public import OAI.NumberTheory.Transcendence.Tensor.Layout
import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions
public import OAI.NumberTheory.Transcendence.Tensor.Price
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry
public import OAI.NumberTheory.Beal.Cone.Leg
public import OAI.NumberTheory.Transcendence.Tensor.Layout.Basic
import OAI.NumberTheory.Beal.Cone.Slide
public import OAI.NumberTheory.Beal.Cone.Geometry
public import OAI.NumberTheory.Beal.Cone.Sector
public import OAI.NumberTheory.Beal.Cone.Environment

section
-- merged from OAI.NumberTheory.Beal.Cone.Frame

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {L : PriceModel} {X : Type} {b c : Body L X}
variable {t u : Fam L.K X}

/-- Feed through a tensor `A`: if a family available from body `c` gets converted
to body `b` upon contraction with `A`, the price of using `b` instead of `c` is
at most the price of `A`. -/
theorem frame_contract [Fintype u.idx]
    (ht : b.Gen t) (hu : c.out.Sim L.int u) (A : u.idx × t.idx → L.K)
    (e : ∀ x j, t.coeff x j = ∑ i, u.coeff x i * A (i,j))
    {d : ℝ} (hd : L.price.val (u.lay.prod t.lay) A ≤ ↑d) :
    b.FrameLE c d := by
  intro Y _ _ f s hs
  rw [← WithBot.coe_le_coe, WithBot.coe_add,
    ← val_ord (s.out_gen.add (ht.comap f)) (hs.add_right _),
    ← val_ord (s.out_gen.add (c.out_gen.comap f)) (hs.add_right _)]
  refine le_trans ?_ (add_le_add (val_le_of_sim ((Fam.sim_refl s.out).tmul (hu.comap f))) hd)
  rw [← L.price.val_tmul]
  refine L.price.val_le_of_pull_contract u.lay
    (fun p => ((p.1.1,p.2),(p.2,p.1.2))) (fun _ => 1) ?_ (Layout.pure_const ..)
    (fun _ => (map_one _).le) ?_
  · exact fun _ _ _ h => ⟨⟨h.1.1,h.2⟩,h.2,h.1.2⟩
  · intro p
    let := Fintype.ofFinite Y
    simp only [mul_one,tmul_apply,Fam.total_apply, Fam.tmul,Fam.comap, e,
      Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]

/-- A separating body is powerful enough to produce anything for finite cost. -/
theorem exists_frame [Finite X] (hc : c.Sep) (b : Body L X) :
    ∃ d, b.FrameLE c d := by
  obtain ⟨V,hV,hs⟩ := sep_sim_view c.out_gen hc
  let := Fintype.ofFinite V.Space
  refine ⟨_,frame_contract b.out_gen hs ((Fam.view L.K V).tmul b.out).total ?_
    (L.price.val_le_real ..)⟩
  intro x j
  rw [← Fam.total_view_tmul_encode b.out hV x j]
  simp [Fam.view,Fam.basis]

theorem frame_shift {d : ℝ} (h : b.FrameLE c d) (a : Plane) :
    (b.shift a).FrameLE (c.shift a) d := by
  intro Y _ _ f s hs
  have k := h f _ (hs.shift (-a))
  rw [← ord_shift (_ + b.comap f) a, ← ord_shift (_ + c.comap f) a] at k
  simpa using k

theorem frame_sum {I : Type*} (s : Finset I) {b c : I → Body L X} {d : I → ℝ}
    (h : ∀ i ∈ s, (b i).FrameLE (c i) (d i)) :
    (∑ i ∈ s, b i).FrameLE (∑ i ∈ s, c i) (∑ i ∈ s, d i) := by
  induction s using Finset.induction_on with
  | empty => simp [FrameLE]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

end OAI.NumberTheory.Beal.Cone.Proof
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Cone.Hold

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {L : PriceModel} {X Y Z : Type} {b c d : Body L X}

/-- `b` holds `c`, i.e., absorbs a copy. -/
@[expose] def Holds (b c : Body L X) : Prop := b+c ≤ b

theorem Holds.eq (h : Holds b c) : b+c = b := le_antisymm h (b.le_add c)

theorem Holds.mono (h : Holds b c) (hd : d ≤ c) : Holds b d :=
  (add_le_add le_rfl hd).trans h

theorem Holds.add (h : Holds b c) (k : Holds b d) : Holds b (c+d) := by
  rw [Holds,← add_assoc,h.eq]; exact k

theorem Holds.left (h : Holds b c) (d : Body L X) : Holds (d+b) c := by
  rw [Holds,add_assoc,h.eq]

theorem Holds.right (h : Holds b c) (d : Body L X) : Holds (b+d) c := by
  rw [add_comm]; exact h.left _

theorem Holds.comap (h : Holds b c) (f : Y → X) : Holds (b.comap f) (c.comap f) := by
  rw [Holds,← comap_add,h.eq]

theorem Holds.shift (h : Holds b c) (p : Plane) : Holds (b.shift p) (c.shift p) := by
  rw [Holds,← add_shift,h.eq]

theorem Holds.in_sum {I : Type*} {s : Finset I} {v : I → Body L X}
    {i : I} (h : Holds (v i) c) (hi : i ∈ s) :
    Holds (∑ i ∈ s, v i) c := by
  rw [← Finset.add_sum_erase _ _ hi]; exact h.right _

variable [Finite X] {p : Plane} {S : Finset Plane} {f : X → Y}

theorem holds_view {V : View Plane X} : Holds (view L V) (view L V) :=
  (view_add_self ..).le

theorem holds_tap : Holds (tap L p f) (tap L p f) := holds_view

theorem holds_taps : Holds (taps L S f) (taps L S f) := holds_view

theorem Holds.sep (h : Holds b c) (hc : c.Sep) : b.Sep := by
  rw [← h.eq]; exact hc.add_left _

theorem Holds.at_mem (h : Holds b (taps L S f)) (hp : p ∈ S) :
    Holds b (tap L p f) := h.mono (tap_le_taps _ _ hp)

theorem Holds.union {T : Finset Plane} (h : Holds b (taps L S f)) (k : Holds b (taps L T f)) :
    Holds b (taps L (S ∪ T) f) := by
  rw [taps_union]; exact h.add k

/-- On-site interchange under side information. -/
theorem Holds.swap {g g' : X → Z} (h : Holds b (taps L S f))
    (he : ∀ x y, f x = f y → (g x = g y ↔ g' x = g' y)) :
    b + taps L S g = b + taps L S g' := by
  rw [← h.eq, add_assoc, add_assoc]
  simp only [taps, ← view_sup]
  apply congrArg (fun V => b + view L V)
  ext p x y
  simp only [View.rel_sup, View.rel_copies, ← imp_and]
  exact imp_congr_right fun _ => and_congr_right (he x y)

theorem Holds.swap_tap {g g' : X → Z} (h : Holds b (tap L p f))
    (he : ∀ x y, f x = f y → (g x = g y ↔ g' x = g' y)) :
    b + tap L p g = b + tap L p g' := by
  rw [← taps_singleton] at h
  simpa using h.swap he

theorem taps_congr {g : X → Z} (he : ∀ x y, f x = f y ↔ g x = g y) :
    taps L S f = taps L S g :=
  le_antisymm (taps_mono _ Finset.Subset.rfl (fun x y => (he x y).mpr))
    (taps_mono _ Finset.Subset.rfl (fun x y => (he x y).mp))

theorem taps_split {I : Type} [Fintype I] {Z : I → Type} (g : ∀ i, X → Z i)
    (h : ∀ x y, f x = f y ↔ ∀ i, g i x = g i y) :
    taps L S f = ∑ i, taps L S (g i) := by
  simp only [taps, ← view_join]
  apply congrArg
  ext p x y
  simp only [View.rel_copies,h,View.rel_join]
  exact forall_comm

theorem taps_insert (p : Plane) (S : Finset Plane) (f : X → Y) :
    taps L (insert p S) f = tap L p f + taps L S f := by
  rw [← Finset.singleton_union,taps_union,taps_singleton]

end OAI.NumberTheory.Beal.Cone.Proof
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Cone.Wire

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {L : PriceModel} {X Y I : Type}
variable {M N : Leg L X} {f g : I → X → L.K} {a p : Plane}

private theorem sim_atSite [Finite I] (a : Plane) (hg : ∀ i, g i ∈ M.space) :
    (M.atSite a).out.Sim L.int (Fam.atom a g) := by
  obtain ⟨_,_,h⟩ := M.exists_gen
  exact ((M.atSite a).out_gen.sim (h.atSite a).mem).trans (h.sim a hg)

private theorem diag [Fintype I] [DecidableEq I] (a p : Plane) (d : I → L.K) :
    L.price.val (Layout.wire a p I) (fun v => if v.1 = v.2 then d v.1 else 0) =
      soft (dist a p) (fun i => logBot (L.av (d i))) := by
  have e : (fun v : I × I => if v.1 = v.2 then d v.1 else 0) =
      ∑ i, d i • (fun v => if v = (i,i) then (1 : L.K) else 0) := by
    funext ⟨x,y⟩
    simp [ite_and, eq_comm]
  rw [e, L.price.direct (s := {a,p}) (by simp)]
  · simp [L.price.val_smul,L.price.val_delta,Flat.Cap.width_pair]
  · exact (Layout.supp_prod _ _).trans (Set.union_subset
      ((Layout.supp_atom _ _).trans (by simp))
      ((Layout.supp_atom _ _).trans (by simp)))
  · intro c hc i j v w h hv hw
    have ev : v = (i,i) := Classical.byContradiction fun h => hv (by simp [h])
    have ew : w = (j,j) := Classical.byContradiction fun h => hw (by simp [h])
    subst v w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    exact hc.elim h.1 h.2

private theorem soft_real [Fintype I] [Nonempty I] {D : ℝ} (h : D ≠ 0) (s : I → ℝ) :
    soft D (fun i => ↑(s i)) = ↑(D * Real.log (∑ i, Real.exp (s i / D))) := by
  simp only [soft, ite_eq_right h, scaleBot_coe,expBot_coe,div_eq_inv_mul]
  rw [logBot_of_ne_zero (by positivity),scaleBot_coe]

/-- Simulate leg M at p if its generators are multiples of
observables of leg N. Pay just wire cost. -/
private theorem send [Fintype I] (hf : M.Gen f) (d : I → L.K)
    (hg : ∀ i, g i ∈ N.space) (e : ∀ i x, f i x = g i x * d i)
    {r : ℝ} (hr : soft (dist a p) (fun i => logBot (L.av (d i))) ≤ ↑r) :
    (M.atSite p).FrameLE (N.atSite a) r := by
  refine frame_contract (hf.atSite p) (sim_atSite a hg) _ ?_
    ((diag a p d).trans_le hr)
  simp [Fam.atom,e]

theorem leg_discount (a : Plane) (u : L.K) (hu : u ≠ 0)
    (h : ∀ f ∈ M.space, u • f ∈ N.space) :
    (M.atSite a).FrameLE (N.atSite a) (-Real.log (L.av u)) := by
  obtain ⟨_,_,hf⟩ := M.exists_gen
  refine send hf (fun _ => u⁻¹) (fun i => h _ (hf.mem i)) ?_ ?_
  · intro i x; rw [Pi.smul_apply, smul_eq_mul,mul_right_comm,mul_inv_cancel₀ hu,one_mul]
  · rw [dist_self,soft_zero,map_inv₀,
      logBot_of_ne_zero (inv_ne_zero (L.av.ne_zero hu)), Real.log_inv]
    exact Finset.sup_le fun _ _ => le_rfl

theorem wire [Finite X] [Fintype I] (hg : M.Gen f) (v : X → Y)
    (hv : ∀ x x', v x = v x' → ∀ i, f i x = f i x')
    (s : I → ℝ) (hs : ∀ i x, L.av (f i x) ≤ Real.exp (-s i))
    (hne : a ≠ p) :
    (tap L a v + M.atSite p).FrameLE (tap L a v)
      (dist a p * Real.log (∑ i, Real.exp (-s i / dist a p))) := by
  suffices h : (M.atSite p).FrameLE ((Leg.tap L v).atSite a)
      (dist a p * Real.log (∑ i, Real.exp (-s i / dist a p))) by
    simpa using h.add_left (tap L a v)
  choose d hd using fun i => L.onto _ (Real.exp_pos (-s i))
  refine send hg d (g := fun i x => f i x / d i) ?_ ?_ ?_
  · refine fun i => ⟨fun x => L.mem_int.mpr ?_, fun x y h => by simp only [hv x y h]⟩
    rw [map_div₀, hd]
    exact (div_le_one (Real.exp_pos _)).mpr (hs i x)
  · intro i x; rw [div_mul_cancel₀]
    exact L.av.ne_zero_iff.mp (by rw [hd]; positivity)
  · simp only [hd,logBot_exp]
    cases isEmpty_or_nonempty I
    · rw [soft_empty]; exact bot_le
    · exact (soft_real (dist_ne_zero.mpr hne) (fun i => -s i)).le

theorem frame_tap [Finite X] [Finite Y] [Nonempty Y]
    (v : X → Y) (a p : Plane) :
    (tap L p v).FrameLE (tap L a v) (dist a p * Real.log (Nat.card Y)) := by
  let := Fintype.ofFinite Y
  rw [← Leg.tap_atSite, ← Leg.tap_atSite]
  refine send Leg.gen_tap (fun _ => 1) Leg.gen_tap.mem (by simp) ?_
  simp [soft_const,Nat.card_eq_fintype_card]

theorem ord_diag_le [Fintype X] [Nonempty X] [Fintype I] [Nonempty I] [DecidableEq I]
    (M : Leg L X) (f g : I → X → L.K) (d : I → L.K)
    (hf : ∀ i, f i ∈ M.space)
    (hg : ∀ i x, g i x ∈ L.int)
    (hd : ∀ i, d i ≠ 0)
    (h : ∀ i j, ∑ x, g i x * f j x = if i = j then d i else 0)
    (hne : a ≠ p) :
    dist a p * Real.log (∑ i, Real.exp (Real.log (L.av (d i)) / dist a p)) ≤
      (tap L a id + M.atSite p).ord := by
  have hs : (tap L a id).out.Sim L.int (Fam.atom a g) := by
    rw [← Leg.tap_atSite]
    exact sim_atSite a (fun i => ⟨hg i, fun _ _ e => congrArg _ e⟩)
  rw [← WithBot.coe_le_coe, ← val_ord ((tap L a id).out_gen.add (M.atSite p).out_gen)
    ((sep_tap _).add_right _)]
  refine le_trans ?_ (val_le_of_sim (hs.tmul (sim_atSite p hf)))
  have et : ((Fam.atom a g).tmul (Fam.atom p f)).total =
      fun v => if v.1 = v.2 then d v.1 else 0 :=
    funext fun v => (Fam.total_apply _ v).trans (h v.1 v.2)
  rw [et]
  refine le_trans ?_ (diag a p d).ge
  simp only [fun i => logBot_of_ne_zero (L.av.ne_zero (hd i))]
  exact (soft_real (dist_ne_zero.mpr hne) _).ge

end OAI.NumberTheory.Beal.Cone.Proof
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Cone.Mix

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

open Filter Topology
variable {L : PriceModel} {X Y : Type} [Finite X] [Nonempty X] {b : Body L X}
variable {a : Plane}
section
variable [Finite Y] [AddCommGroup Y] {c : Body L Y}

private abbrev mixed (b : Body L X) (c : Body L Y) (f : X → Y) (p : Plane) :
    Body L (X × Y) :=
  b.comap Prod.fst + c.comap Prod.snd + tap L p (fun x => x.2 - f x.1)

/-- When the second body is shifted so its assignment tap ends at `p`, we
can unravel the mixed price as an independent product. -/
private theorem anchor (hb : b.Sep) (hc : Holds c (tap L a id)) (f : X → Y)
    {p z : Plane} (e : a + z = p) :
    (mixed b (c.shift z) f p).ord = (b + tap L p f).ord + c.ord := by
  have h := hc.shift z
  rw [shift_tap,e] at h
  have k := (h.comap Prod.snd).left (b.comap Prod.fst)
  rw [comap_tap,Function.id_comp] at k
  rw [mixed,k.swap_tap (g' := f ∘ Prod.fst), add_right_comm, ← comap_tap, ← comap_add,
    ord_prod (hb.add_right _) (h.sep (sep_tap _)), ord_shift]
  intro x y he; simp [he]

/-- With two anchors beyond the shifted coincidence along a line
(one exactly at the interpolation), convexity forces a lower bound. -/
private theorem two_anchors (hb : b.Sep) (hc : Holds c (tap L a id)) (f : X → Y)
    {p : Plane} {r : ℝ} (hr : 1 < r) (hc' : Holds c (tap L (p - r • (p-a)) id)) :
    (b + tap L p f).ord + c.ord ≤ (mixed b c f p).ord := by
  let t := r⁻¹
  let z := r • (p-a)
  have hr0 : 0 < r := one_pos.trans hr
  have ht : t < 1 := inv_lt_one_of_one_lt₀ hr
  have hs : Slide t (mixed b c f p) (mixed b (c.shift z) f p)
      (mixed b (c.shift (p-a)) f p) := by
    have k := (Slide.refl c (t := t)).shift 0 z
    rw [shift_zero,smul_zero,zero_add, inv_smul_smul₀ hr0.ne'] at k
    exact ((Slide.refl _).add (k.comap Prod.snd)).add (.refl _)
  have h := slide_ord hs ⟨(inv_pos.mpr hr0).le,ht.le⟩
  rw [anchor hb hc f (by abel), anchor hb hc' f (sub_add_cancel p z)] at h
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ht)
  linear_combination h

/-- Supply a nearby second anchor at arbitrarily low cost. -/
private theorem one_anchor (hb : b.Sep) (hc : Holds c (tap L a id)) (f : X → Y)
    (p : Plane) :
    (b + tap L p f).ord + c.ord ≤ (mixed b c f p).ord := by
  have kc := hc.sep (sep_tap _)
  let q (r : ℝ) := p - r • (p-a)
  have ht : Tendsto q (𝓝[>] 1) (𝓝 a) := by
    have h : Continuous q := by unfold q; fun_prop
    simpa [q] using h.continuousWithinAt (x := 1) (s := Set.Ioi 1) |>.tendsto
  have ht' := ((tendsto_const_nhds (x := a)).dist ht).mul_const (Real.log (Nat.card Y))
    |>.const_add (mixed b c f p).ord
  rw [dist_self,zero_mul,add_zero] at ht'
  refine ge_of_tendsto ht' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  let d := tap L (q r) (id : Y → Y)
  refine (add_le_add le_rfl (ord_mono kc (c.le_add d))).trans ?_
  refine (two_anchors hb (hc.right d) f hr (holds_tap.left _)).trans ?_
  have hs : (mixed b c f p).Sep := (hb.prod kc).add_right _
  have e (v : Body L Y) :
      mixed b c f p + v.comap Prod.snd = mixed b (c+v) f p := by
    unfold mixed
    rw [comap_add, add_right_comm (_ + _), add_assoc (b.comap Prod.fst)]
  have k := frame_tap id a (q r) Prod.snd _ hs
  rwa [e,e,hc.eq] at k

/-- Extra tap cost on first body is bounded by the cost of shearing a
second body and tapping the second coordinate. -/
theorem mixing (hb : b.Sep) (hc : Holds c (tap L a id)) (f : X → Y) (p : Plane) :
    (b + tap L p f).ord + c.ord ≤
      (b.comap Prod.fst + c.comap (fun x : X × Y => f x.1 + x.2) + tap L p Prod.snd).ord := by
  let e : X × Y ≃ X × Y :=
    { toFun := fun x => (x.1, f x.1 + x.2)
      invFun := fun x => (x.1, x.2 - f x.1)
      left_inv := by intro x; simp
      right_inv := by intro x; simp }
  have h := one_anchor hb hc f p
  rw [← ord_equiv (mixed ..) e] at h
  simpa [mixed,e,Function.comp_def] using h

private theorem ord_tap_group {f : X → Y} {S : Finset Plane} (hb : b.Sep)
    (hs : S.Nonempty) (h : Holds b (taps L S f)) (p : Plane) :
    (b + tap L p f).ord ≤
      b.ord + (Flat.width (insert p S) - Flat.width S) * Real.log (Nat.card Y) := by
  obtain ⟨a,ha⟩ := hs
  have h' := mixing hb (holds_taps.at_mem ha) f p
  have k := h.comap (Prod.fst : X × Y → X)
  rw [comap_taps] at k
  have hi := Finset.insert_nonempty p S
  have e : taps L S (@Prod.snd X Y) + tap L p Prod.snd =
      (taps L (insert p S) id).comap Prod.snd := by
    rw [comap_taps,Function.id_comp,taps_insert,add_comm]
  rw [ord_taps L Y ⟨a,ha⟩, comap_taps, Function.id_comp,
    k.swap (g' := Prod.snd) ?_,add_assoc,e,
    ord_prod hb (sep_taps hi),ord_taps L Y hi] at h'
  · linear_combination h'
  · intro x y he
    simp [show f x.1 = f y.1 from he]
end

variable {f : X → Y} {S : Finset Plane}

/-- Width increment bound. With a nonempty set S of sites already tapping f,
adding copies on T costs at most the width increase times log alphabet size. -/
theorem ord_taps_le [Finite Y] (hb : b.Sep)
    (hs : S.Nonempty) (h : Holds b (taps L S f)) (T : Finset Plane) :
    (b + taps L T f).ord ≤
      b.ord + (Flat.width (S ∪ T) - Flat.width S) * Real.log (Nat.card Y) := by
  have : Nonempty Y := ⟨f (Classical.arbitrary X)⟩
  let := Fintype.ofFinite Y
  have : NeZero (Fintype.card Y) := ⟨Fintype.card_pos.ne'⟩
  let := (Fintype.equivFin Y).addCommGroup
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T _ ih =>
    rw [taps_insert,add_comm (tap ..),← add_assoc,Finset.union_insert]
    have k := ord_tap_group (hb.add_right (taps L T f)) (hs.mono (Finset.subset_union_left
      (s₂ := T))) ((h.right _).union (holds_taps.left _)) p
    linear_combination k + ih

theorem ord_taps_image (hb : b.Sep)
    (hs : S.Nonempty) (h : Holds b (taps L S f)) (T : Finset Plane) :
    (b + taps L T f).ord ≤
      b.ord + (Flat.width (S ∪ T) - Flat.width S) * Real.log (Nat.card (Set.range f)) := by
  have e (T) : taps L T f = taps L T (Set.rangeFactorization f) :=
    taps_congr (fun _ _ => by rw [Subtype.ext_iff]; rfl)
  rw [e] at h ⊢
  exact ord_taps_le hb hs h T

end OAI.NumberTheory.Beal.Cone.Proof
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Cone.Rear

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

open MeasureTheory Filter Topology
variable {I J : Sector} {S T : Finset Plane} {r : ℝ}

/-- Rear sites at scale r. -/
@[expose] def tail (I : Sector) (r : ℝ) := I.rear.image (r • ·)

theorem mem_tail (I : Sector) (r : ℝ) : up (-r) ∈ tail I r :=
  Finset.mem_image.mpr ⟨_,Finset.mem_insert_self ..,by rw [← up_mul]; simp⟩

private theorem rear_ne (I : Sector) : I.rear.Nonempty :=
  Finset.insert_nonempty ..

theorem tail_ne (I : Sector) (r : ℝ) : (tail I r).Nonempty := ⟨_,mem_tail I r⟩

private theorem top_union (hs : S.Nonempty) (ht : T.Nonempty) (s) :
    topTemp (S ∪ T) s = max (topTemp S s) (topTemp T s) := by
  simp only [topTemp,dite_eq_left hs,dite_eq_left ht,dite_eq_left (hs.mono (Finset.subset_union_left
    (s₂ := T))),Finset.sup'_union hs ht]

private theorem top_smul (hr : 0 ≤ r) (hs : S.Nonempty) (s) :
    topTemp (S.image (r • ·)) s = r * topTemp S s := by
  rw [topTemp,topTemp,dite_eq_left hs,dite_eq_left (hs.image _),Finset.sup'_image,
    Finset.mul₀_sup' hr]
  simp

private theorem neg_tail (I : Sector) (r : ℝ) :
    (tail I r).image (-·) = (I.rear.image (-·)).image (r • ·) := by
  simp only [tail, Finset.image_image, Function.comp_def, smul_neg]

theorem width_smul (hr : 0 ≤ r) (hs : S.Nonempty) :
    Flat.width (S.image (r • ·)) = r * Flat.width S := by
  have e : (S.image (r • ·)).image (-·) = (S.image (-·)).image (r • ·) := by
    simp only [Finset.image_image, Function.comp_def, smul_neg]
  rw [width_eq_integral_add,width_eq_integral_add,e,
    funext (top_smul hr hs),funext (top_smul hr (hs.image (-·))),
    integral_const_mul,integral_const_mul,mul_add]

theorem width_zero_tail (hr : 0 ≤ r) :
    Flat.width (insert 0 (tail I r)) = r * Flat.width (insert 0 I.rear) := by
  simpa [tail] using width_smul hr (Finset.insert_nonempty 0 I.rear)

theorem width_mono (hs : S.Nonempty) (h : S ⊆ T) : Flat.width S ≤ Flat.width T := by
  rw [width_eq_integral_add,width_eq_integral_add]
  exact add_le_add
    (integral_mono (integrable_topTemp _) (integrable_topTemp _) (topTemp_mono hs h))
    (integral_mono (integrable_topTemp _) (integrable_topTemp _)
      (topTemp_mono (hs.image _) (Finset.image_subset_image h)))

/-! ### Rear support values -/

private def x (u : ℝ) := (1 + max u 0)⁻¹

private theorem xpos (u : ℝ) : 0 < x u := by unfold x; positivity

private theorem xanti : Antitone x :=
  fun _ _ h => inv_anti₀ (by positivity) (add_le_add le_rfl (max_le_max h le_rfl))

private def high (s u : ℝ) := (s-u) * x u
private def low (s u : ℝ) := -(s+1) * x u + 1

private theorem hi_eq (s u : ℝ) :
    high s u = (s+1 + max 0 (-u)) * x u + (-1) := by
  have he : max 0 (-u) = max u 0 - u := by rw [← max_sub_sub_right]; simp
  rw [he]
  have k : (1 + max u 0) * x u = 1 := mul_inv_cancel₀ (by positivity)
  unfold high; linear_combination -k

private theorem x_bound (u : ℝ) : x u - 1 ≤ -u * x u := by
  have k := hi_eq 0 u
  unfold high at k
  linear_combination -k + mul_nonneg (le_max_left 0 (-u)) (xpos u).le

/-- Antitonicity up to cutoff. -/
private theorem clipped {f : ℝ → ℝ} (hf : Antitone f) {u v : ℝ} (h : u ≤ v) (c : ℝ) :
    f v * x v + c ≤ max c (f u * x u + c) := by
  rcases le_total (f v) 0 with hn|hp
  · exact le_max_of_le_left (add_le_of_nonpos_left
      (mul_nonpos_of_nonpos_of_nonneg hn (xpos v).le))
  · exact le_max_of_le_right (add_le_add
      (mul_le_mul (hf h) (xanti h) (xpos v).le (hp.trans (hf h))) le_rfl)

private theorem high_le {u v : ℝ} (h : u ≤ v) (s : ℝ) :
    high s v ≤ max (-1) (high s u) := by
  rw [hi_eq,hi_eq]
  exact clipped (f := fun u => s+1 + max 0 (-u))
    (fun _ _ e => add_le_add le_rfl (max_le_max le_rfl (neg_le_neg e))) h _

private theorem low_le {u v : ℝ} (h : u ≤ v) (s : ℝ) :
    low s v ≤ max 1 (low s u) :=
  clipped (f := fun _ => -(s+1)) (fun _ _ _ => le_rfl) h _

private theorem top_up (I : Sector) (s : ℝ) :
    topTemp I.rear s = max (-1) (max (high s I.hi) (high (-s) (-I.lo))) := by
  have e (d u : ℝ) : topTemp (Sector.rearSide d u) s = high (d*s) u := by
    rw [Sector.rearSide,topTemp_pair]
    simp [temp, show (1 + max u 0)⁻¹ = x u from rfl]
    rw [max_eq_right (by linarith [x_bound u])]
    unfold high; ring
  have hn (d u : ℝ) : (Sector.rearSide d u).Nonempty := Finset.insert_nonempty ..
  rw [Sector.rear,topTemp_insert ((hn ..).mono Finset.subset_union_left),
    top_union (hn ..) (hn ..),e,e,temp_up,one_mul,neg_one_mul]

private theorem top_down (I : Sector) (s : ℝ) :
    topTemp (I.rear.image (-·)) s = max 1 (max (low s I.hi) (low (-s) (-I.lo))) := by
  have e (d u : ℝ) : topTemp ((Sector.rearSide d u).image (-·)) s = low (d*s) u := by
    rw [Sector.rearSide,Finset.image_insert,Finset.image_singleton,topTemp_pair,temp_neg,temp_neg]
    simp [temp, show (1 + max u 0)⁻¹ = x u from rfl]
    rw [max_eq_left (by linarith [x_bound u])]
    unfold low; ring
  have hn (d u : ℝ) : ((Sector.rearSide d u).image (-·)).Nonempty :=
    Finset.Nonempty.image (Finset.insert_nonempty ..) _
  rw [Sector.rear, Finset.image_insert, Finset.image_union,
    topTemp_insert ((hn ..).mono Finset.subset_union_left),
    top_union (hn ..) (hn ..),e,e,temp_neg,temp_up,neg_neg,one_mul,neg_one_mul]

private theorem packed {c u u' v v' : ℝ} (h : u ≤ max c u') (k : v ≤ max c v') :
    max c (max u v) ≤ max c (max u' v') :=
  max_le (le_max_left ..) (max_le
    (h.trans (max_le_max le_rfl (le_max_left ..)))
    (k.trans (max_le_max le_rfl (le_max_right ..))))

/-- Nested sectors: the larger sector's rear sites add no width to
the smaller sector's rear sites. -/
theorem width_tail_union (hr : 0 ≤ r) (h : I ≤ J) :
    Flat.width (tail I r ∪ tail J r) = Flat.width (tail I r) := by
  obtain ⟨l,u⟩ := Sector.le_iff.mp h
  have v := neg_le_neg l
  have e : topTemp (tail I r ∪ tail J r) = topTemp (tail I r) := by
    funext s
    rw [top_union (tail_ne ..) (tail_ne ..)]
    apply max_eq_left
    rw [tail,tail,top_smul hr (rear_ne J),top_smul hr (rear_ne I),top_up,top_up]
    exact mul_le_mul_of_nonneg_left (packed (high_le u _) (high_le v _)) hr
  have e' : topTemp ((tail I r ∪ tail J r).image (-·)) =
      topTemp ((tail I r).image (-·)) := by
    funext s
    rw [Finset.image_union, top_union ((tail_ne ..).image _) ((tail_ne ..).image _)]
    apply max_eq_left
    rw [neg_tail,neg_tail,top_smul hr ((rear_ne J).image _),top_smul hr ((rear_ne I).image _),
      top_down,top_down]
    exact mul_le_mul_of_nonneg_left (packed (low_le u _) (low_le v _)) hr
  rw [width_eq_integral_add,width_eq_integral_add,e,e']

/-! ### Width increment -/

private theorem sign_up (I : Sector) : ∀ᵐ s ∂slopeVol,
    (s ∈ I → topTemp I.rear s < 0) ∧ (s ∉ I → 0 < topTemp I.rear s) := by
  have k (u : ℝ) : ∀ᵐ s ∂slopeVol, s ≠ u := by simp [ae_iff]
  filter_upwards [k I.lo,k I.hi] with s l u
  rw [top_up]
  unfold high
  constructor
  · rintro ⟨hl,hu⟩
    exact max_lt (by norm_num) (max_lt
      (mul_neg_of_neg_of_pos (sub_neg.mpr (hu.lt_of_ne u)) (xpos _))
      (mul_neg_of_neg_of_pos (sub_neg.mpr (neg_lt_neg (hl.lt_of_ne l.symm))) (xpos _)))
  · intro h
    refine lt_max_of_lt_right ?_
    by_cases hl : I.lo ≤ s
    · exact lt_max_of_lt_left (mul_pos (sub_pos.mpr (lt_of_not_ge (fun e => h ⟨hl,e⟩))) (xpos _))
    · exact lt_max_of_lt_right (mul_pos (sub_pos.mpr (neg_lt_neg (lt_of_not_ge hl))) (xpos _))

private theorem top_limit {B : Finset Plane} (hs : S.Nonempty) (ht : T.Nonempty)
    (hb : B.Nonempty) {W : Set ℝ} (hw : MeasurableSet W)
    (h : ∀ᵐ s ∂slopeVol, (s ∈ W → topTemp B s < 0) ∧ (s ∉ W → 0 < topTemp B s)) :
    Tendsto (fun r : ℝ =>
        (∫ s, topTemp (S ∪ B.image (r • ·)) s ∂slopeVol) -
        (∫ s, topTemp (T ∪ B.image (r • ·)) s ∂slopeVol))
      atTop (𝓝 ((∫ s in W, topTemp S s ∂slopeVol) - ∫ s in W, topTemp T s ∂slopeVol)) := by
  rw [← integral_sub (integrable_topTemp S).restrict (integrable_topTemp T).restrict,
    ← integral_indicator hw]
  simp_rw [← integral_sub (integrable_topTemp _) (integrable_topTemp _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun s => |topTemp S s - topTemp T s|)
    (.of_forall fun r => ((integrable_topTemp _).sub (integrable_topTemp _)).aestronglyMeasurable)
    ?_ ((integrable_topTemp S).sub (integrable_topTemp T)).abs ?_
  · refine .of_forall fun r => .of_forall fun s => ?_
    rw [Real.norm_eq_abs,top_union hs (hb.image _), top_union ht (hb.image _)]
    exact abs_max_sub_max_le_abs ..
  · filter_upwards [h] with s k
    simp only [top_union hs (hb.image _), top_union ht (hb.image _)]
    refine tendsto_const_nhds.congr' ?_
    have hr : Tendsto (fun x : ℝ => x) atTop atTop := tendsto_id
    by_cases hmem : s ∈ W
    · rw [Set.indicator_of_mem hmem]
      have hr := hr.atTop_mul_const_of_neg (k.1 hmem)
      filter_upwards [eventually_ge_atTop 0, hr.eventually_le_atBot (topTemp S s),
        hr.eventually_le_atBot (topTemp T s)] with r hr h₁ h₂
      rw [top_smul hr hb,max_eq_left h₁,max_eq_left h₂]
    · rw [Set.indicator_of_notMem hmem]
      have hr := hr.atTop_mul_const (k.2 hmem)
      filter_upwards [eventually_ge_atTop 0, hr.eventually_ge_atTop (topTemp S s),
        hr.eventually_ge_atTop (topTemp T s)] with r hr h₁ h₂
      rw [top_smul hr hb,max_eq_right h₁,max_eq_right h₂,sub_self]

theorem width_tail_sub (I : Sector) (hs : S.Nonempty) (ht : T.Nonempty) :
    Tendsto (fun r => Flat.width (S ∪ tail I r) - Flat.width (T ∪ tail I r))
      atTop (𝓝 (I.w S - I.w T)) := by
  have k : ∀ᵐ s ∂slopeVol, (s ∈ (∅ : Set ℝ) → topTemp (I.rear.image (-·)) s < 0) ∧
      (s ∉ (∅ : Set ℝ) → 0 < topTemp (I.rear.image (-·)) s) := by
    refine .of_forall fun s => ⟨fun h => h.elim,fun _ => ?_⟩
    rw [top_down]
    exact lt_max_of_lt_left one_pos
  have h := (top_limit hs ht (rear_ne I) I.measurableSet (sign_up I)).add
    (top_limit (hs.image (-·)) (ht.image (-·)) ((rear_ne I).image _) MeasurableSet.empty k)
  rw [setIntegral_empty,setIntegral_empty,sub_zero,add_zero] at h
  refine h.congr (fun r => ?_)
  rw [width_eq_integral_add,width_eq_integral_add,Finset.image_union,Finset.image_union,
    neg_tail,add_sub_add_comm]
  rfl

end OAI.NumberTheory.Beal.Cone.Proof
end
end

end

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {L : PriceModel} {X Y Z : Type}

theorem Holds.trans {b c d : Body L X} (h : Holds b c) (k : Holds c d) : Holds b d :=
  h.mono ((le_add_of_nonneg_left c.nonneg).trans k)

/-- Add several increments successively. The hypothesis allows an extra summand
during each increase (e.g., already includes earlier increments). -/
theorem price_add_sum {M : Type*} [AddCommMonoid M] (price : M → ℝ)
    (b : M) {ι : Type*} [Fintype ι] {v : ι → M} {d : ι → ℝ}
    (h : ∀ i c, price (b+c + v i) ≤ price (b+c) + d i) :
    price (b + ∑ i, v i) ≤ price b + ∑ i, d i := by
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,add_comm (v i),← add_assoc,
      add_comm (d i),← add_assoc]
    exact (h i _).trans (add_le_add ih le_rfl)

theorem price_free_sum {M : Type*} [AddCommMonoid M] (price : M → ℝ)
    (b : M) {ι : Type*} [Fintype ι] {v : ι → M}
    (h : ∀ i c, price (b+c + v i) ≤ price (b+c)) :
    price (b + ∑ i, v i) ≤ price b := by
  simpa using price_add_sum price b (v := v) (d := fun _ => 0)
    (fun i c => by simpa using h i c)

theorem taps_le_sum [Finite X] {ι : Type} [Fintype ι] {Z : ι → Type} {f : X → Y}
    (g : ∀ i, X → Z i) (h : ∀ x y, (∀ i, g i x = g i y) → f x = f y) (S : Finset Plane) :
    taps L S f ≤ ∑ i, taps L S (g i) := by
  simp only [taps, ← view_join]
  exact view_mono L (fun _ _ _ k ha => h _ _ (fun i => k i ha))

abbrev coord (R : Rows X) (i : R.ι) (x : X) := R.equiv x i

variable [Finite X]

theorem back_sum (L : PriceModel) (R : Rows X) (r : ℝ) :
    view L (R.backs r) = ∑ i, taps L (tail (R.tag i) r) (coord R i) := by
  rw [Rows.backs,← map_view,view_join,sum_map]
  exact Finset.sum_congr rfl (fun _ _ => map_taps ..)

theorem holds_back (L : PriceModel) (R : Rows X) (r : ℝ) (i : R.ι) :
    Holds (view L (R.backs r)) (taps L (tail (R.tag i) r) (coord R i)) := by
  rw [back_sum]
  exact Holds.in_sum (v := fun i => taps L (tail (R.tag i) r) (coord R i)) (i := i)
    holds_taps (Finset.mem_univ i)

variable [Nonempty X]

/-- Exact price of full taps with backs. -/
theorem ord_backed_taps (L : PriceModel) (R : Rows X) (S : Finset Plane) (r : ℝ) :
    ((taps L S id).backed R r).ord =
      ∑ i, Flat.width (S ∪ tail (R.tag i) r) * Real.log (Nat.card (R.α i)) := by
  let T i := S ∪ tail (R.tag i) r
  let c i := taps L (T i) (id : R.α i → _)
  have ht i : (T i).Nonempty := (tail_ne ..).mono Finset.subset_union_right
  have he : (taps L S id).backed R r =
      (∑ i, (c i).comap (fun x : ∀ i, R.α i => x i)).comap R.equiv := by
    rw [backed,taps_split (coord R) (f := id) (fun x y =>
      R.equiv.injective.eq_iff.symm.trans funext_iff),
      back_sum, ← Finset.sum_add_distrib, comap_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← taps_union,comap_comap]
    simp only [c,comap_taps]; rfl
  rw [he,ord_equiv,ord_pi (b := c) (fun i => sep_taps (ht i))]
  exact Finset.sum_congr rfl (fun i _ => ord_taps _ _ (ht i))

theorem ord_std (L : PriceModel) (R : Rows X) {r : ℝ} (hr : 0 ≤ r) :
    ((tap L 0 id).backed R r).ord = r * R.base := by
  rw [← taps_singleton,ord_backed_taps,Rows.base,Finset.mul_sum]
  simp only [Finset.singleton_union,width_zero_tail hr,mul_assoc]

section
variable {b : Body L X} [Finite Y] {R : Rows Y} {r : ℝ}

/-- A typed rear tap is free with backs, retaining this freedom
under arbitrary assignment change and additions. -/
theorem free_rear {f : X → Y} (hr : 0 ≤ r) (hb : b.Sep)
    (h : Holds b ((view L (R.backs r)).comap f))
    {I : Sector} {g : Y → Z} (hg : R.env.Typed I g) :
    (b + taps L (tail I r) (g ∘ f)).ord ≤ b.ord := by
  let v (i : {i // R.tag i ≤ I}) := coord R i ∘ f
  refine (ord_mono (hb.add_right _) (add_le_add le_rfl
    (taps_le_sum v (fun _ _ k => hg (fun i hi => k ⟨i,hi⟩)) _))).trans ?_
  refine price_free_sum ord b (fun i c => ?_)
  have k := (h.trans ((holds_back L R r i).comap f)).right c
  rw [comap_taps] at k
  simpa [width_tail_union hr i.2,v] using
    ord_taps_image (hb.add_right c) (tail_ne ..) k (tail I r)
end

variable [Finite Y] [Nonempty Y] {R : Rows X} {R' : Rows Y}
variable {e : X ≃ Y} {r : ℝ}

omit [Nonempty Y] in
private theorem le_iso (he : R.env.IsIso R'.env e) (b : Body L Y) (hr : 0 ≤ r) :
    (b.backed R' r).ord ≤ ((b.comap e).backed R r).ord := by
  let c := (b.comap e).backed R r
  let d := (view L (R'.backs r)).comap e
  have hle : (b.backed R' r).comap e ≤ c + d := by
    rw [backed,comap_add]; exact add_le_add (le_add ..) le_rfl
  rw [← ord_equiv (b.backed R' r) e]
  refine (ord_mono ((sep_backed ..).comap e.injective) hle).trans ?_
  simp only [d,back_sum,comap_sum,comap_taps]
  refine price_free_sum ord c (fun i s => ?_)
  have hc : c.Sep := sep_backed ..
  have h : Holds (c+s) ((view L (R.backs r)).comap id) := by
    rw [comap_id]
    exact (holds_view.left _).right s
  have hg : R.env.Typed (R'.tag i) (coord R' i ∘ e) :=
    fun _ _ k => he.local k i le_rfl
  simpa only [Function.comp_id] using free_rear hr (hc.add_right s) h hg

theorem ord_iso (he : R.env.IsIso R'.env e) (b : Body L Y) (hr : 0 ≤ r) :
    ((b.comap e).backed R r).ord = (b.backed R' r).ord := by
  refine le_antisymm ?_ (le_iso he b hr)
  simpa using le_iso he.symm (b.comap e) hr

/-- The stage at scale r. -/
@[expose] def stage (b : Body L X) (R : Rows X) (r : ℝ) :=
  (b.backed R r).ord - r * R.base

theorem stage_iso (he : R.env.IsIso R'.env e) (b : Body L Y) (hr : 0 ≤ r) :
    stage (b.comap e) R r = stage b R' r := by
  have ee : (tap L 0 id).comap e = tap L 0 id := by
    rw [comap_tap,Function.id_comp,← taps_singleton,← taps_singleton]
    exact taps_congr (fun _ _ => e.injective.eq_iff)
  rw [stage,stage, ord_iso he b hr, ← ord_std L R hr, ← ee,
    ord_iso he _ hr, ord_std _ _ hr]

end OAI.NumberTheory.Beal.Cone.Proof
