module

public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Tensor
public import Mathlib.GroupTheory.Perm.Basic
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Pages
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Basic
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.PriceLaws
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.CopyLaw
import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Blocks
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Labels
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Routing
import Mathlib.Analysis.Subadditive
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistSpec
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.CapacitySpec
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistForm

attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistTagPrice

/-!
# Pricing a tagged family

* Lower bound for equal-priced payloads: the common price plus the
  price of the tag. This is the uniform-probability instance of `CopyLaw`.
* Upper bound on a union via some member of a partition.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

variable {K S B X I : Type} [Field K] [Finite B] [Finite X]

lemma tagObj_eq_stamp [Fintype I] (b : B → S) (L : Layout S X) (t : I → X → K) :
    tagObj b L t = (stamp L t b).obj := by
  unfold stamp tagObj
  congr 2
  funext z
  simp [tag, finsum_eq_sum_of_fintype]

variable [Nonempty B] [Finite I]

/-- If each branch is nonzero of price `r`, the tagged tensor costs at
least `r` plus the price of an independent diagonal on `b`. -/
lemma tag_lower [PriceCorrespondence] (copy : CopyLaw) [Nonempty I]
    (p : Price K S) (b : B → S) (L : Layout S X)
    (t : I → X → K) (r : ℝ) (hne : ∀ i, (Raw.of L (t i)).obj ≠ 0)
    (he : ∀ i, p (Raw.of L (t i)).obj = r) :
    p.width b * bits I + r ≤ p (tagObj b L t) := by
  let := Fintype.ofFinite I
  let M := Layout.shared b I
  let d i : (B → I) → K := fun z => if z = fun _ => i then 1 else 0
  let u i := tmul (t i) (d i)
  have hd (i) : (Raw.of M (d i)).obj ≠ 0 :=
    Raw.obj_ne.mpr fun h =>
      one_ne_zero ((show d i (fun _ => i) = 1 from ite_eq_left rfl).symm.trans (congrFun h _))
  have hu (i) : u i ≠ 0 :=
    (Raw.obj_ne (r := (Raw.of L (t i)).prod (Raw.of M (d i)))).mp
      (mul_ne_zero (hne i) (hd i))
  have cost (i) : p (Raw.of (L.prod M) (u i)).obj = r := by
    have hd0 : p (Raw.of M (d i)).obj = 0 :=
      p.pure_cost _ (Layout.pure_eq M.local_id (M.local_const _ _))
    change p ((Raw.of L (t i)).obj * (Raw.of M (d i)).obj) = _
    rw [p.mul (hne i) (hd i), hd0, he, add_zero]
  have atTag (i : I) (z) (hz : u i z ≠ 0) : z.2 = fun _ => i := by
    by_contra h
    exact hz (by simp [u, d, h])
  have read (c) : Reads (L.prod M) u (b c) := by
    intro i j x y hx hy h
    have := h.2 c rfl
    rwa [atTag _ _ hx, atTag _ _ hy] at this
  rw [tagObj_eq_stamp]
  let w := (Fintype.card I : ℝ)⁻¹
  have hc : (Fintype.card I : ℝ) ≠ 0 := by positivity
  have avg (x : ℝ) : ∑ _i : I, w * x = x := by simp [w, hc]
  let q : Rates K S := ⟨_, PriceCorrespondence.rates p⟩
  have h : p.width b * (-(∑ _i : I, w * Real.logb 2 w)) +
      ∑ i, w * p (Raw.of (L.prod M) (u i)).obj ≤ p (stamp L t b).obj :=
    (copy q (L.prod M) u b read).2 (fun _ => w) (fun _ => inv_nonneg.mpr (by positivity))
      (fun i _ => hu i) (by simpa using avg 1)
  simp only [cost, avg] at h
  simpa [w, bits, Nat.card_eq_fintype_card, Real.logb_inv] using h

/-- Keep a high-price part of a partition of the tag values, losing at most width
times the log number of parts. The tag alphabet in the conclusion is the part itself. -/
lemma tag_partition {F D : Type} [Finite F] [Nonempty F] [Finite D] [Nonempty D]
    (p : Price K S) (b : B → S) (L : Layout S X)
    (t : I → X → K) (f : I → F) (sites : D → S)
    (hs : (L.prod (Layout.shared b I)).supp ⊆ Set.range sites)
    (hne : tagObj b L t ≠ 0) :
    ∃ a : F,
      tagObj b L (fun i : {i // f i = a} => t i) ≠ 0 ∧
      p (tagObj b L t) ≤
        p (tagObj b L (fun i : {i // f i = a} => t i)) + p.width sites * bits F := by
  let := Fintype.ofFinite F
  let u (a : F) := tag B (fun i => if f i = a then t i else 0)
  let c := Classical.arbitrary B
  have h : tag B t = ∑ a, u a := by
    funext (x, r)
    simp only [u, Finset.sum_apply, tag_formula _ _ _ c]
    split
    · simp [ite_apply]
    · simp
  unfold tagObj at hne ⊢
  rw [h] at hne ⊢
  obtain ⟨a, nz, ha⟩ := p.sum_hit _ _ _ hs hne
  -- The a-tag part pads locally to the summand `u a`.
  let Ia := {i // f i = a}
  let e (z : X × (B → Ia)) : X × (B → I) := (z.1, fun c => z.2 c)
  have he : (L.prod (Layout.shared b Ia)).Local (L.prod (Layout.shared b I)) e :=
    fun _ _ _ h => ⟨h.1, fun _ h' => congrArg Subtype.val (h.2 _ h')⟩
  have inj : Function.Injective e :=
    fun _ _ h => Prod.ext (congrArg (@Prod.fst X (B → I)) h)
      (funext fun c => Subtype.ext (congrFun (congrArg Prod.snd h) c))
  have on (z) : u a (e z) = tag B (fun i : Ia => t i) z := by
    rcases z with ⟨x, r⟩
    simp only [u, e, tag_formula _ _ _ c, Subtype.val_inj, (r c).property, ite_true]
  have off : ∀ z ∉ Set.range e, u a z = 0 := by
    rintro ⟨x, r⟩ hr
    rw [show u a _ = _ from tag_formula _ x r c]
    split
    · next h =>
        split
        · next h' =>
            exact (hr ⟨(x, fun _ => ⟨r c, h'⟩), Prod.ext rfl (funext h).symm⟩).elim
        · rfl
    · rfl
  have res := (tensorClass_eq.mp (tensorClass_embed he inj on off)).1
  exact ⟨a, res.ne nz, ha.trans (by gcongr; exact p.res res)⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
end

end

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistControlled

/-!
# Controlled vector tensors and word types

We view a controlled vector as a special case of a tagged tensor.
We describe its powers (vector entries indexed by words, tag words
copied on the controls) and select a type of tag word retaining nearly
the full price.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

variable {K I X N C : Type} [Field K] (S : Finset Plane)

/-- Controlled-vector tensor: payload vector at the tip, tag on controls. -/
def cv [Finite I] [Finite X] (v : I → X → K) : Obj K Plane :=
  tagObj (ctr S) (Layout.atom tip X) v

/-- Successive lanes of controlled vectors for a list `w` of tag words. -/
def expand [Fintype N] (v : I → X → K) (w : C → N → I) : C → (N → X) → K :=
  fun c => tpi (fun n => v (w c n))

variable [Finite X] [Nonempty ↥S] (v : I → X → K)

lemma cv_pow [Finite I] (N : Type) [Fintype N] :
    cv S (expand v (id : (N → I) → (N → I))) = cv S v ^ Fintype.card N := by
  unfold cv
  rw [← tagObj_pow]
  exact tagObj_congr (Equiv.refl _) (fun _ _ _ h n hs => congrFun (h hs) n) (fun _ _ => rfl)

/-- Use the word list in a number of blocks, choosing independently in each. -/
def blocksList (A : Type) (w : C → N → I) : (A → C) → (A × N) → I :=
  fun c an => w (c an.1) an.2

lemma cv_blocks [Finite C] [Fintype N] (A : Type) [Fintype A] (w : C → N → I) :
    cv S (expand v (blocksList A w)) = cv S (expand v w) ^ Fintype.card A := by
  rw [← cv_pow]
  unfold cv
  refine tagObj_congr (Equiv.curry _ _ _) (fun _ _ _ h hs => congrArg _ (h hs)) ?_
  intro c x
  simp only [expand, tpi_apply, Fintype.prod_prod_type]
  rfl

lemma inhabited_of_cv [Finite I] (h : cv S v ≠ 0) : Nonempty I := by
  obtain ⟨i, _⟩ := (tagObj_ne _ _ _).mp h
  exact ⟨i⟩

variable [Finite I]

/-- Type fiber. -/
abbrev WordsOf {n : ℕ} (t : I → Fin (n+1)) :=
  {x : Fin n → I // wordType x = t}

/-- The controlled-vector power restricted to one type. -/
def cvType {n : ℕ} (t : I → Fin (n+1)) :=
  cv S (expand v (Subtype.val : WordsOf t → Fin n → I))

open Filter

/-- Select a high-price type. -/
lemma cv_select (h : cv S v ≠ 0) (p : Price K Plane) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (_ : 0 < n) (t : I → Fin (n+1)),
      Nonempty (WordsOf t) ∧
      n * (p (cv S v) - ε) ≤ p (cvType S v t) := by
  let sites : Option S → Plane := (Option.elim · tip (ctr S))
  have hw := p.width_nonneg sites
  let δ : ℝ := ε / (1 + p.width sites)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : p.width sites * δ ≤ ε := by
    calc
      _ ≤ (1 + p.width sites) * δ := by linarith
      _ = ε := by unfold δ; field_simp
  obtain ⟨n, hn, hb⟩ := ((eventually_gt_atTop 0).and (eventually_bits_types I hδ)).exists
  let L := Layout.atom tip (Fin n → X)
  let u := expand v (id : (Fin n → I) → _)
  have hu : tagObj (ctr S) L u = cv S v ^ n := by
    simpa only [cv, Fintype.card_fin] using cv_pow S v (Fin n)
  have hs : (L.prod (Layout.shared (ctr S) (Fin n → I))).supp ⊆ Set.range sites := by
    rintro s ⟨_, _, hs⟩
    by_contra h
    exact hs ⟨fun e => (h ⟨none, e.symm⟩).elim, fun i e => (h ⟨some i, e.symm⟩).elim⟩
  obtain ⟨t, hz, ht⟩ := tag_partition p _ _ u wordType _ hs (by rw [hu]; exact pow_ne_zero _ h)
  refine ⟨n, hn, t, inhabited_of_cv S _ hz, ?_⟩
  rw [hu, p.pow] at ht
  have hb' : p.width sites * bits (I → Fin (n+1)) ≤ ε * n := by
    apply (mul_le_mul_of_nonneg_left hb hw).trans
    rw [← mul_assoc]
    gcongr
  change _ ≤ p (cvType S v t) + _ at ht
  linarith only [hb', ht]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
end

end

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistCost

/-!
# Twist cost at finite lanes

`cost p π` on a nonzero two-page tensor: price after twisting by the
given list `π`, net of an independent diagonal on the controls with
dimension equal to the list length. Here we prove the key inequalities
for `t:twist`:

* list comparison and subadditivity (both from the single argument
  `cost_pair` grouping by relative permutation);
* superadditivity in lane count.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

open Equiv OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

variable {K N I : Type} [Field K] {S : Finset Plane} [Fintype N] [Finite I]
variable (p : Price K Plane) (π : I → Perm N)

/-- Cost of list twist, net of independent permutation label.
At zero we set this to zero. -/
def cost (x : Obj K (Pages S)) : ℝ :=
  if x = 0 then 0 else p (twist π (Quotient.out x)) - wid p S * bits I

lemma cost_zero : cost p π (0 : Obj K (Pages S)) = 0 := ite_eq_left rfl

variable [Nonempty ↥S]

lemma cost_eq {U : Raw K (Pages S)} (h : U.obj ≠ 0) :
    cost p π U.obj = p (twist π U) - wid p S * bits I := by
  have hout : (Quotient.out U.obj).obj = U.obj := Quotient.out_eq _
  have he : p (twist π (Quotient.out U.obj)) = p (twist π U) :=
    le_antisymm (p.res (twist_res π (by rw [hout]))) (p.res (twist_res π (by rw [hout])))
  rw [cost, ite_eq_right h, he]

variable [Nonempty I]

lemma cost_one : cost p π (1 : Obj K (Pages S)) = 0 := by
  rw [← Raw.one_obj, cost_eq p π one_ne_zero, twist_one, p.label]
  exact sub_self _

omit [Nonempty I] in
private lemma res_ne {x y : Obj K (Pages S)} (h : x.Res y) (hy : y ≠ 0) :
    cost p π y ≤ cost p π x := by
  obtain ⟨U, rfl⟩ := x.exists_rep
  obtain ⟨V, rfl⟩ := y.exists_rep
  rw [cost_eq p π hy, cost_eq p π (h.ne hy)]
  gcongr
  exact p.res (twist_res π h)

lemma cost_nonneg (x : Obj K (Pages S)) : 0 ≤ cost p π x := by
  obtain rfl | hx := eq_or_ne x 0
  · exact (cost_zero p π).ge
  · simpa only [cost_one] using res_ne p π (Obj.Res.one hx) one_ne_zero

lemma cost_res {x y : Obj K (Pages S)} (h : x.Res y) : cost p π y ≤ cost p π x := by
  obtain rfl | hy := eq_or_ne y 0
  · exact (cost_zero p π).le.trans (cost_nonneg p π x)
  · exact res_ne p π h hy

lemma cost_factor {x : Obj K (Pages S)} {y} (hx : x ≠ 0) (hy : y ≠ 0)
    {f} (hf : f = page1 S ∨ f = page2 S) :
    cost p π (x * Obj.map f y) = cost p π x + Fintype.card N * p y := by
  obtain ⟨U, rfl⟩ := x.exists_rep
  obtain ⟨V, rfl⟩ := y.exists_rep
  have h : (U.prod (V.map f)).obj ≠ 0 := by simpa using And.intro hx hy
  have eq : twist π (U.prod (V.map f)) = twist π U * V.obj ^ Fintype.card N := by
    rcases hf with rfl | rfl
    · exact twist_factor1 π U V
    · exact twist_factor2 π U V
  rw [← Raw.map_obj, ← Raw.prod_obj, cost_eq p π h, eq,
    p.mul (twist_ne π hx) (pow_ne_zero _ hy), p.pow, cost_eq p π hx]
  ring

lemma cost_bound (x : Obj K (Pages S)) :
    ∃ C : ℝ, ∀ (N : Type) [Fintype N], cost p (full N) x ≤ Fintype.card N * C := by
  obtain rfl | hx := eq_or_ne x 0
  · exact ⟨0, by simp [cost_zero]⟩
  obtain ⟨y, z, h⟩ := supply_pages x
  obtain ⟨hy, hz⟩ := mul_ne_zero_iff.mp (h.ne hx)
  refine ⟨p y + p z, ?_⟩
  intro M _
  have a := cost_factor (S := S) (y := y) p (full M) one_ne_zero (by simpa using hy) (.inl rfl)
  rw [one_mul, cost_one, zero_add] at a
  apply (cost_res p _ h).trans
  rw [cost_factor _ _ hy (by simpa using hz) (.inr rfl), a, mul_add]

section LaneChange

variable {M : Type} [Fintype M]

lemma cost_congr (x : Obj K (Pages S)) (e : N ≃ M) :
    cost p (full N) x = cost p (full M) x := by
  obtain ⟨U, rfl⟩ := x.exists_rep
  by_cases hx : U.obj = 0
  · rw [hx, cost_zero, cost_zero]
  rw [cost_eq _ _ hx, cost_eq _ _ hx, twist_congr U e,
    bits, bits, Nat.card_congr e.permCongr]

lemma cost_blocks (x : Obj K (Pages S)) :
    cost p (blocks N M) x = cost p (full N) x + cost p (full M) x := by
  obtain ⟨U, rfl⟩ := x.exists_rep
  by_cases hx : U.obj = 0
  · simp [hx, cost_zero]
  simp only [cost_eq _ _ hx, twist_blocks]
  rw [p.mul (twist_ne _ hx) (twist_ne _ hx), bits_prod]
  ring

end LaneChange

variable [PriceCorrespondence] (copy : CopyLaw)
include copy

/-- Subadditivity with possibly shorter list (or repetitions) in the first factor.
Groups of pairs with the same relative permutation are isomorphic to the list twist
of the product. Apply the price lower bound on such a tagged family. -/
lemma cost_pair (x y : Obj K (Pages S)) :
    cost p π (x * y) ≤ cost p π x + cost p (full N) y := by
  obtain rfl | hx := eq_or_ne x 0
  · simpa [cost_zero] using cost_nonneg p (full N) y
  obtain rfl | hy := eq_or_ne y 0
  · simpa [cost_zero] using cost_nonneg p π x
  obtain ⟨U, rfl⟩ := x.exists_rep
  obtain ⟨V, rfl⟩ := y.exists_rep
  obtain ⟨X, _, L, t, htag, ht⟩ := twist_pair π U V
  have hn : (U.prod V).obj ≠ 0 := mul_ne_zero hx hy
  have h : wid p S * bits (Perm N) + p (twist π (U.prod V)) ≤
      p (twist π U) + p (twist (full N) V) := by
    apply le_trans _ (p.mul_le _ _)
    rw [htag]
    exact tag_lower copy p _ _ _ _
      (fun σ => by rw [ht]; exact twist_ne π hn) (fun σ => congrArg _ (ht σ))
  rw [← Raw.prod_obj, cost_eq _ _ hn, cost_eq _ _ hx, cost_eq _ _ hy]
  linarith only [h]

lemma cost_list_le (x : Obj K (Pages S)) :
    cost p π x ≤ cost p (full N) x := by
  simpa only [one_mul, cost_one, zero_add] using cost_pair p π copy 1 x

lemma cost_add (x : Obj K (Pages S)) (m n : ℕ) :
    cost p (full (Fin m)) x + cost p (full (Fin n)) x ≤ cost p (full (Fin (m + n))) x := by
  rw [← cost_blocks, ← cost_congr p x finSumFinEquiv]
  exact cost_list_le p _ copy x

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
end

end

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistLimit

/-!
# Twist limit

Fekete's lemma and passage to the limit finish `t:twist`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

open Equiv Filter Topology OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

variable {K : Type} [Field K] {S : Finset Plane} (p : Price K Plane)

/-- Twist price. -/
def twistPrice (x : Obj K (Pages S)) : ℝ :=
  -sInf ((fun n => -cost p (full (Fin n)) x / n) '' Set.Ici 1)

variable [PriceCorrespondence] [Nonempty ↥S] (copy : CopyLaw)
include copy

/-- The net cost per lane tends to the twist price, and is bounded above by it. -/
lemma twistPrice_limit (x : Obj K (Pages S)) :
    Tendsto (fun n => cost p (full (Fin n)) x / n) atTop (𝓝 (twistPrice p x)) ∧
      ∀ n, 0 < n → cost p (full (Fin n)) x / n ≤ twistPrice p x := by
  obtain ⟨C, hC⟩ := cost_bound p x
  have hb : BddBelow (Set.range fun n => -cost p (full (Fin n)) x / n) := by
    refine ⟨min (-C) 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    refine (min_le_left _ _).trans ?_
    dsimp only
    rw [neg_div, neg_le_neg_iff, div_le_iff₀' (by positivity : 0 < (n:ℝ))]
    simpa using hC (Fin n)
  have hs : Subadditive (fun n => -cost p (full (Fin n)) x) := by
    intro m n
    simpa only [← neg_add, neg_le_neg_iff] using cost_add p copy x m n
  rw [show twistPrice p x = -hs.lim by rw [twistPrice, Subadditive.lim]]
  constructor
  · simpa only [neg_div, neg_neg] using (hs.tendsto_lim hb).neg
  · intro n hn
    rw [← neg_le_neg_iff, neg_neg, ← neg_div]
    exact hs.lim_le_div hb hn.ne'

lemma cost_le {N I : Type} [Fintype N] [Nonempty N] [Finite I] [Nonempty I]
    (π : I → Perm N) (x : Obj K (Pages S)) :
    cost p π x ≤ Fintype.card N * twistPrice p x := by
  apply (cost_list_le p π copy x).trans
  rw [cost_congr p x (Fintype.equivFin N)]
  exact (div_le_iff₀' (by positivity)).mp ((twistPrice_limit p copy x).2 _ Fintype.card_pos)

lemma twistPrice_laws : CoreLaws p (twistPrice (S := S) p) := by
  have lim := fun x : Obj K (Pages S) => (twistPrice_limit p copy x).1
  have factor {x : Obj K (Pages S)} {y} (hx : x ≠ 0) (hy : y ≠ 0)
      {f} (hf : f = page1 S ∨ f = page2 S) :
      twistPrice p (x * Obj.map f y) = twistPrice p x + p y := by
    refine tendsto_nhds_unique (lim _) (((lim x).add_const _).congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [cost_factor _ _ hx hy hf, Fintype.card_fin, add_div, mul_div_cancel_left₀]
    positivity
  exact {
    zero := tendsto_nhds_unique (lim _) (by simp [cost_zero])
    one := tendsto_nhds_unique (lim _) (by simp [cost_one])
    res := fun h => le_of_tendsto_of_tendsto' (lim _) (lim _) fun n =>
      div_le_div_of_nonneg_right (cost_res p _ h) (Nat.cast_nonneg _)
    mul_le := fun x y => le_of_tendsto_of_tendsto' (lim _) ((lim x).add (lim y)) fun n => by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (cost_pair p _ copy _ _) (Nat.cast_nonneg _)
    mul_page1 := fun hx hy => factor hx hy (.inl rfl)
    mul_page2 := fun hx hy => factor hx hy (.inr rfl) }

variable {A : Type} [Finite A]

omit copy [PriceCorrespondence] in
/-- For a label on two pages the twist is the mirror tensor. -/
lemma twist_mirror (a : A → Plane) (b : Plane) (hb : b ∉ S) (D : Type) [Finite D] (n : ℕ) :
    twist (full (Fin n)) (Raw.label K (double a b S) D) = (mirrorRaw K a b S D n).obj := by
  rw [twist, mirrorRaw, ← tagObj_eq_stamp]
  apply tagObj_congr (Equiv.piComm (fun (_ : Fin n) (_ : Option A) => D))
  · intro s x y h i hi
    have e : s = foldPages (double a b S i) := by
      rw [hi]; cases i <;> simp [double]
    exact funext fun k => h _ e.symm k i rfl
  · intro σ x
    let y := pullLanes (Layout.shared (double a b S) D) (action S σ) x
    change (∏ k, shared (Option A) D K (y k)) = _
    have cond (z : Option A → D) : (∀ i j, z i = z j) ↔ ∀ i, z none = z (some i) := by
      refine ⟨fun h i => h .., fun h i j => ?_⟩
      have h' (i) : z none = z i := by cases i; rfl; exact h _
      exact (h' i).symm.trans (h' j)
    simp only [shared, cond, y, pull_shared, double, Option.elim_none, Option.elim_some,
      Function.comp_apply, action_page1, Perm.one_apply, action_page2, ite_eq_right hb,
      Finset.prod_boole, Finset.mem_univ, forall_true_left, funext_iff]
    exact if_congr forall_comm rfl rfl

lemma mirror_limit (a : A → Plane) (b : Plane) (hb : b ∉ S)
    (D : Type) [Finite D] [Nonempty D] :
    Tendsto (fun n => (p (mirrorRaw K a b S D n).obj -
      wid p S * bits (Equiv.Perm (Fin n))) / n) atTop
      (𝓝 (twistPrice p (Raw.label K (double a b S) D).obj)) :=
  (twistPrice_limit p copy _).1.congr (fun n => by
    rw [cost_eq _ _ (Raw.label_ne _ _ _), twist_mirror _ _ hb])

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
end

end

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistMatching

/-!
# Pairing word choices through a permutation

The payload of a twisted wire is a permutation of lanes between its
ends. We show that applying fixed linear maps from each side can
produce controlled vectors at both ends. Moreover the word choices
at each side are independent. The pair of word choices is used as
the list index so we retain exactly these choices as tags.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

open Equiv

variable {K N D I X : Type} [Field K] {S : Finset Plane}

/-- Wire between copies of the tip. -/
abbrev spanWire (K : Type) [Field K] (S : Finset Plane) (D : Type) [Finite D] :=
  Raw.edge K (page1 S tip) (page2 S tip) D

section Contract

variable [Fintype N] [Fintype D] (htip : tip ∉ S)
include htip

/-- Contract fixed linear forms on the left and right ends of the wire lanes. -/
lemma contract_packet (σ : Perm N) (l r : N → D → K) :
    ∑ z : N → D × D, packet (spanWire K S D) σ z *
      (∏ n, l n (z n).1 * r n (z n).2) =
        ∏ n, ∑ d : D, l n d * r (σ n) d := by
  have h (n) :
      ∑ d : D, l n d * r (σ n) d =
        ∑ z : D × D, wire D K z * (l n z.1 * r (σ n) z.2) := by
    simp [Fintype.sum_prod_type, wire]
  simp_rw [h]
  rw [Fintype.prod_sum]
  let L := Layout.wire (page1 S tip) (page2 S tip) D
  apply Fintype.sum_equiv (pullEquiv L (action S σ))
  intro z
  -- The payloads agree exactly at the permuted coordinates.
  rw [Finset.prod_mul_distrib (f := fun n => wire D K _)]
  apply congrArg (_ * ·)
  have eq (n) : (pullEquiv L (action S σ)) z n = ((z n).1, (z (σ n)).2) := by
    apply Prod.ext
    · exact (pull_rel L (action S σ) z (page1 S tip) n).1 rfl
    · have := (pull_rel L (action S σ) z (page2 S tip) n).2 rfl
      rw [action_page2, ite_eq_right htip] at this
      exact this
  simp only [eq, Finset.prod_mul_distrib]
  rw [Equiv.prod_comp σ (fun n => r n (z n).2)]

/-- Suppose we can pick a permutation for each pair of words, so that on
each matched pair of lanes the wire contracts to the outer product of
the desired vectors (using fixed maps `l`, `r`). Then the twist by this
list maps to two copies of the controlled-vector tensor. -/
lemma match_cv {C : Type} [Finite C] [Finite X] [Nonempty ↥S]
    (v : I → X → K) (w : C → N → I) (π : C × C → Perm N)
    (l r : N → X → D → K)
    (h : ∀ c n x y,
      ∑ d : D, l n x d * r (π c n) y d = v (w c.1 n) x * v (w c.2 (π c n)) y) :
    (twist π (spanWire K S D)).Res (cv S (expand v w) ^ 2) := by
  let f (p : (N → D × D) × (N → X) × (N → X)) :=
    ∏ n, l n (p.2.1 n) (p.1 n).1 * r n (p.2.2 n) (p.1 n).2
  -- Payload coordinates are all at the tip after placing.
  let M := Layout.atom tip (N → X)
  have hf : ((placed (spanWire K S D) N).prod (M.prod M)).At tip f := by
    intro p q e
    apply congrArg f
    refine Prod.ext (funext fun n => ?_) (Prod.ext (e.2.1 rfl) (e.2.2 rfl))
    exact Prod.ext ((e.1 _ fold_page1 n).1 rfl) ((e.1 _ fold_page2 n).2 rfl)
  rw [twist, pow_two, cv, ← tagObj_prod]
  refine tagObj_res _ _ _ hf.pure ?_
  rintro c ⟨x, y⟩
  symm
  refine (contract_packet htip (π c) (fun n => l n (x n)) (fun n => r n (y n))).trans ?_
  simp only [h, Finset.prod_mul_distrib, tmul_apply, expand, tpi_apply]
  rw [Equiv.prod_comp (π c) (fun n => v (w c.2 n) (y n))]

end Contract

/-- Blocks on each side, indexed by `A`; a word in each block, all of one
fixed type. For each letter `i`, prescribe a permutation on blocks. Pair
the lanes, matching letters, and for each matched pair matching blocks
according to that letter's permutation. -/
lemma lane_pairing {A : Type} {n : ℕ} {t : I → Fin (n+1)} [Nonempty (WordsOf t)]
    (τ : I → Perm A) (left right : A → WordsOf t) :
    ∃ σ : Perm (A × Fin n), ∀ z,
      (right (σ z).1).val (σ z).2 = (left z.1).val z.2 ∧
      (σ z).1 = τ ((left z.1).val z.2) z.1 := by
  -- First order all blocks according to one reference word.
  let base := Classical.arbitrary (WordsOf t)
  choose l hl using fun a => perm_of_wordType_eq ((left a).property.trans base.property.symm)
  choose r hr using fun a => perm_of_wordType_eq (base.property.trans (right a).property.symm)
  -- In this ordering we simply change the block coordinate according
  -- to the common letter at the current within-block position.
  let middle : Perm (A × Fin n) :=
    (Equiv.prodComm ..).trans <|
      ((Equiv.refl _).prodShear (τ ∘ base.val)).trans (Equiv.prodComm ..)
  refine ⟨((Equiv.refl _).prodShear l).trans
    (middle.trans ((Equiv.refl _).prodShear r)), ?_⟩
  rintro ⟨a, j⟩
  rw [← hl]
  exact ⟨hr _ _, rfl⟩

/-- Two independent systems of blocks of controlled vectors from a twist
of dimension `2 * card X` wire. For each block at each end choose any
word of the type `t`, with no constraint between choices. -/
lemma systems [Finite K] [Nonempty ↥S] [Finite I] [Finite X] (htip : tip ∉ S)
    (v : I → X → K) {n : ℕ} (t : I → Fin (n+1)) [Nonempty (WordsOf t)] :
    ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A)
      (π : (A → WordsOf t) × (A → WordsOf t) → Perm (A × Fin n)),
      (twist π (spanWire K S (X ⊕ X))).Res ((cvType S v t ^ Fintype.card A) ^ 2) := by
  let := Fintype.ofFinite X
  -- Blocks indexed by all square matrices (so here finite field matters).
  let A := X → X → K
  let := Fintype.ofFinite A
  -- No need for Hall's theorem: paired matrices just have to sum
  -- to the outer product. This gives a manifest bijection per letter.
  let τ (i : I) : Perm A := Equiv.subLeft (fun x y => v i x * v i y)
  choose π hπ using fun c : (A → WordsOf t) × (A → WordsOf t) =>
    lane_pairing τ c.1 c.2
  refine ⟨A, inferInstance, inferInstance, π, ?_⟩
  rw [cvType, ← cv_blocks]
  -- Left and right maps in blocks a,b respectively are [I,a] and [bᵀ,I].
  let δ (x y : X) := if x = y then (1 : K) else 0
  let l (a : A) (x : X) := Sum.elim (δ x) (a x)
  let r (b : A) (y : X) := Sum.elim (fun x => b x y) (δ y)
  have contract (a b : A) (x y : X) :
      ∑ d, l a x d * r b y d = b x y + a x y := by
    simp [Fintype.sum_sum_type, l, r, δ]
  refine match_cv htip _ _ _ (fun z => l z.1) (fun z => r z.1) ?_
  intro c z x y
  simp only [contract, blocksList]
  rw [(hπ c z).1, (hπ c z).2]
  exact sub_add_cancel _ _

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
end

end

/-!
# Wire witness

Price estimates from the restriction in `systems` and from the capacity
bound. We run the main construction with wire dimension twice the vector
dimension, and compare to powers of an arbitrary wire later.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

variable {K : Type} [Field K] {S : Finset Plane}

section Comparison

variable {p : Price K Plane} {t : Obj K (Pages S) → ℝ} (h : CoreLaws p t)
include h

/-- Upper bound by routing through the origin. -/
lemma wire_upper (hS : Controls S) (hp : p.d = dist) (D : Type) [Finite D] [Nonempty D] :
    t (spanWire K S D).obj ≤ 2 * bits D := by
  let x := (Raw.edge K tip 0 D).obj
  have hx : x ≠ 0 := Raw.edge_ne _ _ _ _
  have e : t (Obj.map (page1 S) x) = p x := by
    simpa [h.one] using h.mul_page1 one_ne_zero hx
  have r : (Obj.map (page1 S) x * Obj.map (page2 S) x).Res (spanWire K S D).obj := by
    simp only [x, ← Raw.map_obj, Raw.map_edge, ← page_eq hS.origin]
    exact edge_route _ _ _ _
  apply (h.res r).trans
  rw [h.mul_page2 (by simpa using hx) hx, e]
  simp [x, p.edge, hp, two_mul]

private lemma t_nonneg (x) : 0 ≤ t x :=
  h.zero.ge.trans (h.res (.zero x))

/-- If dimension D costs r per bit, arbitrary wire price has a linear bound
with slope r. -/
lemma wire_compare (D : Type) [Finite D] [Nonempty D] (hD : 0 < bits D)
    (E : Type) [Finite E] [Nonempty E] :
    t (spanWire K S E).obj ≤
      (bits E + bits D) * (t (spanWire K S D).obj / bits D) := by
  have pw (x) (n : ℕ) : t (x^n) ≤ n * t x := by
    induction n with
    | zero => simp [h.one]
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact (h.mul_le _ _).trans (by gcongr)
  let b := ⌈bits E / bits D⌉₊
  have res : ((spanWire K S D).obj ^ b).Res (spanWire K S E).obj := by
    unfold spanWire
    rw [Raw.edge_pow, Raw.edge_label, Raw.edge_label]
    apply Raw.label_le_bits
    rw [bits_fun, Nat.card_fin, ← div_le_iff₀ hD]
    exact Nat.le_ceil _
  have hb : (b : ℝ) ≤ bits E / bits D + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg (bits_nonneg _) hD.le)).le
  apply ((h.res res).trans (pw _ _)).trans
  rw [mul_div_left_comm, mul_comm _ ((_ + _) / _), add_div, div_self hD.ne']
  exact mul_le_mul_of_nonneg_right hb (t_nonneg h _)

end Comparison

section TypeEstimate

variable [PriceCorrespondence] [Finite K] [Nonempty ↥S]
variable {I X : Type} [Finite I] [Finite X] [Nonempty X]
variable (copy : CopyLaw) (htip : tip ∉ S) (p : Price K Plane)
include copy htip

/-- Estimate via an individual type. -/
lemma wire_type (v : I → X → K) {n : ℕ} (hn : 0 < n)
    (t : I → Fin (n+1)) [Nonempty (WordsOf t)] :
    2 * (p (cvType S v t) - wid p S * bits (WordsOf t)) ≤
      n * twistPrice p (spanWire K S (X ⊕ X)).obj := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨A, _, _, π, res⟩ := systems htip v t
  have hc := cost_le p copy π (spanWire K S (X ⊕ X)).obj
  have ne : (spanWire K S (X ⊕ X)).obj ≠ 0 := Raw.edge_ne _ _ _ _
  rw [cost_eq _ _ ne, bits_prod, bits_fun, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul] at hc
  have h := p.res res
  rw [p.pow, p.pow, Nat.cast_ofNat] at h
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < Fintype.card A)
  linarith only [hc, h]

/-- Controlled vector prices give wire lower bounds. -/
lemma wire_cv [Nonempty I] (v : I → X → K) (h : cv S v ≠ 0) :
    2 * (p (cv S v) - wid p S * bits I) ≤ twistPrice p (spanWire K S (X ⊕ X)).obj := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n, hn, t, _, ht⟩ := cv_select S v h p (half_pos hε)
  have hb : bits (WordsOf t) ≤ n * bits I := by
    let := Fintype.ofFinite I
    rw [show (n:ℝ) = Nat.card (Fin n) by simp, ← bits_fun, bits_le_iff, rpow_bits,
      Nat.cast_le]
    exact Fintype.card_subtype_le _
  have hb' := mul_le_mul_of_nonneg_left hb (show 0 ≤ wid p S from p.width_nonneg _)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < n)
  linarith only [hb', ht, wire_type copy htip p v hn t]

end TypeEstimate

lemma cv_eq_controlled (S : Finset Plane) {I X : Type} [Fintype I] [Finite X]
    (v : I → X → K) : cv S v = Capacity.controlled S v := by
  rw [cv, tagObj, Capacity.controlled, Raw.obj_eq]
  refine Or.inl ⟨Equiv.prodComm _ _, fun _ _ _ h => ⟨h.2, h.1⟩, ?_⟩
  rintro ⟨x, r⟩
  change tag S v (x, r) = ∑ i, if r = fun _ => i then v i x else 0
  simp [tag, finsum_eq_sum_of_fintype]

variable [PriceCorrespondence] [Finite K]

/-- Wire witness `t:wire`. -/
lemma wire_price (copy : CopyLaw) (cap : Capacity.ControlledVectors)
    (hS : Controls S) (p : Price K Plane) (hp : p.d = dist)
    (D : Type) [Finite D] [Nonempty D] :
    twistPrice p (spanWire K S D).obj = 2 * bits D := by
  have : Nonempty ↥S := ⟨⟨0, hS.origin⟩⟩
  have h := twistPrice_laws (S := S) p copy
  refine le_antisymm (wire_upper h hS hp D) ?_
  rcases (bits_nonneg D).eq_or_lt with hz | hD
  · simpa [← hz] using t_nonneg h _
  let r := twistPrice p (spanWire K S D).obj / bits D
  rw [← le_div_iff₀ hD]
  by_contra! hr : r < 2
  -- Choose epsilon so the controlled vector rate would exceed r/2,
  -- then sufficiently large dimension to absorb doubling and rounding.
  obtain ⟨ε, hε, hgap⟩ : ∃ ε : ℝ, 0 < ε ∧ 0 < 2 * (1 - ε) - r :=
    ⟨(2 - r) / 4, by linarith, by linarith⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((2:ℝ) ^ ((1 + bits D) * r / (2 * (1 - ε) - r)))
  obtain ⟨I, X, _, _, _, _, hcard, v, hv, hc⟩ := cap (fun _ => not_finite K) hS p hp ε hε N
  have hX : (1 + bits D) * r < bits X * (2 * (1 - ε) - r) := by
    rw [← div_lt_iff₀ hgap, ← not_le, bits_le_iff, not_le]
    exact hN.trans_le (by exact_mod_cast hcard)
  rw [← cv_eq_controlled] at hv hc
  have hwire := (wire_cv copy hS.tip_notMem p v hv).trans (wire_compare h D hD _)
  rw [← bits_congr (Equiv.boolProdEquivSum X), bits_prod, bits_bool] at hwire
  linarith only [hwire, hc, hX]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
