module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Read
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Mask
import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.MaskCost
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Width
import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Representation
import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.MaskConvexity
import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Cell

attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Read.FreshCost

/-!
# Exact identities for fresh reads

A read received by a fresh label gives independent diagonals. So:

* Baseline plus normalized fresh cost equals an explicit sum (total diagonal value).
* Reading `t` in the context `fresh + read s` (same value) costs exactly
  the fresh cost of `t` minus that of `s ++ t`.

For the second identity, the raw final tensor is precisely the baseline tensor
of the concatenated mask, after negating the second tuple of shares. This will
serve both in proving the baseline formula itself and in the knowledge maximum rule.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

/-! ## Single share = copies -/

lemma Shares.part_unit {E G : Type} [AddCommGroup G]
    {x : E → G} (a : Shares Unit x) (i : Unit) :
    a.part i = x a.base := by
  cases i
  simpa [finsum_eq_sum_of_fintype] using a.sum_part

lemma View.center_read_single {E G : Type} [AddCommGroup G]
    (V : View Plane E) (x : E → G) (s : Finset Plane) :
    (V.read x (fun _ : Unit => s)).center =
      ((V ⊔ View.copies s x).comap Shares.base).center := by
  apply View.center_ext
  intro t ht a b
  simp [ht, Shares.part_unit]

namespace Price

variable {K E G : Type} [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v)
variable [Finite E] [AddCommGroup G] [Finite G]

lemma center_read_single (V : View Plane E) (x : E → G) (s : Finset Plane) :
    p.center (V.read x (fun _ : Unit => s)) = p.center (V ⊔ View.copies s x) :=
  p.center_congr _ Shares.base_surjective (V.center_read_single x s).symm

lemma baseline_single (G : Type) [AddCommGroup G] [Finite G] (s : Finset Plane) :
    p.baseline G (fun _ : Unit => s) = 0 := by
  rw [baseline, center_read_single]
  rw [bot_sup_eq, show View.copies s (fun _ : Unit => (0 : G)) = ⊥ from
      View.ext fun _ _ _ => by simp, p.center_bot]

lemma maskCost_single (V : View Plane E) (x : E → G) (s : Finset Plane) :
    p.maskCost V x (fun _ : Unit => s) = p.center (V ⊔ View.copies s x) - p.center V := by
  rw [maskCost, center_read_single, baseline_single, sub_zero]

end Price

/-! ## Values -/

namespace Read

open Profile

/-- Monetary value of a profile with alphabet `G`. -/
def value (G : Type) (f : Profile) : ℝ := Real.log (Nat.card G) * f.mass

lemma value_add (G : Type) (f g : Profile) :
    value G (f + g) = value G f + value G g := by
  simp [value, mass_add, mul_add]

lemma value_modular (G : Type) (f g : Profile) :
    value G (f ⊔ g) + value G (f ⊓ g) = value G f + value G g := by
  simp [value, ← mul_add, mass_sup_add_mass_inf]

lemma value_span (G : Type) (s : Finset Plane) :
    value G (span s) = (Cell.hull s).width * Real.log (Nat.card G) := by
  rw [mul_comm, Cell.width_eq_angular]
  rfl

variable {ι κ : Type}

/-- Sum of the diagonal values in the mask. -/
def total (G : Type) (s : ι → Finset Plane) : ℝ := ∑ᶠ i, value G (span (s i))

lemma total_sumElim [Finite ι] [Finite κ]
    (G : Type) (s : ι → Finset Plane) (t : κ → Finset Plane) :
    total G (Sum.elim s t) = total G s + total G t := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  simp [total, finsum_eq_sum_of_fintype, Fintype.sum_sum_type]

end Read

/-! ## Concatenation trick -/

section

variable {ι κ G : Type} [Fintype ι] [Fintype κ] [AddCommGroup G]

/-- Two tuples with common sum → zero-sum tuple. -/
private def concat
    (a : Shares κ (Shares.base : Shares ι (id : G → G) → G)) :
    Shares (ι ⊕ κ) (fun _ : Unit => (0 : G)) where
  base := ()
  part := Sum.elim a.base.part (fun j => -a.part j)
  sum_part := by
    rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
    simp [← finsum_eq_sum_of_fintype, Shares.sum_part]

private lemma concat_surjective :
    Function.Surjective (concat (ι := ι) (κ := κ) (G := G)) := by
  intro b
  let u (i : ι) := b.part (.inl i)
  let v (j : κ) := b.part (.inr j)
  have eq : (∑ᶠ i, u i) + (∑ᶠ j, v j) = 0 := by
    simpa [finsum_eq_sum_of_fintype, Fintype.sum_sum_type] using b.sum_part
  refine ⟨⟨⟨_, u, rfl⟩, fun j => -v j, ?_⟩, Shares.ext (Subsingleton.elim ..) ?_⟩
  · exact (finsum_neg_distrib v).trans (eq_neg_of_add_eq_zero_left eq).symm
  · funext i
    cases i <;> simp [concat, u, v]

end

namespace ColdPrice

open Read Profile

variable {K : Type} [Field K] (p : ColdPrice K)
variable (G : Type) [AddCommGroup G] [Finite G]
variable {ι κ : Type} [Finite ι] [Finite κ]

private lemma center_read_read_fresh (s : ι → Finset Plane) (t : κ → Finset Plane) :
    p.center ((View.read ⊥ (id : G → G) s).read Shares.base t) =
      p.baseline G (Sum.elim s t) := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  unfold Price.baseline
  apply p.center_congr concat concat_surjective
  apply View.center_ext
  intro r hr a b
  simp [hr, concat]

/-! ## Fresh reads -/

/-- Normalized cost of reading a fresh label: `G` held only at the origin. -/
def freshCost (s : ι → Finset Plane) : ℝ := p.maskCost ⊥ (id : G → G) s

omit [AddCommGroup G] in
lemma center_copies_value (s : Finset Plane) :
    p.center (View.copies s (id : G → G)) = value G (span s) := by
  rw [p.center_copies, value_span, Cell.width_hull]

private lemma center_read_fresh (s : ι → Finset Plane) :
    p.center (View.read ⊥ (id : G → G) s) = total G s := by
  cases nonempty_fintype ι
  calc
    _ = p.center (View.pi fun i => View.copies (s i) (id : G → G)) := by
      refine p.center_congr Shares.part (fun x => ⟨⟨_, x, rfl⟩, rfl⟩) ?_
      exact View.center_ext fun r hr a b => by simp [hr]
    _ = _ := by simp only [p.center_pi, center_copies_value, total, finsum_eq_sum_of_fintype]

lemma freshCost_eq (s : ι → Finset Plane) :
    p.freshCost G s = total G s - p.baseline G s := by
  rw [freshCost, Price.maskCost, center_read_fresh, p.center_bot, sub_zero]

lemma freshCost_single (s : Finset Plane) :
    p.freshCost G (fun _ : Unit => s) = value G (span s) := by
  rw [freshCost, p.maskCost_single, bot_sup_eq, center_copies_value, p.center_bot, sub_zero]

lemma maskCost_fresh (s : ι → Finset Plane) (t : κ → Finset Plane) :
    p.maskCost (View.read ⊥ (id : G → G) s) Shares.base t =
      p.freshCost G t - p.freshCost G (Sum.elim s t) := by
  rw [Price.maskCost, center_read_read_fresh, center_read_fresh,
      freshCost_eq, freshCost_eq, total_sumElim]
  abel

/-- A diagonal is the same as a fresh single-share read. -/
lemma maskCost_copies (x : Finset Plane) (t : κ → Finset Plane) :
    p.maskCost (View.copies x (id : G → G)) id t =
      p.freshCost G t - p.freshCost G (Sum.elim (fun _ : Unit => x) t) := by
  rw [← maskCost_fresh,
      ← p.maskCost_center (View.read ..), View.center_read_single, bot_sup_eq,
      p.maskCost_center]
  exact (p.maskCost_comap _ _ t _ Shares.base_surjective).symm

end ColdPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

end

/-!
# Fresh cost equals profile value

This is the baseline formula (`t:baseline`), in terms of the complementary
quantity `F(s)` = fresh cost of a mask `s`. The value `v` is profile mass times
log alphabet size.

We use both inequalities in a single length induction. Take a list `x :: t`
and write `X` and `T` for the profiles of its head and tail. Translating by
the concatenation identity, the target is
`C(x,t) = v(X ∨ T) − v(X)`
for the normalized cost `C` of reading on the diagonal at `x` via mask `t`.

* To bound `C` above, adjoin `x` to every share location of `t`.
* For the other direction, if `T` itself is the support of some cell, one can
  compare to just reading the single share on that cell! This avoids
  the chain of replacements in the manuscript.
* To reduce to that convex case we retain the manuscript's common-addition
  argument. This is where subadditivity in site placement matters.

The upper bound on `C` corresponds to the lower bound on `F`, upper bound
on baseline.
-/

public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open Profile Read
open scoped Pointwise

variable {K E ι κ : Type} [Field K] [Finite ι] [Finite κ]

/-! ## Grouping monotonicity -/

lemma View.Shared.group {G : Type} [AddCommGroup G]
    {V : View Plane E} {x : E → G} {s : ι → Finset Plane} {t : κ → Finset Plane}
    (ht : V.Shared x t) (h : ∀ j, ∃ i, span (s i) ≤ span (t j)) :
    V.Shared x s := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  obtain ⟨u, hsum, hu⟩ := ht
  choose k hk using h
  replace hk : ∀ j, V.center.HoldsOn (s (k j)) (u j) := fun j =>
    (View.holdsOn_hull_iff.mpr (hu j)).subset fun _ ha =>
      span_le_span.mp (hk j) (Cell.mem_hull ha)
  refine ⟨fun i e => ∑ j : {j // k j = i}, u j e, ?_, fun i => ?_⟩
  · intro e
    simpa only [finsum_eq_sum_of_fintype] using
      (Fintype.sum_fiberwise k (fun j => u j e)).trans
        (by simpa [finsum_eq_sum_of_fintype] using hsum e)
  · have holds (j : {j // k j = i}) : V.center.HoldsOn (s i) (u j) := by
      simpa only [j.property] using hk j
    exact (View.HoldsOn.pi holds).map (fun f => ∑ j, f j)

namespace ColdPrice

variable (p : ColdPrice K) [Nonempty ι] [Nonempty κ]

section
variable {G : Type} [AddCommGroup G] [Finite G] [Finite E] [Nonempty E]
variable (V : View Plane E) (x : E → G)

/-- Grouping shares and decreasing cells cannot increase normalized cost. -/
lemma maskCost_group {s : ι → Finset Plane} {t : κ → Finset Plane}
    (h : ∀ j, ∃ i, span (s i) ≤ span (t j)) :
    p.maskCost V x s ≤ p.maskCost V x t := by
  have e := p.maskCost_swap V x s x t
  rw [p.maskCost_eq_zero ((V.shared_read x t).group h), add_zero] at e
  rw [← e]
  exact le_add_of_nonneg_right (p.maskCost_nonneg ..)

lemma maskCost_comp (s : ι → Finset Plane) (f : κ → ι) (hf : Function.Surjective f) :
    p.maskCost V x (s ∘ f) = p.maskCost V x s := by
  refine le_antisymm (p.maskCost_group _ _ ?_) (p.maskCost_group _ _ fun j => ⟨f j, le_rfl⟩)
  intro i
  obtain ⟨j, rfl⟩ := hf i
  exact ⟨j, le_rfl⟩

end

variable (G : Type) [AddCommGroup G] [Finite G]

private lemma freshCost_eq_of_min (s : ι → Finset Plane) (i : ι)
    (h : ∀ j, span (s i) ≤ span (s j)) :
    p.freshCost G s = value G (span (s i)) := by
  rw [← p.freshCost_single]
  exact le_antisymm (p.maskCost_group _ _ fun _ => ⟨i, le_rfl⟩)
    (p.maskCost_group _ _ fun j => ⟨(), h j⟩)

/-! ## Minkowski addition -/

private def shift (z x : Finset Plane) : Finset Plane := insert 0 x + insert 0 z

private lemma span_shift (z x : Finset Plane) :
    span (shift z x) = span x + span z := by
  simp [shift, span_add]

private lemma mask_shift (s : ι → Finset Plane) (z : Finset Plane) :
    mask (shift z ∘ s) = mask s + span z := by
  ext a
  exact mask_transform_apply s _ a (· + span z a) (fun _ _ h => add_le_add_left h _)
    (by simp [span_shift])

omit [Nonempty ι] in
private lemma baseline_shift_le (s : ι → Finset Plane) (z : Finset Plane) :
    p.baseline G (shift z ∘ s) ≤
      p.baseline G s + p.baseline G (fun _ : ι => z) := by
  let pairs (i : ι) := insert 0 (s i) ×ˢ insert 0 z
  -- Place shares at pairs, then move by addition (or first/second projection).
  let V : View (Plane × Plane) (Shares ι (fun _ : Unit => (0 : G))) :=
    View.join (fun i => View.copies (pairs i) (fun a => a.part i))
  have move (f : Plane × Plane → Plane) (t : ι → Finset Plane)
      (h : ∀ r : Plane, r ≠ 0 → ∀ i, r ∈ (pairs i).image f ↔ r ∈ t i) :
      p.baseline G t = p.center (V.map f) := by
    apply p.center_congr id Function.surjective_id
    apply View.center_ext
    intro r hr a b
    simp [V, View.map_join, View.map_copies, h r hr, hr]
  rw [move Prod.fst s (by simp +contextual [pairs, Finset.product_image_fst]),
    move Prod.snd (fun _ => z) (by simp +contextual [pairs, Finset.product_image_snd]),
    move (fun x => x.1 + x.2) _ (by simp [pairs, Finset.image_add_product, shift])]
  exact p.center_map_add_le V Prod.fst Prod.snd

private lemma freshCost_shift_ge (s : ι → Finset Plane) (z : Finset Plane) :
    p.freshCost G s + value G (span z) ≤ p.freshCost G (shift z ∘ s) := by
  cases nonempty_fintype ι
  let t : ι → Finset Plane := fun _ => z
  have totals : total G (shift z ∘ s) = total G s + total G t := by
    simp [total, t, span_shift, value_add, finsum_eq_sum_of_fintype, Finset.sum_add_distrib]
  have ez : p.freshCost G t = value G (span z) :=
    p.freshCost_eq_of_min G t (Classical.arbitrary ι) (fun _ => le_rfl)
  rw [← ez, freshCost_eq, freshCost_eq, freshCost_eq, totals, sub_add_sub_comm]
  exact sub_le_sub_left (p.baseline_shift_le G s z) _

/-! ## Inductive step -/

private def cons (x : Finset Plane) (t : ι → Finset Plane) :
    Unit ⊕ ι → Finset Plane := Sum.elim (fun _ => x) t

private lemma mask_cons (x : Finset Plane) (t : ι → Finset Plane) :
    mask (cons x t) = span x ⊓ mask t := by
  rw [cons, mask_sumElim, mask_const]

section
variable (ih : ∀ t : ι → Finset Plane, p.freshCost G t = value G (mask t))
include ih

private lemma le_freshCost_cons (x : Finset Plane) (t : ι → Finset Plane) :
    value G (mask (cons x t)) ≤ p.freshCost G (cons x t) := by
  let u (i : ι) := t i ∪ x
  -- The concatenation with the enlarged tail simplifies to its first cell.
  have he : p.freshCost G (cons x u) = value G (span x) := by
    refine p.freshCost_eq_of_min G (cons x u) (.inl ()) ?_
    rintro (_ | i)
    · exact le_rfl
    exact span_mono Finset.subset_union_right
  -- This inequality is just C(x,t) ≤ C(x,u).
  have h : value G (mask t) - p.freshCost G (cons x t) ≤
      value G (span x ⊔ mask t) - value G (span x) := by
    rw [sup_comm, ← mask_union_span, ← ih t, ← ih u, ← he,
      cons, cons, ← maskCost_copies, ← maskCost_copies]
    exact p.maskCost_group _ _ (fun i => ⟨i, span_mono Finset.subset_union_left⟩)
  rw [mask_cons]
  linarith only [h, value_modular G (span x) (mask t)]

private lemma freshCost_cons_le_convex (x : Finset Plane) (t : ι → Finset Plane)
    (y : Finset Plane) (hy : mask t = span y) :
    p.freshCost G (cons x t) ≤ value G (mask (cons x t)) := by
  -- When the tail profile is convex, C(x,y) ≤ C(x,t).
  have h : value G (span x ⊔ mask t) - value G (span x) ≤
      value G (mask t) - p.freshCost G (cons x t) := by
    rw [← ih, cons, ← maskCost_copies, hy, ← span_union,
      ← p.center_copies_value, ← p.center_copies_value, View.copies_union,
      ← p.maskCost_single]
    exact p.maskCost_group _ _ (fun i => ⟨(), hy ▸ mask_le t i⟩)
  rw [mask_cons]
  linarith only [h, value_modular G (span x) (mask t)]

private lemma freshCost_cons (x : Finset Plane) (t : ι → Finset Plane) :
    p.freshCost G (cons x t) = value G (mask (cons x t)) := by
  refine le_antisymm ?_ (p.le_freshCost_cons G ih x t)
  obtain ⟨z, y, eq⟩ := (mask t).exists_add_span
  -- Shift all cells to reach that convex case.
  apply (add_le_add_iff_right (value G (span z))).mp
  refine (p.freshCost_shift_ge G (cons x t) z).trans ?_
  have ec : shift z ∘ cons x t = cons (shift z x) (shift z ∘ t) := by
    funext i
    cases i <;> rfl
  rw [← value_add, ← mask_shift, ec]
  exact p.freshCost_cons_le_convex G ih _ _ y ((mask_shift t z).trans eq)

end

theorem freshCost_eq_value (s : ι → Finset Plane) :
    p.freshCost G s = value G (mask s) := by
  cases nonempty_fintype ι
  refine Fintype.induction_subsingleton_or_nontrivial
    (P := fun α _ => ∀ [Nonempty α] (s : α → Finset Plane),
      p.freshCost G s = value G (mask s))
    ι ?_ ?_ s
  · intro α _ _ _ t
    let i := Classical.arbitrary α
    rw [show t = fun _ => t i from funext fun _ => congrArg t (Subsingleton.elim ..),
      mask_const]
    exact p.freshCost_eq_of_min G _ i (fun _ => le_rfl)
  · intro α _ _ ih _ t
    classical
    -- Separate off one mask cell.
    let i := Classical.arbitrary α
    have : Nonempty {j // j ≠ i} :=
      (exists_ne i).elim fun j hj => ⟨⟨j, hj⟩⟩
    specialize ih {j // j ≠ i} (Fintype.card_subtype_lt (x := i) (not_not.mpr rfl))
    let f : Unit ⊕ {j // j ≠ i} → α := Sum.elim (fun _ => i) Subtype.val
    have hf : Function.Surjective f := by
      intro j
      by_cases hj : j = i
      · exact ⟨.inl (), hj.symm⟩
      · exact ⟨.inr ⟨j, hj⟩, rfl⟩
    have et : t ∘ f = cons (t i) (t ∘ Subtype.val) := by funext j; cases j <;> rfl
    rw [← mask_comp t f hf, freshCost, ← p.maskCost_comp _ _ t f hf, et]
    exact p.freshCost_cons G ih _ _

end ColdPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis
