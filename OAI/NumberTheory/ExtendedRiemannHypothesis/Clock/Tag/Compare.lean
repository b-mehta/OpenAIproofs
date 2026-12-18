module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Defs
public import Mathlib.LinearAlgebra.Matrix.Module
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag.Speed
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.API
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.SpectralAlgebra
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.API
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Integer.Run

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag.Cuts

/-!
# Linear matrices attached to angular cuts

Used only within a tag test on a high-digit job (ERH manuscript, §"Commuting operators and
the integral circuit"). These cuts preserve spectral bounds at every tag. Idempotence and
orthogonality are *not* required.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag

variable {k : Type} [Field k] {m : ℕ} {C : Type} [Fintype C]

/-- Linear angular cuts, indexed by the cells `C` of a fan. -/
structure Cuts (A : SpectralAlgebra k m) (cone : C → Set Momentum) where
  proj : C → Module.End k A
  sum_proj (x : A) : ∑ i, proj i x = x
  spec_proj (i : C) (r : ℕ) (x : A) :
    A.spec r (proj i x) ⊆ A.spec r x ∩ cone i

namespace Cuts

variable {A : SpectralAlgebra k m} {cone : C → Set Momentum} (D : Cuts A cone)

/-- Vector of cut pieces. -/
def cut (x : A) (i : C) : A := D.proj i x

/-- The matrix for adding up, multiplying by a letter, and cutting again.

The cuts sum to the identity, making these matrices multiplicative and hence commuting.
The homomorphism is not assumed unital.
-/
def mat : A →ₙₐ[k] Matrix C C (Module.End k A) where
  toFun u := Matrix.of fun i _ ↦ D.proj i ∘ₗ LinearMap.mulLeft k u
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [add_mul]
  map_smul' := by intros; ext; simp
  map_mul' := by
    intro u v
    ext i j x
    simp only [Matrix.of_apply, Matrix.mul_apply, LinearMap.sum_apply,
      Module.End.mul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← map_sum, ← Finset.mul_sum, D.sum_proj, mul_assoc]

lemma mat_apply (u x : A) (i j : C) :
    D.mat u i j x = D.proj i (u * x) :=
  rfl

open scoped Matrix.Module in
lemma mat_smul_cut [DecidableEq C] (u x : A) :
    D.mat u • D.cut x = D.cut (u * x) := by
  funext i
  simp only [Matrix.Module.smul_apply, Module.End.smul_def, mat_apply, cut]
  rw [← map_sum, ← Finset.mul_sum, D.sum_proj]

end Cuts

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag
end
end

end

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag.Grades

/-!
# Path semantics for the clock potential

Instantiate the additive and multiplicative path calculus `Pot` in the tag test, using
spectra. A component has:

* position (cell);
* degree (number of letter steps from the anchor, upper bound);
* credit (number of tags passed everywhere in the target region for the degree).

All components also respect the forward reachability bound for the degree. A matrix of
grade `(d,c)` sends such signals to signals of degree increased by `d` and credit by `c`,
up to degree `2k`, block by block. This replaces explicit path tracing (§"Displacement
along a contributing path").
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag

variable {k : Type} [Field k]

/-- Elements with spectrum confined to a given set (at a given tag). -/
def confined {m : ℕ} (A : SpectralAlgebra k m) (i : ℕ) (S : Set Momentum) :
    Submodule k A where
  carrier := {x | A.spec i x ⊆ S}
  zero_mem' := (A.spec_zero i).subset.trans (Set.empty_subset S)
  add_mem' hx hy := (A.spec_add i _ _).trans (Set.union_subset hx hy)
  smul_mem' c _ hx := (A.spec_smul_subset i c _).trans hx

namespace Speed

/-- On the last spectrum, passed tags are bounded by tau (even for an arbitrary
tag index). -/
private lemma credit_le_tau {m i : ℕ} {A : SpectralAlgebra k m} {x : A} {P : Momentum}
    (hp : P ∈ A.spec m x) (h : A.Pass i x P) : i ≤ A.tau x P :=
  h.le_tau (lt_of_not_ge fun hle ↦ h.of_le hle hp).le

variable {p : Params} {C : Type} {s : Scene C}
variable (w : Speed p s) (A : SpectralAlgebra k p.m)

/-- Signals with given cell, degree, and credit. -/
def state (i : C) (n h : ℕ) : Submodule k A :=
  confined A p.m (s.cone i ∩ w.forward n) ⊓ confined A h (w.target n)ᶜ

variable {A}

lemma mem_state {i : C} {n h : ℕ} {x : A} :
    x ∈ w.state A i n h ↔
      A.spec p.m x ⊆ s.cone i ∩ w.forward n ∧ A.spec h x ⊆ (w.target n)ᶜ :=
  Iff.rfl

lemma state_mono {i : C} {n n' h h' : ℕ} (hn : n ≤ n') (hh : h' ≤ h) :
    w.state A i n h ≤ w.state A i n' h' := by
  intro x hx
  obtain ⟨hf, ht⟩ := w.mem_state.mp hx
  rw [w.mem_state]
  constructor
  · intro P hp
    exact ⟨(hf hp).1, w.forward_mono hn (hf hp).2⟩
  · intro P hp hP
    exact ht (A.spec_mono hh hp) (w.target_anti hn hP)

variable (A)

/-- Matrices of grade `(d,c)` in the spectral path interpretation. -/
def grade (d c : ℕ) : AddSubgroup (Matrix C C (Module.End k A)) where
  carrier := {M | ∀ (i j : C) (n h : ℕ), n + d ≤ 2 * p.k →
    ∀ x ∈ w.state A j n h, M i j x ∈ w.state A i (n + d) (h + c)}
  zero_mem' _ _ _ _ _ _ _ := Submodule.zero_mem _
  add_mem' hM hN i j n h hn x hx :=
    Submodule.add_mem _ (hM i j n h hn x hx) (hN i j n h hn x hx)
  neg_mem' hM i j n h hn x hx :=
    Submodule.neg_mem _ (hM i j n h hn x hx)

variable [Fintype C] [DecidableEq C]

/-- Path potential used with the correction formula criterion. -/
def pot : Pot C (Module.End k A) where
  grade := w.grade A
  mono hd hc _ hM i j n h hn x hx :=
    w.state_mono (Nat.add_le_add_left hd n) (Nat.add_le_add_left hc h)
      (hM i j n h ((Nat.add_le_add_left hd n).trans hn) x hx)
  one_mem i j n h hn x hx := by
    rw [Matrix.one_apply]
    split
    · subst j
      exact hx
    · exact Submodule.zero_mem _
  mul_mem {d e c g M N} hM hN i j n h hn x hx := by
    rw [Matrix.mul_apply, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun r _ ↦ ?_
    have hne : n + e ≤ 2 * p.k := by omega
    have hned : n + e + d ≤ 2 * p.k := by omega
    rw [add_comm d e, ← add_assoc n e d, add_comm c g, ← add_assoc h g c]
    exact hM i r (n + e) (h + g) hned _ (hN r j n h hne x hx)
  mask_mem t _ hM i j n h hn x hx := by
    rw [mask_apply]
    split
    · exact hM i j n h hn x hx
    · exact Submodule.zero_mem _

variable {A} (D : Cuts A s.cone)

omit [DecidableEq C] in
/-- Propagation of the credit bound in a single block. The `gain` hypothesis ensures
that the desired credit increment `c`, if positive, is supplied by the letter and that the
exceptional zero pair doesn't occur. This need only hold along steps in the forward-target
intersection, so it is vacuous if speed estimates exclude such a step. -/
private lemma block
    {i j : C} {n h c : ℕ} {u x : A}
    (hu : A.spec p.m u ⊆ s.letter) (hn : n < 2 * p.k)
    (hx : x ∈ w.state A j n h)
    (gain : ∀ Q P R : Momentum, Q.SumsTo P R → Q ∈ A.spec p.m u →
      P ∈ w.forward n → R ∈ w.target (n + 1) → P ∈ s.cone j → R ∈ s.cone i →
      c = 0 ∨ (Q ≠ 0 ∧ A.Pass c u Q)) :
    D.mat u i j x ∈ w.state A i (n + 1) (h + c) := by
  obtain ⟨hf, ht⟩ := w.mem_state.mp hx
  rw [D.mat_apply, w.mem_state]
  constructor
  · intro R hR
    obtain ⟨hprod, hi⟩ := D.spec_proj _ _ _ hR
    obtain ⟨Q, hQ, P, hP, ha, -⟩ := A.spec_mul hprod
    exact ⟨hi, (w.step hn ha (hu hQ)).1 (hf hP).2⟩
  · intro R hR htarget
    obtain ⟨hprod, hi⟩ := D.spec_proj _ _ _ hR
    refine A.pass_mul_of_forall ?_ hprod
    intro Q hQ P hP ha
    have hPtarget := (w.step hn ha (hu hQ)).2 htarget
    have hcredit : h ≤ A.tau x P :=
      credit_le_tau hP (fun hbad ↦ ht hbad hPtarget)
    obtain ⟨hj, hPf⟩ := hf hP
    rcases gain Q P R ha hQ hPf htarget hj hi with rfl | ⟨hne, hpass⟩
    · exact .inl (hcredit.trans (le_max_right _ _))
    · rw [Nat.add_comm h c]
      exact .inr ⟨.inl hne, add_le_add (credit_le_tau hQ hpass) hcredit⟩

lemma grade_letter {u : A} (hu : A.spec p.m u ⊆ s.letter) :
    D.mat u ∈ (w.pot A).grade 1 0 := by
  intro i j n h hn x hx
  exact w.block D hu hn hx fun _ _ _ _ _ _ _ _ _ ↦ .inl rfl

lemma grade_mid {u : A} (hu : A.spec p.m u ⊆ s.letter)
    (hm : ∀ Q ∈ A.spec p.m u, Q ≠ 0 ∧ A.Pass 1 u Q) :
    D.mat u ∈ (w.pot A).grade 1 1 := by
  intro i j n h hn x hx
  exact w.block D hu hn hx fun Q _ _ _ hQ _ _ _ _ ↦ .inr (hm Q hQ)

lemma grade_lo {u : A} (hu : A.spec p.m u ⊆ s.letter)
    (hlo : ∀ Q ∈ A.spec p.m u, Q.s ≤ (↑(p.a / 4) : EReal)) :
    mask (fun i j ↦ p.a ≤ s.time i - s.time j) (D.mat u) ∈ (w.pot A).grade 1 p.m := by
  intro i j n h hn x hx
  rw [mask_apply]
  split
  · rename_i hfast
    apply w.block D hu hn hx
    intro Q P R ha hQ hf ht hj hi
    exact ((w.speed hn ha (hu hQ) hf ht hj hi).1 (hlo Q hQ)).not_ge hfast |>.elim
  · exact Submodule.zero_mem _

lemma grade_hi {u : A} (hu : A.spec p.m u ⊆ s.letter)
    (hhi : ∀ Q ∈ A.spec p.m u, (↑(4 * p.b) : EReal) ≤ Q.s) :
    mask (fun i j ↦ s.time i - s.time j < p.b) (D.mat u) ∈ (w.pot A).grade 1 p.m := by
  intro i j n h hn x hx
  rw [mask_apply]
  split
  · rename_i hslow
    apply w.block D hu hn hx
    intro Q P R ha hQ hf ht hj hi
    exact hslow.not_ge ((w.speed hn ha (hu hQ) hf ht hj hi).2 (hhi Q hQ)) |>.elim
  · exact Submodule.zero_mem _

open scoped Matrix.Module

omit [DecidableEq C] in
private lemma anchor_state {y : A} (hy : A.spec p.m y ⊆ s.anchor) (j : C) :
    D.cut y j ∈ w.state A j 0 0 := by
  rw [w.mem_state]
  constructor
  · intro P hp
    obtain ⟨hyP, hj⟩ := D.spec_proj j _ _ hp
    exact ⟨hj, w.anchor_forward (hy hyP)⟩
  · rw [A.spec_bot]
    exact Set.empty_subset _

/-- A full-credit matrix gives no contribution at any endpoint. -/
lemma full_discard {y : A} (hy : A.spec p.m y ⊆ s.anchor)
    {M : Matrix C C (Module.End k A)} (hm : M ∈ (w.pot A).grade (2 * p.k) p.m)
    (i : C) :
    (M • D.cut y) i ∈ confined A p.m s.endpointᶜ := by
  rw [Matrix.Module.smul_apply]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  have hy0 := w.anchor_state D hy j
  have h := hm i j 0 0 (by omega) _ hy0
  simp only [zero_add, w.mem_state] at h
  intro P hp hep
  exact h.2 hp (w.endpoint_target hep)

/-- A slow matrix (even with no credits required) gives no contribution either.
Indeed, for a block in row `i`, column `j` to contribute, the anchor piece in `j` would
have to contribute somewhere in the target region. But then `gap` forces the time
difference to be large. -/
lemma slow_discard {y : A} (hy : A.spec p.m y ⊆ s.anchor)
    {M : Matrix C C (Module.End k A)} (hm : M ∈ (w.pot A).grade (2 * p.k) 0)
    (hslow : ∀ i j, M i j ≠ 0 → s.time i - s.time j < 2 * p.k * p.a)
    (i : C) :
    (M • D.cut y) i ∈ confined A p.m s.endpointᶜ := by
  rw [Matrix.Module.smul_apply]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  by_cases hz : M i j = 0
  · rw [hz, zero_smul]
    exact Submodule.zero_mem _
  intro R hr he
  have hy0 := w.anchor_state D hy j
  have hi := ((w.mem_state.mp (hm i j 0 0 (by omega) _ hy0)).1 hr).1
  have hym : D.cut y j ∈ w.state A j 0 p.m := by
    refine w.mem_state.mpr ⟨(w.mem_state.mp hy0).1, ?_⟩
    intro P hp ht
    obtain ⟨hyP, hj⟩ := D.spec_proj j _ _ hp
    exact (hslow i j hz).not_ge (w.gap (hy hyP) ht he hj hi)
  have h := hm i j 0 p.m (by omega) _ hym
  simp only [zero_add, add_zero, w.mem_state] at h
  exact h.2 hr (w.endpoint_target he)

end Speed

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag
end
end

end

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag.Correction

/-!
# Applying the correction formula in a tag test

Apply the formula's matrix criterion to the `Pot` instance from `Grades`. Split the selected
low letter into three pieces by horizontal cuts. Its middle piece has the positive credit
needed in the criterion, by the low-band condition. The side pieces meet the masked full-credit
conditions by speed, as in §"Eliminating the slow and Keep terms" in the ERH manuscript.

Letter values are normalized here by dividing by powers of `γ`, a scalar unit at the test place.
We scale the matrix conclusion back so that it directly compares to the integral circuit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag

variable {k : Type} [Field k] {C : Type}

/-- Letter assumptions in one job, interpreted in the spectral algebra. -/
structure LetterConditions (p : Params) (s : Scene C) {A : SpectralAlgebra k p.m} (γ : k)
    (u : Letter p.B → A) : Prop where
  letter_spec (l : Letter p.B) : A.spec p.m (u l) ⊆ s.letter
  bit_mul : u .bit * u .bit = u .bit
  low_sub_pad (i : Fin p.B) : u (.low i) - u (.pad i) = γ • u .bit
  low_pass : ∃ j : Fin p.B, ∀ P : Momentum,
    (↑(p.a / 4) : EReal) ≤ P.s → P.s ≤ (↑(4 * p.b) : EReal) →
      A.Pass 1 (u (.low j)) P

variable {p : Params} {s : Scene C} {A : SpectralAlgebra k p.m} {γ : k} {u : Letter p.B → A}

/-- Normalize letter values for the formula criterion. -/
private lemma normalize (hγ : γ ≠ 0) (h : LetterConditions p s γ u) :
    ∃ v : Letter p.B → A, LetterConditions p s 1 v ∧
      ∀ l, u l = γ ^ l.scaled • v l := by
  refine ⟨fun l ↦ (γ ^ l.scaled)⁻¹ • u l, ?_, ?_⟩
  · exact {
      letter_spec := fun l ↦ (A.spec_smul_subset _ _ _).trans (h.letter_spec l)
      bit_mul := by simpa using h.bit_mul
      low_sub_pad := fun i ↦ by
        simp only [Letter.scaled, pow_one, ← smul_sub, h.low_sub_pad, pow_zero,
          inv_one, one_smul, inv_smul_smul₀ hγ]
      low_pass := by
        obtain ⟨j, hj⟩ := h.low_pass
        exact ⟨j, fun P hlo hhi ↦ (hj P hlo hhi).smul _⟩
    }
  · intro l
    exact (smul_inv_smul₀ (pow_ne_zero _ hγ) _).symm

private lemma apos (p : Params) : 0 < p.a := by
  have hq := p.q_lower
  have hq' : 0 < p.q := by omega
  have hB : 0 < p.B := hq'.trans_le p.B_lower
  have hm : 0 < p.m := (pow_pos hB _).trans_le p.m_lower
  unfold Params.a Params.k
  positivity

variable [Fintype C] [DecidableEq C]

namespace Speed

variable (w : Speed p s) (D : Cuts A s.cone)

/-- Witness the window test for normalized letters. -/
private lemma window_test (h : LetterConditions p s 1 u) :
    Nonempty (WindowTest s.time p.a p.b p.m (fun l ↦ D.mat (u l)) (w.pot A)) := by
  obtain ⟨j, hj⟩ := h.low_pass
  let x := u (.low j)
  have hx := h.letter_spec (.low j)
  obtain ⟨L, R, split, hL, hR⟩ := A.split (EuclideanSpace.single 0 1) (p.a / 4)
  obtain ⟨M, H, split', hM, hH⟩ := A.split (EuclideanSpace.single 0 1) (4 * p.b)
  have hlo : A.spec p.m (L x) ⊆ s.letter := fun _ hp ↦ hx (hL _ _ hp).1
  have hmid : A.spec p.m (M (R x)) ⊆ s.letter :=
    fun _ hp ↦ hx (hR _ _ (hM _ _ hp).1).1
  have hhi : A.spec p.m (H (R x)) ⊆ s.letter :=
    fun _ hp ↦ hx (hR _ _ (hH _ _ hp).1).1
  exact ⟨{
    chunk := j
    lo := D.mat (L x)
    mid := D.mat (M (R x))
    hi := D.mat (H (R x))
    pool := Set.range D.mat
    commute := by
      rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact (Commute.all a b).map _
    letter_pool _ := ⟨_, rfl⟩
    lo_pool := ⟨_, rfl⟩
    mid_pool := ⟨_, rfl⟩
    hi_pool := ⟨_, rfl⟩
    idem := by rw [← map_mul, h.bit_mul]
    low_sub_pad i := by rw [← map_sub, h.low_sub_pad, one_smul]
    split := by rw [← map_add, ← map_add, add_assoc, split', split]
    letter_mem l := w.grade_letter D (h.letter_spec l)
    lo_mem := w.grade_letter D hlo
    hi_mem := w.grade_letter D hhi
    mid_mem := by
      apply w.grade_mid D hmid
      intro Q hQ
      have hlow : (↑(p.a / 4) : EReal) ≤ Q.s := (hR _ _ (hM _ _ hQ).1).2
      constructor
      · rintro rfl
        rw [Momentum.zero_s] at hlow
        exact (EReal.coe_pos.mpr (div_pos (apos p) (by norm_num))).not_ge hlow
      · intro hbad
        exact hj Q hlow (hM _ _ hQ).2 (hR _ _ (hM _ _ hbad).1).1
    lo_mask_mem := w.grade_lo D hlo fun _ hp ↦ (hL _ _ hp).2
    hi_mask_mem := w.grade_hi D hhi fun _ hp ↦ (hH _ _ hp).2
  }⟩

open scoped Matrix.Module

include w in
/-- Agreement given by the formula in the spectral model with linear cuts. -/
lemma correction {f : Expr C (Letter p.B)} (hf : IsCorrection p s.time f)
    (hγ : γ ≠ 0) (h : LetterConditions p s γ u)
    {y : A} (hy : A.spec p.m y ⊆ s.anchor) (i : C) :
    D.cut (γ ^ p.d • (u .bit * y)) i -
      (f.eval (fun l ↦ D.mat (u l)) • D.cut y) i ∈ confined A p.m s.endpointᶜ := by
  obtain ⟨v, hv, hu⟩ := normalize hγ h
  let T := fun l ↦ D.mat (v l)
  obtain ⟨X, hX, Y, hY, hid, hslow⟩ :=
    hf.criterion T (w.pot A) (w.window_test D hv).some
  have hu_mat : (fun l ↦ D.mat (u l)) = (fun l ↦ γ ^ l.scaled • T l) := by
    funext l
    rw [hu, map_smul]
  have hbit : u .bit = v .bit := by simpa using hu .bit
  rw [hu_mat, hf.homogeneous.eval_scale, smul_assoc, Pi.smul_apply,
    Cuts.cut, map_smul, ← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  rw [hbit, ← Cuts.cut, ← D.mat_smul_cut]
  change (T .bit • D.cut y) i - (f.eval T • D.cut y) i ∈ _
  rw [← Pi.sub_apply, ← sub_smul, hid, add_smul, Pi.add_apply]
  exact Submodule.add_mem _ (w.full_discard D hy hX i) (w.slow_discard D hy hY hslow i)

end Speed

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag
end
end

end

/-!
# Comparing actual splits with linear cuts

This is the comparison in the manuscript's lemma "Comparison of the two computations".
Here we compare *before* dividing by powers of `γ`. Up to the maximum degree, discrepancies
don't reach the target region. Splits of a zero input need not be zero. Only the sum identity
and spectral confinement are used, not uniqueness of splits.

Taken together with the correction formula in the linear model, this yields the one-job tag
claim abstracted inside the virtual spectral algebra (`trace_tag`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag

open scoped Matrix.Module

variable {k : Type} [Field k] {C : Type} {p : Params} {A : SpectralAlgebra k p.m} {s : Scene C}

/-- Spectral confinement supplied by the walls in a fan split. -/
def safeHold (s : Scene C) {m : ℕ} (A : SpectralAlgebra k m) (i : C) (x : A) : Prop :=
  A.spec m x ⊆ s.safe i

namespace Speed

variable (w : Speed p s) (A)

/-- Allowed discrepancy at a node of degree `n`. -/
private def errors (n : ℕ) : Submodule k A :=
  confined A p.m (w.target n)ᶜ

private lemma errors_mono : Monotone (w.errors A) :=
  fun _ _ hn _ hx _ hp ht ↦ hx hp (w.target_anti hn ht)

variable {A} [Fintype C] (D : Cuts A s.cone)

/-- Discrepancy between the linear cut and an actual split. -/
private lemma split_error {y : A} {ys : C → A}
    (hs : IsSplit (safeHold s A) y ys) (i : C) :
    D.proj i y - ys i ∈ w.errors A 0 := by
  classical
  have off {a b : C} (hne : b ≠ a) :
      D.proj a (ys b) ∈ w.errors A 0 := by
    intro P hp ht
    obtain ⟨hp', ha⟩ := D.spec_proj a _ _ hp
    exact hne (w.unique ht (hs.held b hp') ha)
  rw [← D.sum_proj (ys i), ← hs.sum_eq, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  by_cases h : j = i
  · rw [h, sub_self]
    exact Submodule.zero_mem _
  exact Submodule.sub_mem _ (off h) (off (Ne.symm h))

/-- One block step. -/
private lemma block_error {x v u : A} {ys : C → A}
    (hs : IsSplit (safeHold s A) (u * x) ys)
    (hu : A.spec p.m u ⊆ s.letter)
    {n : ℕ} (hn : n < 2 * p.k) (hx : v - x ∈ w.errors A n) (i : C) :
    D.proj i (u * v) - ys i ∈ w.errors A (n + 1) := by
  rw [← sub_add_sub_cancel (D.proj i (u * v)) (D.proj i (u * x)), ← map_sub, ← mul_sub]
  refine Submodule.add_mem _ ?_
    (w.errors_mono A (Nat.zero_le _) (w.split_error D hs i))
  intro R hr ht
  have hprod := (D.spec_proj i _ _ hr).1
  obtain ⟨Q, hQ, P, hP, ha, -⟩ := A.spec_mul hprod
  exact hx hP ((w.step hn ha (hu hQ)).2 ht)

variable [DecidableEq C] {L : Type}

/-- Through any run, each discrepancy lies in the allowed submodule. -/
private lemma run_error {u : L → A} (hu : ∀ l, A.spec p.m (u l) ⊆ s.letter)
    {e : Expr C L} {x y : C → A} (run : Run (safeHold s A) u e x y)
    {v : C → A} {n : ℕ} (hn : n + e.deg (fun _ ↦ 1) ≤ 2 * p.k)
    (hx : ∀ i, v i - x i ∈ w.errors A n) (i : C) :
    (e.eval (fun l ↦ D.mat (u l)) • v) i - y i ∈ w.errors A (n + e.deg (fun _ ↦ 1)) := by
  induction run generalizing n v i with
  | diag z keep x =>
    rw [Expr.eval, Expr.deg, add_zero, Matrix.Module.smul_apply,
      Fintype.sum_eq_single i, Matrix.diagonal_apply_eq]
    · dsimp only
      by_cases h : keep i = true
      · rw [ite_eq_left h, ite_eq_left h, Int.cast_smul_eq_zsmul, ← smul_sub]
        exact zsmul_mem (hx i) _
      · rw [ite_eq_right h, ite_eq_right h, zero_smul, zero_smul, sub_self]
        exact Submodule.zero_mem _
    · intro j h
      rw [Matrix.diagonal_apply_ne _ (Ne.symm h), zero_smul]
  | @block dst src l x ys hs =>
    rw [Expr.eval, Expr.deg, Matrix.Module.single_smul, ← Pi.sub_apply, ← Pi.single_sub,
      Pi.single_apply]
    split
    · exact w.block_error D hs (hu l) hn (hx src) _
    · exact Submodule.zero_mem _
  | add _ _ ihF ihG =>
    rw [Expr.deg] at hn
    rw [Expr.eval, Expr.deg, add_smul, Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact Submodule.add_mem _
      (w.errors_mono A (Nat.add_le_add_left (le_max_left _ _) n) (ihF (by omega) hx i))
      (w.errors_mono A (Nat.add_le_add_left (le_max_right _ _) n) (ihG (by omega) hx i))
  | @mul F G _ _ _ _ _ ihF ihG =>
    rw [Expr.eval, mul_smul]
    rw [Expr.deg, add_comm (F.deg _) (G.deg _), ← add_assoc] at hn ⊢
    exact ihF hn (ihG (by omega) hx) i

include w D in
/-- Tag verification of one job, inside the spectral algebra.

On endpoints: each end cell of the actual output agrees with that component of the linear cut
of the target; the cut components in other cells can't contribute.

On the remaining horizontal band: all actual end-cell components are ruled out directly by
their walls. This part does not use the comparison. -/
theorem trace_tag {u : Letter p.B → A} {γ : k} (hγ : γ ≠ 0)
    (h : LetterConditions p s γ u) {y : A} (hy : A.spec p.m y ⊆ s.anchor)
    {f : Expr C (Letter p.B)} (hf : IsCorrection p s.time f)
    {r : A} (ht : Trace (safeHold s A) u y f s.ends r) :
    A.spec p.m (γ ^ p.d • (u .bit * y) - r) ⊆ s.endpointᶜ ∧
      A.spec p.m r ⊆ s.restᶜ := by
  obtain ⟨x, z, hs, run, rfl⟩ := ht
  let g := γ ^ p.d • (u .bit * y)
  constructor
  · change g - (∑ i ∈ s.ends, z i) ∈ confined A p.m _
    rw [← D.sum_proj g, ← Finset.univ_inter s.ends, ← Finset.filter_mem_eq_inter,
      Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i ∈ s.ends
    · let v := (f.eval (fun l ↦ D.mat (u l)) • D.cut y) i
      rw [ite_eq_left hi, ← sub_add_sub_cancel _ v]
      refine Submodule.add_mem _ (w.correction D hf hγ h hy i) ?_
      have hn : 0 + f.deg (fun _ ↦ 1) ≤ 2 * p.k := by rw [zero_add]; exact hf.deg
      have herr : v - z i ∈ w.errors A (2 * p.k) :=
        w.errors_mono A hn (w.run_error D h.letter_spec run hn (w.split_error D hs) i)
      intro P hp he
      exact herr hp (w.endpoint_target he)
    · rw [ite_eq_right hi, sub_zero]
      intro P hp he
      exact hi (w.mem_ends he (D.spec_proj _ _ _ hp).2)
  · have held : ∀ i, safeHold s A i (z i) :=
      run.held hs.held
        (fun i ↦ (confined A p.m (s.safe i)).zero_mem)
        (fun i _ _ ↦ (confined A p.m (s.safe i)).add_mem)
        (fun i n _ ↦ (confined A p.m (s.safe i)).smul_of_tower_mem n)
    change (∑ i ∈ s.ends, z i) ∈ confined A p.m _
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    intro P hp hr
    exact w.not_safe hr hi (held i hp)

end Speed

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag
