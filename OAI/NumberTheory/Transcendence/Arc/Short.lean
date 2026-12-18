module

public import OAI.NumberTheory.Transcendence.Arc.Preparation
import OAI.NumberTheory.Transcendence.Curves.Continuation.Cut
import OAI.NumberTheory.Transcendence.Exponential.Transport.LoopDress
import OAI.NumberTheory.Transcendence.Arc.Arithmetic
import OAI.NumberTheory.Transcendence.Curves.Localization.Geometry
import OAI.NumberTheory.Transcendence.Shared.AnalyticMatrix
public import OAI.NumberTheory.Transcendence.Curves.Continuation.Display
import OAI.NumberTheory.Transcendence.Shared.Matrix.UnitriangularGrowth
import OAI.NumberTheory.Transcendence.Shared.MatOp
import OAI.NumberTheory.Transcendence.Shared.PowBound

section
-- merged from OAI.NumberTheory.Transcendence.Arc.SlotGate

/-!
# The scalar arithmetic gate

Once prepared, slot data define the arithmetic gate of the arc for every
base length, independently of the representation (and even of the desired
secondary precision). This file has its invariance, height estimate, and how
it transforms algebraically in the presence of a representation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arc

open Matrix MatrixApprox Curves.Continuation
open scoped Classical Kronecker

/-! ## Wrapping a bare jet transfer in power series -/

section

variable {S H R : Type*} [Fintype S] [CommRing R] {m l : ℕ}

def wrap (w : Matrix S H (PowerSeries R)) (r : Matrix H S (PowerSeries R))
    (t : Matrix (Fin m) (Fin l) R) : Matrix (H × Fin m) (H × Fin l) R :=
  jetMat m r * ((1 : Matrix S S R) ⊗ₖ t) * jetMat l w

lemma wrap_def [DecidableEq S] (w : Matrix S H (PowerSeries R))
    (r : Matrix H S (PowerSeries R)) (t : Matrix (Fin m) (Fin l) R) :
    wrap w r t = jetMat m r * ((1 : Matrix S S R) ⊗ₖ t) * jetMat l w := by
  have he : ‹DecidableEq S› = Classical.typeDecidableEq S := Subsingleton.elim _ _
  rw [he]
  rfl

variable (w : Matrix S H (PowerSeries R)) (r : Matrix H S (PowerSeries R))
    (t : Matrix (Fin m) (Fin l) R)

lemma map_wrap {R' : Type*} [CommRing R'] (f : R →+* R') :
    (wrap w r t).map f =
      wrap (w.map (PowerSeries.map f)) (r.map (PowerSeries.map f)) (t.map f) := by
  simp [wrap, Matrix.map_mul, jetMat_map, MatrixApprox.map_kronecker]

lemma wrap_relabel {H' S' : Type*} [Fintype S'] (e : S' ≃ S) (i j : H' → H) :
    wrap (w.submatrix e i) (r.submatrix j e) t =
      (wrap w r t).submatrix (Prod.map j id) (Prod.map i id) := by
  rw [wrap, wrap, ← submatrix_mul_equiv _ _ _ (Equiv.prodCongr e (.refl _)),
    ← submatrix_mul_equiv _ _ _ (Equiv.prodCongr e (.refl _))]
  have he :
      ((1 : Matrix S S R) ⊗ₖ t).submatrix
        (Equiv.prodCongr e (.refl _)) (Equiv.prodCongr e (.refl _)) =
        (1 : Matrix S' S' R) ⊗ₖ t := by
    ext; simp [Matrix.one_apply]
  rw [he]
  rfl

variable {J : Type*} [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]

open Exponential.Transport.Loop in
lemma wrap_tensor (M M' : Matrix J J (PowerSeries R)) :
    onLast H (jetMat m M') * onSides J (wrap w r t) * onLast H (jetMat l M) =
      wrap (w ⊗ₖ M) (r ⊗ₖ M') t := by
  have hl (m) (M : Matrix J J (PowerSeries R)) : onLast H (jetMat m M) = band H m M := by
    ext ⟨⟨i,_⟩,_⟩ ⟨⟨j,_⟩,_⟩
    by_cases h : i = j <;> simp [band, onLast_apply, jetMat_apply', h]
  have hs : onSides J (wrap w r t) = widen J (wrap w r t) := by
    ext
    simp [onSides_apply, widen, swap, Matrix.one_apply]
  rw [hl, hl, hs, wrap_def, wrap_def, widen_mul, widen_mul, widen_kron,
      one_kronecker_one, ← band_mul_jet, ← jet_mul_band]
  simp only [Matrix.mul_assoc]

end

/-! ## Slot gate -/

variable {ι : Type} [DecidableEq ι] [Fintype ι] {n : ℕ} [NeZero n]

namespace Slot

def gate (s : Slot ι n) (m l : ℕ) (w : ℕ → qbar) :=
  wrap s.write s.read (tau m l w)

variable {s : Slot ι n} {t : Transition ι} {w : ℕ → qbar} {C H : ℝ}

lemma Controlled.gate_invariant (h : s.Controlled t C H) (hw : ∀ i, (w i : ℂ) ∈ t.K)
    (m l : ℕ) (σ : GK t.K) (u' b' u b) :
    (σ : GQ) (s.gate m l w (u', b') (u, b)) =
      s.gate m l w (t.dst.orient σ n * u', b') (t.src.orient σ n * u, b) := by
  obtain ⟨e, ha, hb⟩ := h.invariant σ
  let f := (σ : GQ).toAlgHom.toRingHom
  have he : (fun i => f (w i)) = w :=
    funext fun i => (mem_GK _).mp σ.property _ (hw i)
  have hl : s.write.map (PowerSeries.map f) = s.write.submatrix e (t.src.orient σ n * ·) :=
    Matrix.ext ha
  have hr : s.read.map (PowerSeries.map f) = s.read.submatrix (t.dst.orient σ n * ·) e :=
    Matrix.ext hb
  change (s.gate m l w).map f (u', b') (u, b) = _
  rw [gate, map_wrap, hl, hr, map_tau, he, wrap_relabel]
  rfl

def lifted (σ : GQ) (h : Hol ι) : GL ι (PowerSeries ℂ) :=
  GeneralLinearGroup.map (PowerSeries.map (emb σ)) h

lemma map_sandwich_gate {J : Type} [DecidableEq J] [Fintype J] (p : Poly ι J)
    (σ : GQ) (h h' : Hol ι) (m l : ℕ) :
    (sandwich p h h' (s.gate m l w)).map (emb σ) =
      wrap (s.write.map (PowerSeries.map (emb σ)) ⊗ₖ run p (lifted σ h))
        (s.read.map (PowerSeries.map (emb σ)) ⊗ₖ run p (lifted σ h'))
        (tau m l (fun i => emb σ (w i))) := by
  rw [map_sandwich, gate, map_wrap, map_tau, wrap_tensor]
  rfl

open Real (log exp)

/-- Height slope on the scalar gate, linear in the jet length times log modulus.
We amortize both the slot dimension and the fixed intercept. -/
lemma gate_height (t : Transition ι) (l : ℕ) (w : ℕ → qbar) (C : ℝ) :
    ∃ B : ℝ, ∀ n : ℕ, [NeZero n] → 2 ≤ n →
      ∀ (s : Slot ι n) (H : ℝ), s.Controlled t C H →
      ∀ m : ℕ, (Fintype.card s.S : ℝ) ≤ m → H ≤ m →
        SmallHeight (B * m * log n) (s.gate m l w) := by
  obtain ⟨c, hc, hτ⟩ := tau_height l w
  refine ⟨C * (1 + 2 ^ l) + (5 + c + 2 ^ l) / log 2,
      fun n _ hn s H h m hs hH => ?_⟩
  unfold gate wrap
  refine (((h.height_read m).mul (SmallHeight.one.kronecker (hτ m))).mul
    (h.height_write _)).mono ?_
  have hlog (k : ℕ) : log (Fintype.card (s.S × Fin k)) ≤ (m : ℝ) + k := by
    by_cases hz : Fintype.card (s.S × Fin k) = 0
    · rw [hz, Nat.cast_zero, Real.log_zero]
      positivity
    rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add,
      Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have hexp (x : ℝ) : x ≤ exp x := by linarith only [Real.add_one_le_exp x]
    exact mul_le_mul (hs.trans (hexp _))
      (hexp _) (by positivity) (Real.exp_pos _).le
  have hd : 0 < log 2 := Real.log_pos (by norm_num)
  have hq : (1 : ℝ) ≤ log n / log 2 :=
    (one_le_div hd).mpr (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have he := hlog (len m l)
  have eq : (len m l : ℝ) = 2 ^ l * m := by rw [len_eq]; push_cast; rfl
  rw [eq] at he ⊢
  rw [div_eq_mul_inv] at hq ⊢
  linarith only [hH, hlog m, he,
    mul_le_mul_of_nonneg_left hq
      (show 0 ≤ (5 + c + 2 ^ l) * (m : ℝ) by positivity)]

end Slot
end OAI.NumberTheory.Transcendence.Arc
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Arc.Scene

/-!
# Running a test on a scene

Apply the test representation blockwise over the terrain. This gives a
display whose full tag-to-tag transfer is exactly dressing of the arithmetic
gate, by the Taylor series property.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arc

open Matrix MatrixApprox Curves Kernel Continuation Groups
open Real (exp log)
open scoped Classical Kronecker MvPolynomialNorm

variable {ι J : Type} [DecidableEq ι] [Fintype ι]
variable {gr : ι → ℕ} {C H : ℝ}

/-! ## Analyticity and norm for test representations -/

lemma analytic_entries {f : ℂ → GL ι ℂ} {x : ℂ}
    (hf : ∀ i j, AnalyticAt ℂ (fun z => (f z).val i j) x)
    (v) : AnalyticAt ℂ (fun z => glEntries (f z) v) x := by
  rcases v with ⟨_|_,i,j⟩
  · exact hf i j
  · exact analyticAt_GL_inv f hf i j

lemma analytic_run {f : ℂ → GL ι ℂ} {x : ℂ}
    (hf : ∀ i j, AnalyticAt ℂ (fun z => (f z).val i j) x)
    (p : Poly ι J) (i j) :
    AnalyticAt ℂ (fun z => run p (f z) i j) x := by
  simp_rw [run_apply]
  exact .aeval_mvPolynomial (analytic_entries hf) _

lemma taylorSeries_run {f : ℂ → GL ι ℂ} {x : ℂ}
    (hf : ∀ i j, AnalyticAt ℂ (fun z => (f z).val i j) x)
    {F : GL ι (PowerSeries ℂ)}
    (he : ∀ v, taylorSeries x (fun z => glEntries (f z) v) = glEntries F v)
    (p : Poly ι J) (i j) :
    taylorSeries x (fun z => run p (f z) i j) = run p F i j := by
  simp_rw [run_apply]
  rw [taylorSeries_aeval_mvPolynomial (analytic_entries hf), funext he]

variable {d : ℕ} [Fintype J] [DecidableEq J] {p : Poly ι J}

lemma Test.small_run (hp : Test gr d p)
    {g : GL ι ℂ} {u : ℝ} (hu : 0 ≤ u) (hg : MatSmall u g.val) (hg' : MatSmall u g⁻¹.val) :
    MatSmall (d + d * u) (run p g) := by
  have he : ∀ v, ‖glEntries g v‖ ≤ exp u := by
    rintro ⟨_|_,i,j⟩
    · exact hg i j
    · exact hg' i j
  have hb := Real.one_le_exp hu
  intro i j
  rw [run_apply, MvPolynomial.aeval_def, Real.exp_add, Real.exp_nat_mul]
  refine (MvPolynomial.norm_eval₂Hom_le_pow ?_ hb he _).trans
    (mul_le_mul (hp.norm i j) (pow_le_pow_right₀ hb (hp.degree i j))
      (by positivity) (Real.exp_pos _).le)
  intro a; simp [Int.norm_eq_abs]

/-! ## On a moderate terrain -/

namespace Terrain

variable {A : Finset ℂ} {S : Type} [Fintype S] {T : Terrain ι S A}
variable {x y : U A}

def test (T : Terrain ι S A) (p : Poly ι J) : Wreath T.F S J where
  chart := T.chart
  act := T.act
  block q i := run p (T.tr q i)

namespace Moderate
variable (h : T.Moderate gr C H)
include h

lemma tr_inv (q : πpath x y) (i) :
    T.tr q.symm (T.act q i) = (T.tr q i)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← h.trans_tr, Path.Homotopic.Quotient.trans_symm, h.refl_tr]

lemma analytic_inv (x u i j) :
    AnalyticAt ℂ (fun z => (T.localMat x u z)⁻¹.val i j) (x : ℂ) :=
  analyticAt_GL_inv _ (h.analytic x u) i j

lemma test_sound (hp : Test gr d p) : (T.test p).Sound where
  refl := h.refl
  trans := h.trans
  refl_block x i := by simp [test, h.refl_tr, hp.one]
  trans_block q q' i := by
    simp only [test]
    rw [h.trans_tr, hp.mul _ _ (h.upper _ _) (h.upper _ _)]
  analytic_chart x s i := h.analytic_write x i s
  analytic_block x i := analytic_run (h.analytic x i) p
  analytic_chart_rev := h.analytic_read
  analytic_block_rev x i a b := by
    simp only [test, h.tr_inv]
    exact analytic_run (h.analytic_inv x i) p a b

lemma block_small (hp : Test gr d p) {r : ℝ} (hr : 1 ≤ r) (hC : 0 ≤ C)
    (he : Edge (exp r) x y) (i) :
    MatSmall (d + d * (C * r)) ((T.test p).block (direct x y) i) := by
  apply hp.small_run (by positivity) (h.tr_small i hr he)
  rw [← h.tr_inv, direct_symm]
  exact h.tr_small _ hr he.symm

end Moderate
end Terrain

namespace Slot.Scene

variable {n : ℕ} [NeZero n] {t : Transition ι} {s : Slot ι n} {h h' : Hol ι}
    {σ : GQ} {R δ : ℝ} {l : ℕ} {w : ℕ → qbar}

variable (P : s.Scene t h h' σ R δ l w C H)

def D (p : Poly ι J) := (P.T.test p).display

lemma sound (hp : Test t.grade d p) : (P.D p).Sound :=
  (P.moderate.test_sound hp).display

def ins (p : Poly ι J) : Matrix (s.S × J) (Sheet ι n × J) ℂ :=
  (P.D p).ins (Prod.map P.a id)

def out (p : Poly ι J) : Matrix (Sheet ι n × J) (s.S × J) ℂ :=
  (P.D p).out (Prod.map P.b id)

lemma page (hp : Test t.grade d p) :
    (P.D p).page (Prod.map P.a id) =
      s.write.map (PowerSeries.map (emb σ)) ⊗ₖ run p (lifted σ h) := by
  refine (P.moderate.test_sound hp).page_eq _ _ _ P.write ?_
  intro u
  exact taylorSeries_run (P.moderate.analytic P.x (P.a u))
    (fun v => by rw [lifted, glEntries_map]; exact P.hol u v) p

lemma scan (hp : Test t.grade d p) :
    (P.D p).scan (Prod.map P.b id) =
      s.read.map (PowerSeries.map (emb σ)) ⊗ₖ run p (lifted σ h') := by
  refine (P.moderate.test_sound hp).scan_eq _ _ _ P.read ?_
  intro u
  simp only [Terrain.test, P.moderate.tr_inv]
  exact taylorSeries_run (P.moderate.analytic_inv P.y (P.b u))
    (fun v => by rw [lifted, glEntries_map]; exact P.hol' u v) p

/-- Compatibility of arithmetic and analytic transfers. -/
lemma full_gate (hp : Test t.grade d p) (m : ℕ) :
    (P.sound hp).system.fullG m l P.z (P.ins p) (P.out p) =
      (sandwich p h h' (s.gate m l w)).map (emb σ) := by
  rw [ins, out, (P.sound hp).fullG _ _ _ _ _ P.traces.source P.traces.target,
    P.scan hp, P.page hp, map_sandwich_gate, wrap_def, funext P.base]

def thru (p : Poly ι J) (q : πpath P.x P.y) : Matrix (Sheet ι n × J) (Sheet ι n × J) ℂ :=
  ((P.D p).move q).submatrix (Prod.map P.b id) (Prod.map P.a id)

lemma out_transfer_ins (hp : Test t.grade d p) (q : πpath (P.z 0) (P.z l)) :
    P.out p * (P.sound hp).system.T q * P.ins p =
      P.thru p (q.cast P.traces.source.symm P.traces.target.symm) :=
  (P.sound hp).out_transfer_ins _ _ _ P.traces.source P.traces.target

section
omit [DecidableEq J]

variable (p) in
lemma thru_apply (q : πpath P.x P.y) (i j) :
    P.thru p q i j = if P.b i.1 = P.T.act q (P.a j.1)
      then run p (P.T.tr q (P.a j.1)) i.2 j.2 else 0 :=
  rfl

lemma thru_of_match (p : Poly ι J) {q : πpath P.x P.y} {g : GL ι ℤ}
    (hm : P.T.Match P.a P.b t σ q g) :
    P.thru p q = simultaneous t σ n p g := by
  ext i j
  simp only [thru_apply, hm.update, hm.matrix]
  rfl

lemma thru_moves (p : Poly ι J) (q : πpath P.x P.y) :
    P.thru p q = 0 ∨
      ∃ g ∈ t.moves σ, P.T.Match P.a P.b t σ q g ∧ P.thru p q = simultaneous t σ n p g := by
  rcases P.moves q with e | ⟨g,hg,hm⟩
  · left
    ext i j
    rw [thru_apply, ite_eq_right (e _ _)]
    rfl
  · exact Or.inr ⟨_, hg, hm, P.thru_of_match p hm⟩

end

lemma thru_target (hp : Test t.grade d p) (hσ : σ = 1) :
    P.out p * (P.sound hp).system.T (Continuation.path l P.z) * P.ins p =
      simultaneous t σ n p t.target := by
  rw [P.out_transfer_ins hp, P.traces.path_eq]
  simpa using P.thru_of_match p (P.target hσ)

/-! ## Growth bounds -/

section
omit [DecidableEq J]

lemma ins_small (p : Poly ι J) : MatSmall (H + C * R) (P.ins p) := by
  have hx : InCore R P.x := P.traces.source ▸ P.chain.inCore (Nat.zero_le _)
  have hx' := hx.mono P.geom.pos (show R ≤ exp R by linarith only [Real.add_one_le_exp R])
  exact ((P.T.test p).chart_small (P.moderate.chart_small P.geom.one_le hx')).1.submatrix _ _

lemma out_small (p : Poly ι J) : MatSmall (H + C * R) (P.out p) := by
  have hy : InCore R P.y := P.traces.target ▸ P.chain.inCore le_rfl
  have hy' := hy.mono P.geom.pos (show R ≤ exp R by linarith only [Real.add_one_le_exp R])
  exact ((P.T.test p).chart_small (P.moderate.chart_small P.geom.one_le hy')).2.submatrix _ _

end

lemma growth (hp : Test t.grade d p) {r b : ℝ}
    (hr : R ≤ r) (hC : 1 ≤ C) (hH : 0 ≤ H) (hd : 1 ≤ (d : ℝ))
    (hb : 8 * (H + Fintype.card s.S + d * (C * r)) ≤ b) :
    (Fintype.card (s.S × J) : ℝ) ≤ exp b ∧
    (∀ {x y}, Edge (exp r) x y → MatSmall b ((P.sound hp).system.T (direct x y))) ∧
    MatSmall b (P.ins p) ∧ MatSmall b (P.out p) := by
  have hs := Nat.cast_nonneg (α := ℝ) (Fintype.card s.S)
  have hr' := P.geom.one_le.trans hr
  have hcr := one_le_mul_of_one_le_of_one_le hC hr'
  have h₁ := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ d) hcr
  have h₂ := le_mul_of_one_le_left (by positivity : 0 ≤ C * r) hd
  have hcard : (Fintype.card (s.S × J) : ℝ) ≤ exp (Fintype.card s.S + d) := by
    rw [Fintype.card_prod, Nat.cast_mul, Real.exp_add]
    exact mul_le_mul (le_trans (le_add_of_nonneg_right zero_le_one)
      (Real.add_one_le_exp _)) hp.card (by positivity) (Real.exp_pos _).le
  have hlog : log (Fintype.card (s.S × J)) ≤ Fintype.card s.S + d := by
    by_cases hz : Fintype.card (s.S × J) = 0
    · rw [hz, Nat.cast_zero, Real.log_zero]; positivity
    exact (Real.log_le_iff_le_exp (by positivity)).mpr hcard
  have hio : H + C * R ≤ b := by
    linarith only [hb, hs, hH, hcr, h₂, mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ C)]
  refine ⟨hcard.trans (Real.exp_le_exp.mpr (by linarith only [hb, hs, hH, hd, h₁])), ?_,
    (P.ins_small p).mono hio, (P.out_small p).mono hio⟩
  intro x y he
  refine ((P.T.test p).paint_small (P.moderate.block_small hp hr' (by positivity) he)
    (P.moderate.chart_small hr' he.source) (P.moderate.chart_small hr' he.target)).mono ?_
  rw [← ((P.D p).chart y).card, ← ((P.D p).chart x).card]
  linarith only [hlog, hb, hH, hs, hd, h₁, h₂]

end Slot.Scene
end OAI.NumberTheory.Transcendence.Arc
end
end

end

/-!
# Short paths across scenes

From controlled growth on edges and unipotence of the terrain
transport, we control even the integral transport matrices at a match.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arc
open Matrix MatrixApprox Curves Kernel Groups Filter
open Real (exp)
open scoped Matrix.Norms.Operator

variable {ι : Type} [DecidableEq ι] [Fintype ι]

namespace Terrain.Moderate

variable {gr : ι → ℕ} {C H R : ℝ}
variable {A : Finset ℂ} {S : Type} [Fintype S] {T : Terrain ι S A}
variable {x y : U A} {q : πpath x y} {N : ℕ}

private lemma tr_list (h : T.Moderate gr C H) (hR : 1 ≤ R)
    (hq : Short R N q) (u : T.F x) :
    ∃ l : List (Matrix ι ι ℂ), l.length = N ∧
      l.prod = (T.tr q u).val ∧
      ∀ M ∈ l, M.BlockUnitriangular gr ∧ MatSmall (C * R) M := by
  induction hq with
  | refl =>
    exact ⟨[], rfl, by rw [h.refl_tr]; rfl, by simp⟩
  | @step _ y z q _ he ih =>
    rw [h.trans_tr]
    obtain ⟨l, hl, hq, hb⟩ := ih
    refine ⟨(T.tr (direct y z) (T.act q u)).val :: l, by simp [hl], by simp [hq], ?_⟩
    intro M hM
    rcases List.mem_cons.mp hM with rfl | hM
    · exact ⟨h.upper .., h.tr_small _ hR (he.mono (by positivity)
        (by linarith only [Real.add_one_le_exp R]))⟩
    · exact hb M hM

private def trBound (ι : Type) [Fintype ι] (C R : ℝ) (N : ℕ) : ℝ :=
  Fintype.card ι * (1 + N * (Fintype.card ι * exp (C * R))) ^ Fintype.card ι

private lemma tr_le (h : T.Moderate gr C H) (hR : 1 ≤ R)
    (hq : Short R N q) (u : T.F x) :
    ‖(T.tr q u).val‖ ≤ trBound ι C R N := by
  obtain ⟨l, hl, e, hb⟩ := h.tr_list hR hq u
  rw [← e, trBound]
  apply opNorm_le_card (by positivity)
  simpa [hl] using entry_norm_prod_le l (Real.exp_pos _).le (fun _ h => (hb _ h).1)
    (fun _ h => (hb _ h).2)

end Terrain.Moderate

open Terrain.Moderate

private lemma isSmall_of_le {g : GL ι ℤ} {b : ℕ}
    (h : ‖(GeneralLinearGroup.map (Int.castRingHom ℂ) g).val‖ ≤ b)
    (h' : ‖(GeneralLinearGroup.map (Int.castRingHom ℂ) g)⁻¹.val‖ ≤ b) :
    IsSmall b g := by
  intro v
  have e : ‖glEntries (GeneralLinearGroup.map (Int.castRingHom ℂ) g) v‖ ≤ b := by
    rcases v with ⟨_|_,i,j⟩
    · exact (Matrix.norm_apply_le_linfty_opNorm _ i j).trans h
    · exact (Matrix.norm_apply_le_linfty_opNorm _ i j).trans h'
  rw [← Nat.cast_le (α := ℝ)]
  simpa [glEntries_map] using e

private lemma norm_three {B M : ℝ} {L R T : GL ι ℂ}
    (hL : ‖L.val‖ ≤ B) (hR : ‖R.val‖ ≤ B) (hT : ‖T.val‖ ≤ M) :
    ‖(L * T * R).val‖ ≤ B * M * B := by
  have hB := (norm_nonneg _).trans hL
  have hM := (norm_nonneg _).trans hT
  rw [Units.val_mul, Units.val_mul]
  exact (norm_mul_le ..).trans <| mul_le_mul
    ((norm_mul_le ..).trans <| mul_le_mul hL hT (norm_nonneg _) hB)
    hR (norm_nonneg _) (by positivity)

lemma eventually_matches_small {t : Transition ι}
    (ht : {g | ∃ σ, t.valid σ ∧ (g = t.src.period σ ∨ g = t.dst.period σ)}.Finite)
    (C R D : ℝ) (hR : 1 ≤ R) :
    ∀ᶠ c : ℕ in atTop, ∀ b : ℕ, 2 ≤ b →
      ∀ {S : Type} [Fintype S] {A H} {T : Terrain ι S A} (_ : T.Moderate t.grade C H)
        {x y} {n : ℕ} [NeZero n] {a : Sheet ι n → T.F x} {a' : Sheet ι n → T.F y}
        {p : πpath x y} {σ} (_ : t.valid σ) {g},
          Short R ⌈(D*b)^20⌉₊ p → T.Match a a' t σ p g → IsSmall (b^c) g := by
  obtain ⟨B,hB⟩ := (ht.image (fun g => max ‖g.val‖ ‖g⁻¹.val‖)).bddAbove
  have hpow : PowBound (fun x => B * trBound ι C R ⌈(D*x)^20⌉₊ * B) (fun x => x) := by
    unfold trBound
    fun_prop
  filter_upwards [hpow.bound] with c hc b hb
  intro S _ A H T h x y n _ a a' p σ hσ g hp hm
  obtain ⟨hs, hs'⟩ := max_le_iff.mp (hB ⟨_, ⟨σ,hσ,.inl rfl⟩, rfl⟩)
  obtain ⟨hd, hd'⟩ := max_le_iff.mp (hB ⟨_, ⟨σ,hσ,.inr rfl⟩, rfl⟩)
  specialize hc (b : ℝ) (by exact_mod_cast hb)
  rw [← Nat.cast_pow] at hc
  have eq : GeneralLinearGroup.map (Int.castRingHom ℂ) g =
      (t.dst.period σ)⁻¹ * T.tr p (a 1) * t.src.period σ := by
    rw [hm.matrix, Transition.dR]
    simp [mul_assoc]
  apply isSmall_of_le
  · rw [eq]
    exact (norm_three hd' hs (h.tr_le hR hp _)).trans hc
  · rw [eq, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, ← h.tr_inv, ← _root_.mul_assoc]
    exact (norm_three hs' hd (h.tr_le hR hp.symm _)).trans hc

end OAI.NumberTheory.Transcendence.Arc
