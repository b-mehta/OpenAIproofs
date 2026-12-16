module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.NilLift
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Tangent

/-! # Finite differences and partial derivatives in étale coordinates; critical points

Given a regular function `g` on `X`, on `X ×_S X`, locally along the diagonal,

  `g(x₁) - g(x₂) = ∑ i, (zᵢ(x₁) - zᵢ(x₂)) uᵢ(x₁,x₂)`

for any given étale coordinates `z` over `S` (see `Chart.exists_difference`).
Restricting `uᵢ` to the diagonal yields the i-th partial derivative.
This gives an algebraic proof of regularity of the stalkwise-defined raw
partial derivatives (`Chart.regAt_derivRaw`).

We also introduce predicates `Critical` at local-ring-valued points, and
`Morse` meaning nondegenerate critical point at field-valued points (though
we state the definitions and some lemmas generally). These are phrased via
tangent vectors for ease of functoriality under base change and étale maps.
See `Chart.critical_iff`, `Chart.morse_iff` for coordinate descriptions.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits Filter Topology

universe u

namespace RingHom

variable {R A k : Type*} [CommRing R] [CommRing A] [CommRing k]
  {ι : Type*} {f : R →+* A} {z : ι → A}

open Classical in
/-- Partial derivative in the chart `z`, or 0 outside the formal chart case. -/
def partDeriv (f : R →+* A) (z : ι → A) (i : ι) : f.Tangent (RingHom.id A) :=
  if h : f.FormalChart z then
    ((h.bijective_evalPi (RingHom.id A)).2 (fun j ↦ if i = j then 1 else 0)).choose
  else 0

lemma FormalChart.partDeriv_coord [inst : DecidableEq ι] (h : f.FormalChart z) (i j : ι) :
    f.partDeriv z i (z j) = if i = j then 1 else 0 := by
  rw [partDeriv, dite_eq_left h]
  obtain rfl : inst = fun _ _ ↦ Classical.propDecidable _ := Subsingleton.elim ..
  exact congrFun ((h.bijective_evalPi (RingHom.id A)).2
    (fun j ↦ @ite _ (i = j) (Classical.propDecidable _) 1 0)).choose_spec j

def partDir (f : R →+* A) (x : A →+* k) (z : ι → A) (i : ι) : f.Tangent x :=
  Tangent.map x (f.partDeriv z i)

lemma partDir_apply (x : A →+* k) (i : ι) (a : A) :
    f.partDir x z i a = x (f.partDeriv z i a) := rfl

lemma FormalChart.partDir_coord [DecidableEq ι] (h : f.FormalChart z) (x : A →+* k) (i j : ι) :
    f.partDir x z i (z j) = if i = j then 1 else 0 := by
  rw [partDir_apply, h.partDeriv_coord]
  split <;> simp

lemma FormalChart.sum_smul_partDir [Fintype ι] (h : f.FormalChart z) {x : A →+* k}
    (v : f.Tangent x) : ∑ i, v (z i) • f.partDir x z i = v := by
  classical
  exact h.unramCoord.ext_tangent fun i ↦ by simp [h.partDir_coord]

lemma FormalChart.tangent_eq_sum [Fintype ι] (h : f.FormalChart z) {x : A →+* k}
    (v : f.Tangent x) (a : A) :
    v a = ∑ i, v (z i) * x (f.partDeriv z i a) := by
  simpa only [Tangent.sum_apply, Tangent.smul_apply, partDir_apply] using
    DFunLike.congr_fun (h.sum_smul_partDir v).symm a

lemma FormalChart.partDeriv_map {S B : Type*} [CommRing S] [CommRing B] {g : S →+* B}
    (h : f.FormalChart z) (a : R →+* S) (b : A →+* B) (sq : b.comp f = g.comp a)
    (hg : g.FormalChart (b ∘ z)) (i : ι) (c : A) :
    g.partDeriv (b ∘ z) i (b c) = b (f.partDeriv z i c) := by
  classical
  have : Tangent.push a b sq (RingHom.id_comp b) (g.partDeriv (b ∘ z) i) =
      f.partDir b z i :=
    h.unramCoord.ext_tangent fun j ↦ (hg.partDeriv_coord i j).trans (h.partDir_coord b i j).symm
  exact DFunLike.congr_fun this c

lemma Tangent.apply_mem_pow (v : f.Tangent (RingHom.id A))
    {I : Ideal A} {a : A} {n : ℕ} (h : a ∈ I ^ (n + 1)) :
    v a ∈ I ^ n := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ'] at h
    refine Submodule.smul_induction_on h (fun b hb c hc ↦ ?_)
      (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
    rw [smul_eq_mul, Tangent.leibniz]
    refine add_mem ?_ (Ideal.mul_mem_right _ _ hc)
    rw [pow_succ']
    exact Ideal.mul_mem_mul hb (ih hc)

end RingHom

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {f : X ⟶ S} {ι : Type*} {x : X}
  {A : Type u} [CommRing A] [IsLocalRing A] {p : X.pt A}

namespace Tangent

variable (v : f.Tangent p)

lemma raw_congr {s t : X.Raw} (h : s p.support = t p.support) :
    v.raw s = v.raw t := congrArg v h

@[simp] lemma raw_sum (s : Finset ι) (t : ι → X.Raw) :
    v.raw (∑ i ∈ s, t i) = ∑ i ∈ s, v.raw (t i) := by simp [raw]

end Tangent

/-- Raw partial derivative as a derivation of raw rings. Useful on
the locus where `z` gives a chart. -/
def derivRaw (f : X ⟶ S) (z : ι → X.Raw) (i : ι) :
    f.rawMap.Tangent (RingHom.id X.Raw) :=
  .mk (fun g x ↦ (f.mapOs x).partDeriv (fun j ↦ z j x) i (g x))
    (fun g h ↦ funext fun x ↦ map_add _ (g x) (h x))
    (fun g h ↦ funext fun x ↦ RingHom.Tangent.leibniz _ (g x) (h x))
    (fun r ↦ funext fun x ↦ RingHom.Tangent.base _ (r (f x)))

variable (f) (z : ι → X.Raw)

lemma derivRaw_apply (i : ι) (g : X.Raw) (x : X) :
    f.derivRaw z i g x = (f.mapOs x).partDeriv (fun j ↦ z j x) i (g x) := rfl

/-- Tangent along a coordinate direction (if `z` gives a chart). -/
def coordDir (p : X.pt A) (i : ι) : f.Tangent p :=
  (f.mapOs p.support).partDir p.evalOs (fun j ↦ z j p.support) i

lemma coordDir_raw (p : X.pt A) (i : ι) (g : X.Raw) :
    (f.coordDir z p i).raw g = p.eval (f.derivRaw z i g) := rfl

variable {f}

namespace Chart

lemma coordDir_raw_coord [DecidableEq ι]
    (c : f.Chart p.support (fun i ↦ z i p.support)) (i j : ι) :
    (f.coordDir z p i).raw (z j) = if i = j then 1 else 0 :=
  c.formal.partDir_coord p.evalOs i j

end Chart

/-! ## Finite differences -/

open Scheme.pt

lemma Chart.eval_sub_mem (c : f.Chart x (fun i ↦ z i x))
    {B : Type u} [CommRing B] [IsLocalRing B] {r : A →+* B} [IsLocalHom r]
    {p q : X.pt A} (hx : p.support = x)
    (hr : p.map r = q.map r) (e : f.pt p = f.pt q) (g : X.Raw) :
    p.eval g - q.eval g ∈ Ideal.span (Set.range fun i ↦ p.eval (z i) - q.eval (z i)) := by
  let I := Ideal.span (Set.range fun i ↦ p.eval (z i) - q.eval (z i))
  have le : I ≤ RingHom.ker r := Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ by
    apply RingHom.mem_ker.mpr
    rw [map_sub, ← eval_map, ← eval_map, hr, sub_self])
  let r' := Ideal.Quotient.lift I r (fun _ ha ↦ le ha)
  have := r'.domain_nontrivial
  let π := Ideal.Quotient.mk I
  have surj : Function.Surjective π := Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective π surj
  have := IsLocalRing.of_surjective π surj
  have : IsLocalHom r' := ⟨by
    rintro a ha
    obtain ⟨b, rfl⟩ := surj a
    exact (IsUnit.of_map r b ha).map π⟩
  have : p.map π = q.map π := c.ext_local (p := r') z
    ((support_map ..).trans hx) (by rw [Scheme.pt.map_map, Scheme.pt.map_map]; exact hr)
    (by rw [pt_map, pt_map, e]) fun i ↦ by
      rw [eval_map, eval_map]
      exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_range_self i))
  apply Ideal.Quotient.eq.mp
  rw [← eval_map, ← eval_map, this]

variable {W : Scheme.{u}} {a b : W ⟶ X} {d : X ⟶ W}

lemma Chart.diff_mem (c : f.Chart x (fun i ↦ z i x))
    (e : a ≫ f = b ≫ f) (da : d ≫ a = 𝟙 X) (db : d ≫ b = 𝟙 X) (g : X.Raw) :
    a.rawMap g (d x) - b.rawMap g (d x) ∈
      Ideal.span (Set.range fun i ↦ a.rawMap (z i) (d x) - b.rawMap (z i) (d x)) := by
  simpa only [eval_pt, eval_ptOs] using
    c.eval_sub_mem z (p := a.pt (W.ptOs (d x))) (q := b.pt (W.ptOs (d x))) (r := d.mapOs x)
      (by rw [support_pt, support_ptOs, ← comp_apply, da]; rfl)
      (by rw [← pt_map, ← pt_map, ← pt_ptOs, ← pt_comp, ← pt_comp, da, db])
      (by rw [← pt_comp, ← pt_comp, e]) g

section fintype

variable [Fintype ι]

/-- Finite-difference identity at `y` expressing `g(a) - g(b)` as a linear
combination of the `zᵢ(a) - zᵢ(b)`. -/
def DifferenceAt (a b : W ⟶ X) (y : W) (z : ι → X.Raw) (g : X.Raw) (u : ι → W.Raw) : Prop :=
  a.rawMap g y - b.rawMap g y =
    ∑ i, (a.rawMap (z i) y - b.rawMap (z i) y) * u i y

lemma Chart.exists_difference (c : f.Chart x (fun i ↦ z i x))
    (e : a ≫ f = b ≫ f) (da : d ≫ a = 𝟙 X) (db : d ≫ b = 𝟙 X) (g : X.Raw) :
    ∃ u : ι → W.Raw, (∀ i, W.RegAt (d x) (u i)) ∧ DifferenceAt a b (d x) z g u := by
  obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun (W.Os (d x))).mp
    (c.diff_mem z e da db g)
  choose u hu eu using fun i ↦ W.exists_regAt (v i)
  refine ⟨u, hu, hv.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)⟩
  rw [smul_eq_mul, mul_comm, eu]

variable {z} {g : X.Raw} {u : ι → W.Raw}

lemma differenceAt_iff {y : W} : DifferenceAt a b y z g u ↔
    (a.rawMap g - b.rawMap g) y =
      (∑ i, (a.rawMap (z i) - b.rawMap (z i)) * u i) y := by
  simp [DifferenceAt]

lemma DifferenceAt.eventually {y : W} (h : DifferenceAt a b y z g u)
    (ha : a y = x) (hb : b y = x)
    (hz : ∀ i, X.RegAt x (z i)) (hg : X.RegAt x g) (hu : ∀ i, W.RegAt y (u i)) :
    ∀ᶠ y' in 𝓝 y, DifferenceAt a b y' z g u := by
  have reg {t} (ht : X.RegAt x t) : W.RegAt y (a.rawMap t - b.rawMap t) :=
    .sub (.map a y (ha.symm ▸ ht)) (.map b y (hb.symm ▸ ht))

  simp only [differenceAt_iff]
  refine (reg hg).eventuallyEq ?_ (differenceAt_iff.mp h)
  exact (W.regAtSubring y).sum_mem fun i _ ↦ (reg (hz i)).mul (hu i)

lemma DifferenceAt.raw_eq_sum (sq : IsPullback a b f f)
    {q : W.pt A} (ha : a.pt q = p) (hb : b.pt q = p)
    (h : DifferenceAt a b q.support z g u)
    (v : f.Tangent p) :
    v.raw g = ∑ i, v.raw (z i) * q.eval (u i) := by
  obtain ⟨w, hw⟩ := (bijective_prod_relD sq rfl sq.w.symm ha hb).2 (v, 0)
  obtain ⟨hwa, hwb⟩ := Prod.mk.inj hw
  have raw (t) : w.raw (a.rawMap t - b.rawMap t) = v.raw t := by
    rw [Tangent.raw_sub, ← relD_raw a (g := f) rfl ha,
      ← relD_raw b sq.w.symm hb, hwa, hwb, Tangent.zero_raw, sub_zero]
  rw [← raw, w.raw_congr (differenceAt_iff.mp h), Tangent.raw_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Tangent.raw_mul, map_sub, ← eval_pt, ← eval_pt, ha, hb, sub_self, zero_mul, zero_add,
      raw, mul_comm]

lemma DifferenceAt.eval_eq (sq : IsPullback a b f f)
    {q : W.pt A} (ha : a.pt q = p) (hb : b.pt q = p)
    (h : DifferenceAt a b q.support z g u)
    (c : f.Chart p.support (fun i ↦ z i p.support)) (i : ι) :
    q.eval (u i) = p.eval (f.derivRaw z i g) := by
  classical
  rw [← coordDir_raw, h.raw_eq_sum sq ha hb]
  simp [c.coordDir_raw_coord z]

lemma DifferenceAt.diag_eq (sq : IsPullback a b f f)
    (da : d ≫ a = 𝟙 X) (db : d ≫ b = 𝟙 X)
    (h : DifferenceAt a b (d x) z g u)
    (c : f.Chart x (fun i ↦ z i x)) (i : ι) :
    d.rawMap (u i) x = f.derivRaw z i g x := by
  simpa only [eval_pt, eval_ptOs] using
    DifferenceAt.eval_eq (z := z) (g := g) (u := u) sq
      (q := d.pt (X.ptOs x)) (p := X.ptOs x)
      (by rw [← pt_comp, da, pt_id]) (by rw [← pt_comp, db, pt_id])
      (by rwa [support_pt, support_ptOs]) (by rwa [support_ptOs]) i

end fintype

lemma Chart.regAt_derivRaw [Finite ι] (c : f.Chart x (fun i ↦ z i x))
    (hz : ∀ i, X.RegAt x (z i)) {g : X.Raw} (hg : X.RegAt x g) (i : ι) :
    X.RegAt x (f.derivRaw z i g) := by
  let := Fintype.ofFinite ι
  suffices ∀ {W : Scheme.{u}} {a b : W ⟶ X} {d : X ⟶ W}, IsPullback a b f f →
      d ≫ a = 𝟙 X → d ≫ b = 𝟙 X → X.RegAt x (f.derivRaw z i g) from
    this (.of_hasPullback f f) (pullback.diagonal_fst f) (pullback.diagonal_snd f)
  intro W a b d sq da db
  obtain ⟨u, hu, h⟩ := c.exists_difference z sq.w da db g
  refine ((hu i).map d x).congr ?_
  have ha : a (d x) = x := by rw [← comp_apply, da]; rfl
  have hb : b (d x) = x := by rw [← comp_apply, db]; rfl
  filter_upwards [c.eventually z hz, (d.continuous.tendsto x).eventually
    (h.eventually ha hb hz hg hu)] with y cy hy
  exact hy.diag_eq sq da db cy i

end AlgebraicGeometry.Scheme.Hom
