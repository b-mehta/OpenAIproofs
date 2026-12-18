module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.ProductFormula
import OAI.NumberTheory.Beal.Gauss.Limit
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import Mathlib.RingTheory.Algebraic.Integral
public import OAI.NumberTheory.Beal.Cone.PriceModel
public import OAI.NumberTheory.Beal.Gauss.Lift
public import OAI.NumberTheory.Beal.Gauss.System
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Defs
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Limit
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import OAI.NumberTheory.Transcendence.Tensor.Flat.Defs
public import OAI.NumberTheory.Transcendence.Tensor.Layout
public import OAI.NumberTheory.Transcendence.Tensor.Price
public import Mathlib.Topology.Algebra.Ring.Real
import OAI.NumberTheory.Beal.Gauss.Descent
import OAI.NumberTheory.Beal.Mean.Solve
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft
import OAI.NumberTheory.Transcendence.Arith.Place.Product
public import OAI.NumberTheory.Beal.Gauss.Core
public import OAI.NumberTheory.Beal.Gauss.PriceAt
public import OAI.NumberTheory.Beal.Mean.Basic
public import OAI.NumberTheory.Beal.Mean.Regular

section
-- merged from OAI.NumberTheory.Beal.Gauss.Box

/-!
## Compact box of prices

For a bounded range of temperatures, a compact space of good lifts can
accommodate all samples. This uses a small model in `Type`.
-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Filter Topology OAI.NumberTheory.ExtendedRiemannHypothesis Cone OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Tensor

variable {A B K X : Type} [Field A] [Field B] [Field K] [NumberField K]

public structure Box (H : ColdPrice A) (a : Arena A B) where
  Ω : Type
  [top : TopologicalSpace Ω]
  [compact : CompactSpace Ω]
  lab : Ω → PriceAt B
  good (s : Ω) : Good a (lab s)
  upper (s : Ω) {X : Type} [Finite X] (L : Layout Plane X)
      {T : X → A} (hT : ∀ x, IsIntegral ℤ (T x)) :
    (lab s).price.real L (a.emb ∘ T) ≤ H.real L T
  continuous_av (x : B) : Continuous (fun s => (lab s).av x)
  continuous_price {X : Type} [Finite X] (L : Layout Plane X) (T : X → B) :
    Continuous (fun s => (lab s).price.real L T)

attribute [instance] Box.top Box.compact

variable {H : ColdPrice A} {a : Arena A B} {i : K →+* A} {t : ℝ} {v : FinPlace K}

@[expose] public def Box.Covers (b : Box H a) (i : K →+* A) (v : FinPlace K) (t : ℝ) :=
  ∀ p : H.Sample i t v,
    ∃ s : b.Ω, (∀ x, (b.lab s).av (a.emb x) = p.av x) ∧
      ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → A),
        (b.lab s).price.real L (a.emb ∘ T) = p.price.real L T

private structure Valid (H : ColdPrice A) (a : Arena A B) (g : B → ℝ)
    (p : PriceAt B) : Prop where
  good : Good a p
  bdd (y : B) : p.av y ≤ g y
  upper {X : Type} [Finite X] (L : Layout Plane X)
    {T : X → A} (hT : ∀ x, IsIntegral ℤ (T x)) :
    p.price.real L (a.emb ∘ T) ≤ H.real L T

private theorem Valid.limit {I : Type} {g : B → ℝ} {p : I → PriceAt B}
    (u : Ultrafilter I) (h : ∀ i, Valid H a g (p i)) :
    ∃ q : PriceAt B, Valid H a g q ∧
      (∀ y, Tendsto (fun i => (p i).av y) u (𝓝 (q.av y))) ∧
      ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → B),
        Tendsto (fun i => (p i).price.real L T) u (𝓝 (q.price.real L T)) := by
  have m : Price.Model (u : Filter I) (fun _ => @id B) := by constructor <;> simp
  obtain ⟨v,Q,hv,hQ⟩ := price_limit m (fun y => ⟨_,Eventually.of_forall (fun i => (h i).bdd y)⟩)
    (fun i => (p i).price)
  have gen (r n) : v (a.var r n) = Real.exp (-r) :=
    tendsto_nhds_unique_of_eventuallyEq (hv _) tendsto_const_nhds
      (Eventually.of_forall (fun i => (h i).good.generic r n))
  let q : PriceAt B := ⟨v,Q,fun x hx => ⟨a.var (-Real.log x) 0,
    by rw [gen,neg_neg,Real.exp_log hx]⟩⟩
  obtain ⟨i₀,_⟩ := (u : Filter I).eventually_true.exists
  refine ⟨q, ⟨⟨(h i₀).good.inj,gen,?_⟩,fun y => le_of_tendsto' (hv _) (fun i => (h i).bdd y),?_⟩,
    hv,hQ.real m⟩
  · intro ν X _ _ w L s hs hL T D hD d hd
    exact le_of_tendsto_of_tendsto' ((hQ.real m L _).sub_const _)
      ((hQ.real m L _).add_const _) (fun i => (h i).good.lower w hs hL hD hd)
  · intro X _ L T hT
    exact le_of_tendsto' (hQ.real m L _) (fun i => (h i).upper _ hT)

private abbrev Code (B : Type) :=
  (B → ℝ) × ((n : ℕ) → Layout Plane (Fin n) → (Fin n → B) → ℝ)

private def code (p : PriceAt B) : Code B :=
  (p.av, fun _ => p.price.real)

private def rd [Finite X] (L : Layout Plane X) (T : X → B) (c : Code B) :=
  c.2 _ (L.comap (Finite.equivFin X).symm) (T ∘ (Finite.equivFin X).symm)

private theorem rd_code [Finite X] (L : Layout Plane X) (T : X → B) (p : PriceAt B) :
    rd L T (code p) = p.price.real L T :=
  p.price.real_comap _ _ _

private theorem existsValidBox (H : ColdPrice A) (a : Arena A B) (g : B → ℝ) :
    ∃ b : Box H a, ∀ p, Valid H a g p → ∃ s : b.Ω, code (b.lab s) = code p := by
  let S := code '' {p | Valid H a g p}
  choose lab h he using fun c : S => c.property
  have cpt : CompactSpace S := by
    constructor
    rw [isCompact_iff_ultrafilter_le_nhds]
    intro u _
    obtain ⟨q,hq,hav,hpr⟩ := Valid.limit u h
    refine ⟨⟨code q, ⟨q,hq,rfl⟩⟩,trivial,?_⟩
    rw [nhds_subtype, ← map_le_iff_le_comap]
    refine Tendsto.congr he ?_
    apply Tendsto.prodMk_nhds
    · exact tendsto_pi_nhds.mpr hav
    · exact tendsto_pi_nhds.mpr fun _ => tendsto_pi_nhds.mpr fun L =>
        tendsto_pi_nhds.mpr (hpr L)
  have ccode : Continuous (fun s => code (lab s)) := by simp_rw [he]; fun_prop
  refine ⟨⟨S,lab, fun s => (h s).good, fun s => Valid.upper (h s),
    fun y => (continuous_apply y).comp ccode.fst, ?_⟩, ?_⟩
  · intro X _ L T
    simp_rw [← rd_code]
    exact (show Continuous (rd L T) by unfold rd; fun_prop).comp ccode
  · intro p hp
    exact ⟨⟨code p,⟨p,hp,rfl⟩⟩, he _⟩

private theorem sample_dense [IsAlgClosed A]
    (ht : 0 < t) (p : H.Sample i t v) :
    DenseRange (fun x : Aˣ => Real.log (p.av x)) := by
  obtain ⟨y,hy⟩ := v.place.isNontrivial.exists_abv_gt_one
  let a := i y
  have ha : 1 < p.av a := by rw [p.av_map]; exact Real.one_lt_rpow hy ht
  let b := Real.log (p.av a)
  have sur : Function.Surjective (· * b) :=
    fun x => ⟨_,div_mul_cancel₀ x (Real.log_pos ha).ne'⟩
  apply (sur.denseRange.comp Rat.denseRange_cast
    (continuous_id'.mul continuous_const)).mono
  rintro _ ⟨q,rfl⟩
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq a q.den_pos
  have nz : z ≠ 0 := by
    rintro rfl
    rw [← hz, zero_pow q.den_ne_zero, map_zero] at ha
    exact not_lt_of_ge zero_le_one ha
  refine ⟨Units.mk0 (z ^ q.num) (zpow_ne_zero _ nz), ?_⟩
  change Real.log (p.av (z ^ q.num)) = (q : ℝ) * Real.log (p.av a)
  rw [← hz,map_pow,Real.log_pow,map_zpow₀,Real.log_zpow,Rat.cast_def]
  have : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  field_simp

variable [CharZero A] [Algebra.IsAlgebraic ℚ A]

public theorem denominator (x : A) : ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ ((d : A) * x) := by
  simpa only [zsmul_eq_mul] using
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ A).mpr
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x)).exists_integral_multiple

private theorem sample_bdd (H : ColdPrice A) (i : K →+* A) (v : FinPlace K)
    (d : ℝ) (x : A) : ∃ c : ℝ, ∀ t, 0 < t → t ≤ d → ∀ p : H.Sample i t v, p.av x ≤ c := by
  obtain ⟨z,hz,h⟩ := denominator x
  have hpos := v.abv.pos (show (z : K) ≠ 0 by exact_mod_cast hz)
  obtain ⟨c,hc⟩ := (isCompact_Icc (a := (0:ℝ)) (b := d)).bddAbove_image
    (f := fun t => (v.abv z ^ t)⁻¹) (by
      simp_rw [Real.rpow_def_of_pos hpos, ← Real.exp_neg]
      fun_prop)
  refine ⟨c,fun t ht htd p => le_trans ?_ (hc ⟨t,⟨ht.le,htd⟩,rfl⟩)⟩
  have hb := abv_le_one_of_isIntegral p.price.ultra h
  rw [map_mul, ← map_intCast i z, p.av_map] at hb
  dsimp only
  rw [← one_div]
  exact (le_div_iff₀' (Real.rpow_pos_of_pos hpos _)).mpr hb

public theorem exists_box [IsAlgClosed A]
    (he : Extending a) (H : ColdPrice A) (i : K →+* A) (v : FinPlace K) (d : ℝ) :
    ∃ b : Box H a, ∀ t, 0 < t → t ≤ d → b.Covers i v t := by
  choose f hf using sample_bdd H i v d
  obtain ⟨g,hg⟩ := he f
  obtain ⟨b,hb⟩ := existsValidBox H a g
  refine ⟨b,fun t ht htd p => ?_⟩
  obtain ⟨q,hgood,hbdd,hav,hpr⟩ :=
    hg _ p.price (fun x => hf x t ht htd p) (sample_dense ht p)
  have hq : Valid H a g q := by
    refine ⟨hgood,hbdd,?_⟩
    intro X _ L T hT
    rw [hpr]
    rcases eq_or_ne T 0 with rfl | hn
    · simp
    rw [← WithBot.coe_le_coe, ← p.price.val_eq_real _ hn, ← H.val_eq_real _ hn]
    exact p.upper L (fun x => abv_le_one_of_isIntegral p.price.ultra (hT x))
  obtain ⟨s,hs⟩ := hb q hq
  refine ⟨s,fun x => (congrArg (fun c => c.1 (a.emb x)) hs).trans (hav x),?_⟩
  intro X _ L T
  rw [← rd_code,hs,rd_code,hpr]

end OAI.NumberTheory.Beal.Gauss
end

end

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Tensor Filter Topology
open scoped BigOperators

variable {A B K : Type} [Field A] [Field B] [Field K] [NumberField K]
  {H : ColdPrice A} {a : Arena A B} {i : K →+* A}

private structure Test (i : K →+* A) where
  X : Type
  [fin : Fintype X]
  L : Layout Plane X
  T : X → A
  ne : T ≠ 0
  int : ∀ x, IsIntegral ℤ (T x)
  M : (K →+* ℂ) → ℝ
  arch : Arch i T M

attribute [instance] Test.fin

private def unitTest (i : K →+* A) : Test i :=
  ⟨Unit, Layout.atom 0 _, fun _ => 1, fun h => one_ne_zero (congrFun h ()),
    fun _ => isIntegral_one, fun _ => 0, fun _ => by simp⟩

private def Test.prod (r q : Test i) : Test i :=
  ⟨_, r.L.prod q.L, tmul r.T q.T, tmul_ne_zero r.ne q.ne, fun _ => (r.int _).mul (q.int _),
    r.M + q.M, fun σ => by
      simp only [tmul,map_mul,norm_mul,Fintype.sum_prod_type, ← Finset.mul_sum,
        ← Finset.sum_mul,Pi.add_apply,Real.exp_add]
      exact mul_le_mul (r.arch _) (q.arch _) (by positivity) (Real.exp_pos _).le⟩

namespace Box

section
omit [NumberField K]

private def loss (b : Box H a) (r : Test i) (s : b.Ω) : ℝ :=
  H.real r.L r.T - (b.lab s).price.real r.L (a.emb ∘ r.T)

private theorem nonneg (b : Box H a) (r : Test i) (s : b.Ω) : 0 ≤ b.loss r s :=
  sub_nonneg.mpr (b.upper s r.L r.int)

private theorem continuous_loss (b : Box H a) (r : Test i) : Continuous (b.loss r) :=
  continuous_const.sub (b.continuous_price _ _)

private theorem loss_prod (b : Box H a) (r q : Test i) (s : b.Ω) :
    b.loss (r.prod q) s = b.loss r s + b.loss q s := by
  have ne (r : Test i) : a.emb ∘ r.T ≠ 0 := by simpa [funext_iff] using r.ne
  simp only [loss, Test.prod]
  rw [show a.emb ∘ tmul r.T q.T = tmul (a.emb ∘ r.T) (a.emb ∘ q.T)
      from funext fun _ => map_mul _ _ _,
    H.real_tmul _ _ r.ne q.ne, (b.lab s).price.real_tmul _ _ (ne r) (ne q)]
  ring

end

private def Base (b : Box H a) (i : K →+* A) (v : FinPlace K) (t : ℝ) :=
  ∀ (s : b.Ω) (x : K), (b.lab s).av (a.emb (i x)) = v.abv x ^ t

private theorem slice {b : Box H a} {v t} (h : b.Covers i v t) :
    ∃ b' : Box H a, b'.Covers i v t ∧ b'.Base i v t := by
  let S := {s : b.Ω | ∀ x, (b.lab s).av (a.emb (i x)) = v.abv x ^ t}
  have : CompactSpace S := by
    apply isCompact_iff_compactSpace.mp
    apply IsClosed.isCompact
    unfold S
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq (b.continuous_av _) continuous_const
  refine ⟨⟨S,b.lab ∘ Subtype.val, fun s => b.good _, fun s => b.upper _,
    fun _ => (b.continuous_av _).comp continuous_subtype_val,
    fun _ _ => (b.continuous_price _ _).comp continuous_subtype_val⟩, ?_, fun s => s.property⟩
  intro p
  obtain ⟨s,ha,hq⟩ := h p
  exact ⟨⟨s,fun x => (ha (i x)).trans (p.av_map x)⟩,ha,hq⟩

end Box

private def charge (t : ℝ) (b : FinPlace K → Box H a) (r : Test i)
    (V : Finset (FinPlace K)) (s : ∀ v, (b v).Ω) :=
  t * (𝔼 σ, r.M σ) - ∑ v ∈ V, v.place.weight * (b v).loss r (s v)

private theorem charge_mono (t : ℝ) (b : FinPlace K → Box H a) (r : Test i)
    {V W : Finset (FinPlace K)} (h : V ⊆ W) (s : ∀ v, (b v).Ω) :
    charge t b r W s ≤ charge t b r V s :=
  sub_le_sub le_rfl (Finset.sum_le_sum_of_subset_of_nonneg h
    fun v _ _ => mul_nonneg v.place.weight_pos.le ((b v).nonneg _ _))

private theorem charge_prod (t : ℝ) (b : FinPlace K → Box H a) (r q : Test i)
    (V : Finset (FinPlace K)) (s : ∀ v, (b v).Ω) :
    charge t b (r.prod q) V s = charge t b r V s + charge t b q V s := by
  simp only [charge, Box.loss_prod, show (r.prod q).M = r.M + q.M from rfl,
    Pi.add_apply, Finset.expect_add_distrib, mul_add, Finset.sum_add_distrib]
  ring

variable [CharZero A] [Algebra.IsAlgebraic ℚ A]

private theorem charge_witness (pf : H.ProductFormula)
    {t} (ht : 0 < t) (b : FinPlace K → Box H a) (hb : ∀ v, (b v).Covers i v t)
    (r : Test i) (V : Finset (FinPlace K)) :
    ∃ s, 0 ≤ charge t b r V s := by
  obtain ⟨p,h⟩ := descend pf i r.L r.ne r.int r.arch V ht
  choose s _ hs using fun v => hb v (p v)
  exact ⟨s,sub_nonneg.mpr (by simpa only [Box.loss, hs])⟩

private def PFMean (i : K →+* A) (t : ℝ) (b : FinPlace K → Box H a)
    (M : ∀ v, Mean (b v).Ω) : Prop :=
  ∀ (r : Test i) (V : Finset (FinPlace K)),
    ∑ v ∈ V, v.place.weight * M v ((b v).loss r) ≤ t * 𝔼 σ, r.M σ

private theorem pf_mean (pf : H.ProductFormula)
    {t} (ht : 0 < t) (b : FinPlace K → Box H a) (hb : ∀ v, (b v).Covers i v t) :
    ∃ M : ∀ v, Mean (b v).Ω, (∀ v, (M v).Regular) ∧ PFMean i t b M := by
  classical
  let S := {f | ∃ (r : Test i) (V : Finset (FinPlace K)), f = charge t b r V}
  have hz : 0 ∈ S := ⟨unitTest i,∅,funext fun s => by simp [charge,unitTest]⟩
  have ha : ∀ f ∈ S, ∀ g ∈ S, ∃ h ∈ S, ∀ s, h s ≤ f s + g s := by
    rintro _ ⟨r,V,rfl⟩ _ ⟨q,W,rfl⟩
    exact ⟨_,⟨r.prod q,V ∪ W,rfl⟩,fun s => (charge_prod ..).le.trans
      (add_le_add (charge_mono _ _ _ Finset.subset_union_left _)
        (charge_mono _ _ _ Finset.subset_union_right _))⟩
  have hw : ∀ f ∈ S, ∀ ε : ℝ, 0 < ε → ∃ s, 0 ≤ f s + ε := by
    rintro _ ⟨r,V,rfl⟩ ε hε
    exact (charge_witness pf ht b hb r V).imp fun _ h => add_nonneg h hε.le
  have hc : ∀ f ∈ S, Mean.Bdd f := by
    rintro _ ⟨r,V,rfl⟩
    exact Mean.bdd_of_continuous (continuous_const.sub
      (continuous_finsetSum _ (fun v _ => continuous_const.mul
        (((b v).continuous_loss _).comp (continuous_apply _)))))
  obtain ⟨n,hn⟩ := Mean.solve S hz ha hw hc
  choose M hr eq using fun v => (n.map (fun s => s v)).exists_regular
  refine ⟨M,hr,fun r V => ?_⟩
  have h := hn _ ⟨r,V,rfl⟩
  unfold charge at h
  rw [n.sub, n.const, n.sum V (fun v s => v.place.weight * (b v).loss r (s v)),
    sub_nonneg] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_)) h
  rw [eq v _ ((b v).continuous_loss _), n.mul]
  rfl

variable [IsAlgClosed A]

private theorem thermal (pf : H.ProductFormula) (he : Extending a)
    (i : K →+* A) (t : ℝ) :
    ∃ b : FinPlace K → Box H a, ∃ M : ∀ v, Mean (b v).Ω, (∀ v, (M v).Regular) ∧
      (0 < t → (∀ v, (b v).Base i v t) ∧ PFMean i t b M) := by
  obtain ⟨u,hu,eq⟩ : ∃ u : ℝ, 0 < u ∧ (0 < t → t = u) := by
    by_cases h : 0 < t
    · exact ⟨t,h,fun _ => rfl⟩
    exact ⟨1,zero_lt_one,fun ht => (h ht).elim⟩
  choose b₀ hb₀ using fun v => exists_box he H i v u
  choose b hb base using fun v => Box.slice (hb₀ v u hu le_rfl)
  obtain ⟨M,hr,hm⟩ := pf_mean pf hu b hb
  exact ⟨b,M,hr,fun ht => by rw [eq ht]; exact ⟨base,hm⟩⟩

private def Exact (H : ColdPrice A) (a : Arena A B) (p : PriceAt B) :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → A},
    (∀ x, IsIntegral ℤ (T x)) → p.price.real L (a.emb ∘ T) = H.real L T

private theorem cold (pf : H.ProductFormula) (he : Extending a) (i : K →+* A) :
    ∃ p : PriceAt B, Good a p ∧ Exact H a p := by
  obtain ⟨v⟩ : Nonempty (FinPlace K) := by
    obtain ⟨(_ | v),h⟩ := Place.base_surjective (K := K) (some ⟨2,Nat.prime_two⟩)
    · cases h
    exact ⟨v⟩
  choose b hb using fun v => exists_box he H i v 1
  let S (r : Test i) := {s | (b v).loss r s ≤ 0}
  have dir : Directed (· ⊇ ·) S := by
    intro r q
    have h (s) (hs : s ∈ S (r.prod q)) : s ∈ S r ∧ s ∈ S q := by
      simp only [S,Set.mem_ofPred_eq,Box.loss_prod] at hs ⊢
      constructor <;> linarith only [hs,(b v).nonneg r s,(b v).nonneg q s]
    exact ⟨r.prod q,fun s hs => (h s hs).1,fun s hs => (h s hs).2⟩
  have ne (r) : (S r).Nonempty := by
    have small {t : ℝ} (ht : 0 < t) (hle : t ≤ 1) :
        ∃ s, v.place.weight * (b v).loss r s ≤ t * 𝔼 σ, r.M σ := by
      obtain ⟨s,hs⟩ := charge_witness pf ht b (fun u => hb u _ ht hle) r {v}
      exact ⟨s v, by simpa [charge] using hs⟩
    have : Nonempty (b v).Ω := (small zero_lt_one le_rfl).nonempty
    obtain ⟨s,-,hs⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      ((b v).continuous_loss r).continuousOn
    refine ⟨s, nonpos_of_mul_nonpos_right ?_ v.place.weight_pos⟩
    have lim : Tendsto (fun t : ℝ => t * 𝔼 σ, r.M σ) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_id'.mpr (show (𝓝[>] (0:ℝ)) ≤ _ from nhdsWithin_le_nhds)).mul_const (𝔼 σ, r.M σ)
    apply ge_of_tendsto lim
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    obtain ⟨x,hx⟩ := small ht.1 ht.2
    exact (mul_le_mul_of_nonneg_left (hs (Set.mem_univ x)) v.place.weight_pos.le).trans hx
  have cl (r) : IsClosed (S r) := isClosed_le ((b v).continuous_loss _) continuous_const
  let : Nonempty (Test i) := ⟨unitTest i⟩
  obtain ⟨s,hs⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S dir ne (fun r => (cl r).isCompact) cl
  refine ⟨_,(b v).good s, ?_⟩
  intro X _ L T hi
  rcases eq_or_ne T 0 with rfl | hn
  · rw [show a.emb ∘ (0 : X → A) = 0 from funext (fun _ => map_zero _)]
    simp
  let := Fintype.ofFinite X
  obtain ⟨M,h⟩ := exists_arch i T
  exact le_antisymm ((b v).upper _ _ hi)
    (sub_nonpos.mp (Set.mem_iInter.mp hs ⟨X,L,T,hn,hi,M,h⟩))

omit [IsAlgClosed A] in
private theorem Exact.av {p : PriceAt B} (eq : Exact H a p) (x : A) :
    p.av (a.emb x) = trivAV A x := by
  have one (x : A) (hn : x ≠ 0) (hi : IsIntegral ℤ x) : p.av (a.emb x) = 1 := by
    let L : Layout Plane Unit := .atom 0 _
    have he : logBot (p.av (a.emb x)) = logBot (trivAV A x) := by
      rw [← p.price.val_const L, ← H.val_const L, p.price.val_eq_real _
          (fun e => ((map_ne_zero a.emb).mpr hn) (congrFun e ())),
          H.val_eq_real _ (fun e => hn (congrFun e ()))]
      exact congrArg _ (eq L (fun _ => hi))
    simpa [expBot_logBot (p.av.nonneg _), trivAV_eq_one hn] using congrArg expBot he
  rcases eq_or_ne x 0 with rfl | hn
  · simp
  obtain ⟨d,hd,hi⟩ := denominator x
  have nd : (d : A) ≠ 0 := by exact_mod_cast hd
  have e := one _ (mul_ne_zero nd hn) hi
  rw [map_mul,map_mul,one d nd (isIntegral_intCast _),one_mul] at e
  exact e.trans (trivAV_eq_one hn).symm

public theorem core_of_prices [CharZero B] (pf : H.ProductFormula) (he : Extending a) (i : K →+* A) :
    ∃ S : System i, Core S := by
  obtain ⟨p,hp,eq⟩ := cold pf he i
  choose b M hr hm using thermal pf he i
  let S : System i := {
    B := B
    arena := a
    cold := p
    Ω := fun v t => (b t v).Ω
    lab := fun {v t} => (b t v).lab
    mean := fun v t => M t v
    cold_emb := eq.av
    av_base := fun ht => (hm _ ht).1 _
    generic_cold := hp.generic
    generic_lab := fun {v t} s => ((b t v).good s).generic
  }
  refine ⟨S,hp,fun {v t} => (b t v).good, ?_, ?_, ?_, ?_⟩
  · intro v t s X _ L T hT
    exact ((b t v).upper s L hT).trans (eq L hT).ge
  · intro X _ L T hT g hg
    change (p.scale hg).price.real L (a.emb ∘ T) = p.price.real _ _
    rw [PriceAt.scale_real, eq _ hT, eq _ hT]
    rcases eq_or_ne T 0 with rfl | hn
    · simp
    have h := H.hom L T hg
    rw [H.val_eq_real _ hn,H.val_eq_real _ hn, scaleBot_coe,WithBot.coe_eq_coe] at h
    rw [h, inv_mul_cancel_left₀ hg.ne']
  · intro v t
    exact ⟨(b t v).top, (b t v).compact, hr t v, (b t v).continuous_price⟩
  · intro X _ L T hn hi m h V t ht
    change ∑ v ∈ V, v.place.weight * M t v (fun s =>
        p.price.real L (a.emb ∘ T) - ((b t v).lab s).price.real L (a.emb ∘ T)) ≤ _
    rw [eq _ hi]
    exact (hm _ ht).2 ⟨X,L,T,hn,hi,m,h⟩ V

end OAI.NumberTheory.Beal.Gauss
