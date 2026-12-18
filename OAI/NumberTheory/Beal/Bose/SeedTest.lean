module

public import OAI.NumberTheory.Beal.LocalModel
public import OAI.NumberTheory.Beal.Bose.SeedBasic
public import OAI.NumberTheory.Beal.Cone.PriceModel
public import OAI.NumberTheory.Beal.Bose.RadialBounds
import OAI.NumberTheory.Beal.Bose.Newton
public import OAI.NumberTheory.Beal.Asymptotic
public import OAI.NumberTheory.Beal.Bose.Cost
public import OAI.NumberTheory.Beal.Bose.Query
public import OAI.NumberTheory.Beal.Cone.AtSite
public import OAI.NumberTheory.Beal.Cone.Costs
public import OAI.NumberTheory.Beal.Cone.Environment
public import OAI.NumberTheory.Beal.Cone.Geometry
public import OAI.NumberTheory.Beal.Cone.Price
public import OAI.NumberTheory.Beal.Cone.Sector
public import OAI.NumberTheory.Beal.Degree.Power
public import OAI.NumberTheory.Beal.ProbeCalculus.Definitions
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws
public import OAI.NumberTheory.Beal.ProbeCalculus.Series
public import OAI.NumberTheory.Beal.ProbeCalculus.TensorAction
public import OAI.NumberTheory.Transcendence.Tensor.Price
public import OAI.NumberTheory.Beal.Profile.Shape
public import OAI.NumberTheory.Beal.Bose

section
-- merged from OAI.NumberTheory.Beal.Bose.ResidueLabels

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel
open Filter Polynomial

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable (L : LocalModel B p)

section split

open Finset
variable {D : Type} [Fintype D] {x : D → B} {P : Polynomial B}

private structure Good (P : Polynomial B) (x : D → B) : Prop where
  monic : P.Monic
  deg : P.natDegree = Fintype.card D
  inj : Function.Injective x
  root : ∀ i, P.eval (x i) = 0
  mem : ∀ i, x i ∈ L.O
  der : ∀ i, L.av ((derivative P).eval (x i)) = 1

namespace Good
variable {L} (h : Good L P x)
include h

private theorem split : P = ∏ i, (X - C (x i)) := by
  refine eq_of_monic_of_dvd_of_natDegree_le
    (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _) h.monic
    (prod_dvd_of_coprime (Pairwise.set_pairwise (pairwise_coprime_X_sub_C h.inj) _)
      (fun i _ => dvd_iff_isRoot.mpr (h.root i))) ?_
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _), h.deg]
  simp

private theorem sep : Pairwise fun i j => L.av (x i - x j) = 1 := by
  intro i j hij
  classical
  have e := h.der i
  rw [h.split, ← mul_prod_erase univ _ (mem_univ i), derivative_mul] at e
  have e' : ∏ k ∈ univ.erase i, L.av (x i - x k) = 1 := by
    simpa [eval_prod] using e
  have le (k : D) : L.av (x i - x k) ≤ 1 :=
    L.av_le_one (L.O.sub_mem (h.mem i) (h.mem k))
  refine le_antisymm (le j) ?_
  rw [← e', ← mul_prod_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]
  exact mul_le_of_le_one_right (L.av.nonneg _) (prod_le_one₀ (fun _ _ => L.av.nonneg _)
    (fun _ _ => le _))

private theorem close {z : B} (hz : L.av (P.eval z) < 1) :
    ∃ i, L.av (z - x i) = L.av (P.eval z) := by
  classical
  have eq : L.av (P.eval z) = ∏ i, L.av (z - x i) := by rw [h.split]; simp [eval_prod]
  rw [eq] at hz ⊢
  obtain ⟨i, hi⟩ : ∃ i, L.av (z - x i) < 1 := by
    by_contra! hn
    exact hz.not_ge (one_le_prod₀ (fun i _ => hn i))
  use i
  rw [prod_eq_single i]
  · intro j _ hji
    rw [← sub_add_sub_cancel z (x i) (x j),
      L.ultra.add_eq_right_of_lt (AbsoluteValue.map_neg _) (by rwa [h.sep hji.symm]), h.sep hji.symm]
  · simp

end Good
end split

section Teich

open Seed
variable {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
variable (emb : A →+* B) (n : ℕ)

omit [CharZero B] in
private theorem teich_integral' (i : Fin (q p n)) :
    IsIntegral ℤ (emb (teich A i)) :=
  (teich_integral A i).map emb.toIntAlgHom

omit [CharZero B] in
private theorem teich_pow' (i : Fin (q p n)) :
    emb (teich A i) ^ q p n = emb (teich A i) := by
  rw [← map_pow, teich_pow]

private theorem teich_good :
    Good L (X ^ q p n - X) (fun i : Fin (q p n) => emb (teich A i)) where
  monic := (monic_X_pow _).sub_of_left (by simpa using one_lt_q p n)
  deg := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using one_lt_q p n)]
    simp
  inj := emb.injective.comp (teich_injective A)
  root i := by simp [teich_pow']
  mem i := L.mem_O_of_isIntegral (teich_integral' emb n i)
  der i := by
    have hq : L.av (q p n : B) < 1 := by
      rw [q, Nat.cast_pow, map_pow]
      exact pow_lt_one₀ (L.av.nonneg _) L.av_p_lt (Nat.succ_ne_zero _)
    have h := L.av_le_one (L.O.pow_mem
      (L.mem_O_of_isIntegral (teich_integral' emb n i)) (q p n - 1))
    rw [map_sub, derivative_X_pow, derivative_X, eval_sub, eval_one, eval_mul, eval_pow, eval_X,
      eval_C, sub_eq_add_neg, L.ultra.add_eq_right_of_lt (AbsoluteValue.map_neg _)]
    · simp
    · rw [map_mul, L.av.map_neg, map_one]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (L.av.nonneg _) h) hq

public theorem teich_mem (i : Fin (q p n)) : emb (teich A i) ∈ L.O :=
  (L.teich_good emb n).mem i

public theorem teich_sep :
    Pairwise fun i j : Fin (q p n) => L.av (emb (teich A i) - emb (teich A j)) = 1 :=
  (L.teich_good emb n).sep

private theorem teich_add_aux (i j : Fin (q p n)) :
    let z := emb (teich A i) + emb (teich A j)
    L.av (eval z (X ^ q p n - X)) ≤ L.av p.val := by
  let x : L.O := ⟨_, L.teich_mem emb n i⟩
  let y : L.O := ⟨_, L.teich_mem emb n j⟩
  have hx : x ^ q p n = x := Subtype.ext (teich_pow' emb n i)
  have hy : y ^ q p n = y := Subtype.ext (teich_pow' emb n j)
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq p.property x y (n+1)
  have h : (x + y) ^ q p n - (x + y) = p.val * (x * y * r) := by
    unfold q at *
    rw [hr, hx, hy]; ring
  dsimp only
  rw [eval_sub, eval_pow, eval_X]
  change L.av ((((x + y) ^ q p n - (x + y)) : L.O) : B) ≤ _
  rw [h, Subring.coe_mul, Subring.coe_natCast, map_mul]
  exact mul_le_of_le_one_right (L.av.nonneg _) (L.av_le_one (x*y*r).property)

public theorem teich_add (i j : Fin (q p n)) :
    ∃ k : Fin (q p n), ∃ y ∈ L.O,
      emb (teich A i) + emb (teich A j) = emb (teich A k) + p.val * y := by
  let c (i : Fin (q p n)) := emb (teich A i)
  obtain ⟨k, hk⟩ := (L.teich_good emb n).close
    (lt_of_le_of_lt (L.teich_add_aux emb n i j) L.av_p_lt)
  have hv : L.av (c i + c j - c k) ≤ L.av p.val :=
    hk.trans_le (L.teich_add_aux emb n i j)
  have ha (i : Fin (q p n)) : IsAlgebraic ℚ (c i) :=
    (teich_integral' emb n i).tower_top.isAlgebraic
  refine ⟨k, (c i + c j - c k) / p.val, L.mem_O_of_alg ?_ ?_, ?_⟩
  · rw [map_div₀]
    exact (div_le_one L.av_p_pos).mpr hv
  · rw [div_eq_mul_inv]
    exact (((ha i).add (ha j)).sub (ha k)).mul
      (isIntegral_natCast (R := ℚ) _).isAlgebraic.inv
  · rw [mul_div_cancel₀ _ (L.av.pos_iff.mp L.av_p_pos)]
    exact (add_sub_cancel (c k) _).symm

end Teich

/-- Residue-separated roots for the power-root branching argument. -/
public theorem branches {m : ℕ} (hm : 0 < m) (h : L.av m = 1) :
    ∃ x : Fin m → B, (∀ i, x i ∈ L.O) ∧ (∀ i, x i ^ m = 1) ∧
      Pairwise (fun i j => L.av (x i - x j) = 1) := by
  obtain ⟨emb⟩ := L.hasQbar
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) m
  let x (i : Fin m) := emb (ζ ^ i.val)
  have hx (i : Fin m) : x i ^ m = 1 := by
    rw [← map_pow, pow_right_comm, hζ.pow_eq_one, one_pow, map_one]
  have hx' (i : Fin m) : L.av (x i) = 1 := by
    apply (pow_left_inj₀ (L.av.nonneg _) zero_le_one hm.ne').mp
    rw [← map_pow, hx, map_one, one_pow]
  have g : Good L (X ^ m - C 1) x := {
    monic := monic_X_pow_sub_C _ hm.ne'
    deg := by rw [natDegree_X_pow_sub_C, Fintype.card_fin]
    inj := fun i j e => Fin.ext (hζ.pow_inj i.isLt j.isLt (emb.injective e))
    root := fun i => by simp [hx]
    mem := fun i => L.mem_O_of_isIntegral <| IsIntegral.of_pow hm (by rw [hx]; exact isIntegral_one)
    der := fun i => by simp [derivative_X_pow, h, hx']
  }
  exact ⟨x, g.mem, hx, g.sep⟩

public section

variable {m : ℕ}

/-- A test domain for capacity from a finite group. It decomposes as a list
of labels plus a small-noise coordinate. -/
structure Extn (R : Type) [AddCommGroup R] (m : ℕ) where
  X : Type
  [group : AddCommGroup X]
  [finite : Finite X]
  f : X →+ R
  Y : Type
  [finiteY : Finite Y]
  [nonemptyY : Nonempty Y]
  equiv : Fin m × Y ≃ X
  noise : Y → R

attribute [instance] Extn.group Extn.finite Extn.finiteY Extn.nonemptyY

instance (R : Type) [AddCommGroup R] [NeZero m] : Nonempty (Extn R m) :=
  ⟨{ X := Fin m
     f := 0
     Y := Unit
     equiv := Equiv.prodPUnit _
     noise := fun _ => 0 }⟩

private theorem extn_aux {i : ι B} {c : Fin m → L.R i}
    {Z : AddSubgroup (L.R i)} (hz : ∃ j, c j = 0)
    (hadd : ∀ x y, ∃ z, c x + c y - c z ∈ Z)
    (hinj : Pairwise (fun x y => c x - c y ∉ Z))
    (g : Z → L.R i) (hg : ∀ z, p.val * g z = z) :
    ∃ e : Extn (L.R i) m, (∀ j, c j ∈ Set.range e.f) ∧
      ∀ j y, e.f (e.equiv (j, y)) = c j + p.val * e.noise y := by
  let r : Fin m × Z → L.R i := fun p => c p.1 + p.2
  have hr : Function.Injective r := by
    rintro ⟨x,a⟩ ⟨y,b⟩ h
    change c x + a = c y + b at h
    have : x = y := by
      by_contra ne
      apply hinj ne
      rw [show c x - c y = b.val - a.val by rw [← add_sub_cancel_right (c x) a.val, h]; abel]
      exact Z.sub_mem b.property a.property
    subst y
    exact Prod.ext rfl (Subtype.ext (add_left_cancel h))
  let H : AddSubmonoid (L.R i) := {
    carrier := Set.range r
    zero_mem' := by obtain ⟨j,h⟩ := hz; exact ⟨(j,0), by simp [r,h]⟩
    add_mem' := by
      rintro _ _ ⟨⟨x,a⟩,rfl⟩ ⟨⟨y,b⟩,rfl⟩
      obtain ⟨z,h⟩ := hadd x y
      exact ⟨(z,(⟨_,h⟩ : Z) + a + b), by simp [r]; abel⟩
  }
  let G : AddSubgroup (L.R i) := {
    H with
    neg_mem' := by
      intro a ha
      obtain ⟨b,hb⟩ := Finite.surjective_of_injective
        (add_right_injective (⟨a,ha⟩ : H)) 0
      have e : a + (b : L.R i) = 0 := congrArg Subtype.val hb
      rw [neg_eq_of_add_eq_zero_right e]
      exact b.property
  }
  refine ⟨{ X := G, f := G.subtype, Y := Z, equiv := Equiv.ofInjective r hr, noise := g }, ?_,
    fun j y => (congrArg (c j + ·) (hg y)).symm⟩
  intro j
  exact ⟨⟨c j, ⟨(j,0), by simp [r]⟩⟩, rfl⟩

/-- Distinct residues in the stage subring remain distinct modulo p times the lab. -/
theorem not_red_sub_mem_p {i : ι B} {x y} (hx : x ∈ L.S i) (hy : y ∈ L.S i)
    (h : L.av (x - y) = 1) :
    L.red i x - L.red i y ∉ (AddMonoidHom.mulLeft (p.val : L.R i)).range := by
  rintro ⟨z,hz⟩
  have hmul := L.red_mul (natCast_mem (L.S i) p.val) (L.lift_mem z)
  rw [red_natCast, red_lift] at hmul
  have eq := (L.red_eq_iff ((L.S i).sub_mem hx hy)
    ((L.S i).mul_mem (natCast_mem (L.S i) p.val) (L.lift_mem z))).mp
      (by rw [L.red_sub hx hy, hmul]; exact hz.symm)
  have lt : L.av (-(p.val * L.lift i z)) < L.av (x-y) := by
    rw [L.av.map_neg, map_mul, h]
    exact (mul_le_of_le_one_right (L.av.nonneg _) (L.lift_av z)).trans_lt L.av_p_lt
  rw [sub_eq_add_neg _ (p.val * L.lift i z), L.ultra.add_eq_left_of_lt (AbsoluteValue.map_neg _) lt, h] at eq
  exact (L.threshold_lt i).not_ge eq

theorem sep_lift_red {i : ι B} {x y} (hx : x ∈ L.S i) (hy : y ∈ L.S i)
    (h : L.av (x - y) = 1) :
    L.av (L.lift i (L.red i x) - L.lift i (L.red i y)) = 1 := by
  let a := L.lift i (L.red i x)
  let b := L.lift i (L.red i y)
  change L.av (a-b) = 1
  have lt : L.av ((a-x) - (b-y)) < L.av (x-y) := by
    rw [h, sub_eq_add_neg (a-x)]
    exact (L.ultra _ _).trans_lt (by
      rw [L.av.map_neg]
      exact lt_of_le_of_lt (max_le (L.lift_red_sub hx) (L.lift_red_sub hy)) (L.threshold_lt i))
  rw [show a-b = x-y + ((a-x) - (b-y)) by ring, L.ultra.add_eq_left_of_lt (AbsoluteValue.map_neg _) lt, h]

private theorem choose_eventually {α : Type*} {u : Filter α} {X : α → Type*}
    [∀ i, Nonempty (X i)] {P : ∀ i, X i → Prop} (h : ∀ᶠ i in u, ∃ x, P i x) :
    ∃ x : ∀ i, X i, ∀ᶠ i in u, P i (x i) :=
  ⟨fun i => Classical.epsilon (P i), h.mono fun _ => Classical.epsilon_spec⟩

open Seed

/-- Extend Teichmüller labels by a small noise coordinate. -/
theorem teich_extn {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
    (emb : A →+* B) (n : ℕ) :
    ∃ e : ∀ i, Extn (L.R i) (q p n), ∀ᶠ i in U B,
      (∀ j : Fin (q p n), L.red i (emb (teich A j)) ∈ Set.range (e i).f) ∧
      ∀ j y, (e i).f ((e i).equiv (j, y)) =
        L.red i (emb (teich A j)) + p.val * (e i).noise y := by
  let c (j : Fin (q p n)) := emb (teich A j)
  apply choose_eventually (P := fun i (e : Extn (L.R i) (q p n)) =>
    (∀ j, L.red i (c j) ∈ Set.range e.f) ∧
    ∀ j y, e.f (e.equiv (j, y)) = L.red i (c j) + p.val * e.noise y)
  choose k z hzo hz using L.teich_add emb n
  have ez : ∀ᶠ i in U B, ∀ j l, z j l ∈ L.S i :=
    eventually_all.mpr fun j => eventually_all.mpr fun l => L.eventually_mem_S (hzo j l)
  have ec : ∀ᶠ i in U B, ∀ j, c j ∈ L.S i :=
    eventually_all.mpr fun j => L.eventually_mem_S (L.teich_mem emb n j)
  filter_upwards [ec, ez] with i hc he
  let Z := (AddMonoidHom.mulLeft (p.val : L.R i)).range
  choose g hg using fun z : Z => z.property
  refine L.extn_aux (c := L.red i ∘ c) ⟨0, by simp [c]⟩ ?_ ?_ g hg
  · intro j l
    refine ⟨k j l, L.red i (z j l), ?_⟩
    change _ = L.red i (c j) + L.red i (c l) - L.red i (c (k j l))
    rw [← L.red_add (hc _) (hc _), show c j + c l = _ from hz j l,
      L.red_add (hc _) ((L.S i).mul_mem (natCast_mem _ _) (he j l)), add_sub_cancel_left,
      L.red_mul (natCast_mem _ _) (he j l), red_natCast]
    rfl
  · exact fun j l h => L.not_red_sub_mem_p (hc j) (hc l) (L.teich_sep emb n h)

end
end OAI.NumberTheory.Beal.LocalModel
end

end

section
-- merged from OAI.NumberTheory.Beal.Bose.Conservation

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

open Real Topology
variable [Costs] (L : LocalModel B p) {h s : ℝ}
variable {G : ι B → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
variable {m : ℕ}

section Lower

open BoseSlice Finset

variable (I : Sector) (f : ∀ i, G i →+ L.R i)
variable {x : ∀ i, Fin m → L.R i}
variable (hx : ∀ᶠ i in U B, ∀ j, x i j ∈ Set.range (f i))
variable (hsep : ∀ᶠ i in U B,
  Pairwise fun j k => L.av (L.lift i (x i j) - L.lift i (x i k)) = 1)
include hx hsep

theorem testPrice_lower (hm : 0 < m) (hh : 0 < h) (hs : 0 < s) :
    boseCost (I.mass*h) s - boseCost (I.mass*h) (m*s) ≤ testPrice L I (fun i => f i) h s := by
  refine lower (mul_pos I.mass_pos hh) hs hm (fun n D _ => ?_)
  let lab (j : Fin n) i (w : Slice m n D) := x i (w.val j)
  let r j := request L I (lab j) h s
  have hu (j) : (r j).UB ⊥ (Asymptotic.const (U B) (testPrice L I (fun i => f i) h s)) :=
    request_ub_of_range L f (hx.mono fun _ hi _ => hi _) h hs
  have hup := Read.ub_finset_sup (d := univ) (fun j _ => hu j)
  have ha : (Read.tap (up h) (fun _ => id)).UB (univ.sup r)
      (Asymptotic.const (U B) (D.val*s)) := by
    rw [← Asymptotic.mk_const]
    refine (Read.realizes_tap ..).ub
      (Read.realizes_finset_sup (fun j _ => realizes_ask_lift (f := lab j) hs.le etype)) ?_
    exact hsep.mono fun i hi => rescue_slice (L := L.lab) (up h) hs.le (L.lab.av_scl s)
      (x := fun j => L.lift i (x i j)) (fun _ => L.lift_av _) hi D
  have hfin := (ha.trans hup).cost
  rw [cost_tap L hh.le, sum_const, ← map_nsmul, ← map_add] at hfin
  rw [← Asymptotic.const_le (u := U B)]
  simpa [add_comm] using hfin

end Lower

open Seed

omit [Costs] in
theorem eventually_sep {x : Fin m → B} (hx : ∀ j, x j ∈ L.O)
    (hsep : Pairwise fun j k => L.av (x j - x k) = 1) :
    ∀ᶠ i in U B, Pairwise fun j k =>
      L.av (L.lift i (L.red i (x j)) - L.lift i (L.red i (x k))) = 1 :=
  (eventually_all.mpr (fun j => L.eventually_mem_S (hx j))).mono fun _ hi j k h =>
    L.sep_lift_red (hi j) (hi k) (hsep h)

omit [Costs] in
theorem tends_tail (p : Nat.Primes) (d : ℝ) (hs : 0 < s) :
    Tendsto (fun n => boseCost d (q p n * s)) atTop (𝓝 0) :=
  (boseCost_tendsto_atTop d).comp
    ((tendsto_natCast_atTop_atTop.comp (tends_q p)).atTop_mul_const' hs)

theorem pot_lower (I : Sector) (hh : 0 < h) (hs : 0 < s) :
    boseCost (I.mass*h) s ≤ L.pot I h s := by
  obtain ⟨emb⟩ := L.hasQbar
  rw [← testPrice_id _ _ _ hs.le, ← sub_zero (boseCost _ _)]
  refine le_of_tendsto' (tendsto_const_nhds.sub (tends_tail p (I.mass*h) hs)) fun n => ?_
  exact testPrice_lower L I (fun _ => AddMonoidHom.id _)
    (.of_forall fun _ _ => ⟨_, rfl⟩)
    (eventually_sep L (L.teich_mem emb n) (L.teich_sep emb n)) (NeZero.pos _) hh hs

omit [Costs] in
private theorem tends_lower (hh : 0 < h) (hs : 0 < s) :
    Tendsto (fun I : Sector => boseCost (I.mass*h) s) atTop (𝓝 (boseCost h s)) :=
  tendsto_boseCost (by simpa using tends_mass.mul_const h) tendsto_const_nhds hh hs

/-- Semicircle limit: conservation. -/
theorem tends_pot (h : ℝ) (hs : 0 < s) :
    Tendsto (fun I => L.pot I h s) atTop (𝓝 (boseCost h s)) := by
  rcases le_or_gt h 0 with hh|hh
  · rw [boseCost_of_nonpos hh]
    exact tendsto_const_nhds.congr fun I => (pot_of_nonpos L I hh hs).symm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (tends_lower hh hs) tendsto_const_nhds
    (fun I => pot_lower L I hh hs) (fun I => pot_le L I h hs)

theorem pot_scale_small (I : Sector) (h : ℝ) (hs : 0 < s) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    L.pot I (t*h) (t*s) = t * L.pot I h s := by
  apply le_antisymm (pot_scale_le L I h hs ht ht1)
  have hs' := mul_pos ht hs
  have hlim := ((tends_pot L h hs).const_mul t).sub (tends_pot L (t*h) hs')
  rw [boseCost_scale ht.le, sub_self] at hlim
  exact sub_nonpos.mp ((((angular_pot L h hs).mul t).sub (angular_pot L (t*h) hs')).le_of_tendsto
    (fun J => sub_nonneg.mpr (pot_scale_le L J h hs ht ht1)) (fun _ => le_rfl) hlim I)

/-- Positive homogeneity. -/
theorem pot_scale (I : Sector) (h : ℝ) (hs : 0 < s) {t : ℝ} (ht : 0 < t) :
    L.pot I (t*h) (t*s) = t * L.pot I h s := by
  rcases le_total t 1 with ht1|ht1
  · exact pot_scale_small L I h hs ht ht1
  have he := pot_scale_small L I (t*h) (mul_pos ht hs) (inv_pos.mpr ht)
    (inv_le_one_of_one_le₀ ht1)
  rw [inv_mul_cancel_left₀ ht.ne', inv_mul_cancel_left₀ ht.ne'] at he
  rw [he, mul_inv_cancel_left₀ ht.ne']

/-- Curvature is dominated by total curvature. -/
theorem pot_curvature (I : Sector) (h k : ℝ) (hs : 0 < s)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1-t)*L.pot I h s + t*L.pot I k s - L.pot I ((1-t)*h+t*k) s ≤
      (1-t)*boseCost h s + t*boseCost k s - boseCost ((1-t)*h+t*k) s :=
  ((((angular_pot L h hs).mul _).add ((angular_pot L k hs).mul _)).sub
    (angular_pot L _ hs)).le_of_tendsto (fun J => sub_nonneg.mpr (pot_convex L J h k hs ht))
      (fun _ => le_rfl)
      ((((tends_pot L h hs).const_mul _).add ((tends_pot L k hs).const_mul _)).sub
        (tends_pot L _ hs)) I

/-- Bound for the gap of a pullback containing distinct residue labels. -/
theorem testPrice_gap (I : Sector) (f : ∀ i, G i →+ L.R i)
    {x : ∀ i, Fin m → L.R i}
    (hx : ∀ᶠ i in U B, ∀ j, x i j ∈ Set.range (f i))
    (hsep : ∀ᶠ i in U B, Pairwise fun j k => L.av (L.lift i (x i j) - L.lift i (x i k)) = 1)
    (hm : 0 < m) (hh : 0 < h) (hs : 0 < s) :
    L.pot I h s - testPrice L I (fun i => f i) h s ≤ boseCost h (m*s) := by
  have hs' : 0 < (m : ℝ)*s := by positivity
  have hlim := (tends_pot L h hs).sub ((tends_lower hh hs).sub (tends_lower hh hs'))
  rw [sub_sub_cancel] at hlim
  exact ((angular_pot L h hs).sub (angular_testPrice L f h hs)).le_of_tendsto
    (fun J => sub_nonneg.mpr (testPrice_le L J _ _ hs))
    (fun J => sub_le_sub le_rfl (testPrice_lower L J f hx hsep hm hh hs)) hlim I

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Bose.Recovery

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

variable {L : LocalModel B p} {I : Sector} {h s t : ℝ}
variable {X Y : ι B → Type}
variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
variable {f g : ∀ i, X i → L.R i} {r : ∀ i, Y i → L.R i}

theorem request_congr (he : ∀ᶠ i in U B, ∀ z, f i z = g i z) :
    request L I f h s = request L I g h s :=
  Probe.read_congr etype (he.mono fun _ hi => funext hi) _

theorem comap_request (L : LocalModel B p) (I : Sector) (f : ∀ i, X i → L.R i) (h s : ℝ)
    (k : ∀ i, Y i → X i) :
    (request L I f h s).comap k = request L I (fun i z => f i (k i z)) h s :=
  Read.comap_read (.of_forall fun _ => Env.local_atom.mpr Env.typed_atom) etype _

theorem testPrice_equiv (e : ∀ i, Y i ≃ X i) (he : ∀ᶠ i in U B, ∀ z, f i (e i z) = r i z) :
    testPrice L I f h s = testPrice L I r h s := by
  rw [testPrice, testPrice, ← Read.cost_comap (iso_atom I e), comap_request, request_congr he]

theorem request_const (x : ∀ i, L.R i) :
    request L I (fun i (_ : X i) => x i) h s = ⊥ := by
  refine Read.ext fun W y hy => ?_
  rw [request, World.sees_read etype, World.sees_bot]
  exact and_iff_left (W.has_const ..)

theorem request_add (f g : ∀ i, X i → L.R i) :
    request L I (fun i z => f i z + g i z) h s ≤ request L I f h s ⊔ request L I g h s := by
  refine Read.le_iff.mpr fun W x => ?_
  unfold request
  rw [World.sees_sup, World.sees_read etype, World.sees_read etype, World.sees_read etype]
  exact fun hx => ⟨hx.1.1, hx.1.2.add hx.2.2⟩

variable [Costs]

theorem request_mul (f g : ∀ i, X i → L.R i) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    request L I (fun i z => f i z * g i z) h (s+t) ≤ request L I f h s ⊔ request L I g h t := by
  refine Read.le_iff.mpr fun W x => ?_
  unfold request
  rw [World.sees_sup, World.sees_read etype, World.sees_read etype, World.sees_read etype]
  exact fun hx => ⟨hx.1.1, has_query_bilin Shape.mul hs ht hx.1.2 hx.2.2⟩

theorem request_pow (f : ∀ i, X i → L.R i) (hs : 0 ≤ s) (n : ℕ) :
    request L I (fun i z => f i z ^ n) h (n*s) ≤ request L I f h s := by
  induction n with
  | zero =>
    simp only [pow_zero]
    rw [request_const]
    exact bot_le
  | succ n ih =>
    simp_rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (request_mul (fun i z => f i z ^ n) f (by positivity) hs).trans
      (sup_le ih le_rfl)

/-- If auxiliary values depend just on a tap at the destination, we can
query them. -/
theorem request_le_tap {Z : ι B → Type} (x : ∀ i, X i → Z i) (y : ∀ i, Z i → L.R i)
    (hs : 0 ≤ s) :
    request L I (fun i z => y i (x i z)) h s ≤ Read.tap (up h) x := by
  refine Read.le_iff.mpr fun W z => ?_
  rw [World.sees_tap, request, World.sees_read etype]
  rintro ⟨hz, ha⟩
  have ht := hz.typed (etype (f := fun i w => y i (x i w)))
  have hle : radial L I h s ≤ Probe.tap 0 ⊔ Probe.tap (up h) :=
    query_le_taps (S := Shape.id) hs
  refine ⟨hz, World.Has.mono ?_ hle⟩
  rw [World.has_sup, World.has_tap, World.has_tap]
  exact ⟨⟨ht, hz.zero.map (fun i w => y i (x i w))⟩, ht, ha.map y⟩

/-- Multiplication by a lab scalar shifts the score. -/
theorem request_scale (f : ∀ i, X i → L.R i) {u : B} (hu : u ∈ L.O)
    (hk : L.av u = Real.exp (-t)) (hs : 0 ≤ s) :
    request L I (fun i z => L.red i u * f i z) h s = request L I f h (s+t) := by
  have hp : (radial L I h s).pull 0 (fun i => AddMonoidHom.mulLeft (L.red i u)) =
      radial L I h (s+t) :=
    pull_query_scale (S := Shape.id) hs hu hk
  unfold request
  rw [← hp, read_pull _ _ etype]
  rfl

section

omit [Costs]

omit [Field B] [CharZero B] [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
  [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)] in
private theorem atom_prod :
    (fun i => Env.atom I (X i × Y i)) =
      fun i => (Env.atom I (X i)).prod (Env.atom I (Y i)) := by
  funext i
  ext J x y
  simp [Prod.ext_iff, imp_and]

theorem cost_request_fst (f : ∀ i, X i → L.R i) :
    (request L I (fun i (z : X i × Y i) => f i z.1) h s).cost = (request L I f h s).cost := by
  rw [← comap_request _ _ _ _ _ (fun _ => Prod.fst), atom_prod]
  exact Read.cost_left ..

private theorem decouple {S : Test L.series I X} {T : Test L.series I Y}
    {R : Test L.series I (fun i => X i × Y i)}
    (ht : T.comap (fun _ => Prod.snd) ≤ R) (D : Test L.series I Y)
    (hs : S.comap (fun _ => Prod.fst) ≤ R ⊔ D.comap (fun _ => Prod.snd)) :
    S.cost + T.cost ≤ R.cost := by
  revert R
  unfold Test
  rw [atom_prod]
  exact fun h₁ h₂ => Read.cost_decouple h₁ D h₂

end

variable {q : ∀ i, X i × Y i → L.R i}

/-- Joint lower bound. Product letter queries recover a second-letter query;
and after adjoining the query on a factor depending on that second letter,
they recover a first-letter query via multiplication. -/
theorem testPrice_joint (hs : 0 < s) (ht : 0 < t)
    (hr : request L I (fun i z => r i z.2) h t ≤ request L I q h s)
    (d : ∀ i, Y i → L.R i)
    (hd : ∀ᶠ i in U B, ∀ z, q i z * d i z.2 = f i z.1) :
    testPrice L I f h s + testPrice L I r h t ≤ testPrice L I q h s := by
  rw [← Asymptotic.const_le (u := U B), map_add, ← cost_request _ _ _ _ hs,
    ← cost_request _ _ _ _ ht, ← cost_request _ _ _ _ hs]
  refine decouple ?_ (request L I d h 0) ?_
  · rwa [comap_request]
  · rw [comap_request, comap_request, ← request_congr hd]
    simpa using request_mul (I := I) (h := h) q (fun i z => d i z.2) hs.le (le_refl 0)

theorem testPrice_recover (hs : 0 < s)
    (d : ∀ i, Y i → L.R i)
    (hd : ∀ᶠ i in U B, ∀ z, q i z * d i z.2 = f i z.1) :
    testPrice L I f h s ≤ testPrice L I q h s := by
  refine (le_add_of_nonneg_right (testPrice_nonneg L I (fun i (_ : Y i) => 0) h hs)).trans
    (testPrice_joint hs hs ?_ d hd)
  rw [request_const]
  exact bot_le

/-- Adding precision noise. -/
theorem testPrice_noise (hs : 0 < s) (ht : 0 < t)
    (g : ∀ i, X i × Y i → L.R i) {u : B}
    (hu : u ∈ L.O) (hk : L.av u = Real.exp (-t))
    (hq : ∀ᶠ i in U B, ∀ z, q i z = f i z.1 + L.red i u * g i z) :
    testPrice L I q h s ≤ testPrice L I f h s + boseCost h t := by
  have ha : request L I q h s ≤
      request L I (fun i z => f i z.1) h s ⊔ request L I g h (s+t) := by
    rw [request_congr hq, ← request_scale g hu hk hs.le]
    exact request_add _ _
  have hb := ((request_ub L I g h (add_pos hs ht)).sup_left _).mono ha le_rfl
  have hc := hb.cost
  rw [sup_bot_eq, cost_request_fst, cost_request _ _ _ _ hs,
    cost_request _ _ _ _ hs, ← map_add, Asymptotic.const_le] at hc
  exact hc.trans (add_le_add le_rfl ((pot_anti L I h ht (le_add_of_nonneg_left hs.le)).trans
    (pot_le _ _ _ ht)))

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Bose.Slot

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

open Real Topology Seed

variable [Costs] (L : LocalModel B p) (I : Sector) {h s : ℝ}
variable {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
variable (emb : A →+* B) (n : ℕ)

abbrev teichLabel (i : ι B) (z : Fin (q p n)) : L.R i :=
  L.red i (emb (teich A z))

abbrev slotLabel (i : ι B) (z : Fin (q p n)) : L.R i :=
  L.red i (emb (slot A z))

private theorem teich_aux (hh : 0 < h) (hs : 0 < s) :
    L.pot I h s - boseCost h (q p n * s) ≤
      testPrice L I (teichLabel L emb n) h s + boseCost h (-log (L.av p.val)) := by
  obtain ⟨e, he⟩ := L.teich_extn emb n
  have ha := testPrice_gap L I (fun i => (e i).f) (x := teichLabel L emb n)
    (he.mono fun _ hi => hi.1)
    (eventually_sep L (L.teich_mem emb n) (L.teich_sep emb n)) (NeZero.pos _) hh hs
  refine (sub_le_comm.mp ha).trans ?_
  rw [testPrice_equiv (fun i => (e i).equiv) (.of_forall fun _ _ => rfl)]
  refine testPrice_noise hs (neg_pos.mpr (log_neg L.av_p_pos L.av_p_lt))
    (fun i z => (e i).noise z.2) (natCast_mem L.O p.val)
    (by rw [neg_neg, exp_log L.av_p_pos]) ?_
  filter_upwards [he] with i hi z
  rw [red_natCast]
  exact hi.2 z.1 z.2

/-- Sharp gap bound for the Teichmüller letter. -/
theorem teich_bound (hh : 0 < h) (hs : 0 < s) :
    L.pot I h s - boseCost h (q p n * s) ≤ testPrice L I (teichLabel L emb n) h s := by
  let k := -log (L.av p.val)
  have hk : 0 < k := neg_pos.mpr (log_neg L.av_p_pos L.av_p_lt)
  rw [← add_zero (testPrice ..)]
  apply ge_of_tendsto (tendsto_const_nhds.add (boseCost_tendsto_atTop h))
  filter_upwards [eventually_ge_atTop k] with r hr
  let t := k / r
  have ht : 0 < t := div_pos hk (hk.trans_le hr)
  have ht1 : t ≤ 1 := (div_le_one (hk.trans_le hr)).mpr hr
  have ha := teich_aux L I emb n (mul_pos ht hh) (mul_pos ht hs)
  have ht' : t*r = -log (L.av p.val) := div_mul_cancel₀ _ (hk.trans_le hr).ne'
  rw [pot_scale _ _ _ hs ht, mul_left_comm (q p n : ℝ) t, ← ht',
    boseCost_scale ht.le, boseCost_scale ht.le] at ha
  rw [← mul_le_mul_iff_of_pos_left ht, mul_sub, mul_add]
  exact ha.trans (add_le_add (testPrice_scale_le _ _ _ _ hs ht ht1) le_rfl)

section Bit

omit [Costs]
variable {m : ℕ} [NeZero m]

private def bit (z : Fin m) : Bool := decide (z = 0)

private def fee (m : ℕ) (b : Bool) : ℝ :=
  if b then log m else 1 / ((m : ℝ) - 1)

omit [NeZero m] in
private theorem fee_budget (hm : 1 < m) (a : Finset Bool) :
    ∑ b ∈ a, exp (-fee m b) ≤ 1 := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ a)
    (fun _ _ _ => (exp_pos _).le)).trans ?_
  have hm' : 1 < (m : ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by positivity
  have hb : exp (-(1 / ((m : ℝ) - 1))) ≤ ((m : ℝ) - 1) / m := by
    rw [exp_neg, inv_le_comm₀ (by positivity) (div_pos (by linarith) hm0), inv_div]
    refine le_trans ?_ (add_one_le_exp _)
    rw [div_add_one (by linarith)]
    gcongr
    linarith
  rw [Fintype.sum_bool]
  change exp (-log m) + exp (-(1 / ((m : ℝ)-1))) ≤ 1
  rw [exp_neg, exp_log hm0, ← one_div]
  refine (add_le_add le_rfl hb).trans ?_
  rw [← add_div, div_le_one hm0]
  linarith

open Finset

private theorem fee_sum (hm : 1 < m) :
    ∑' (z : Fin m), fee m (bit z) = log m + 1 := by
  rw [tsum_fintype, ← add_sum_erase _ _ (mem_univ 0)]
  refine congrArg₂ (· + ·) (by simp [bit, fee]) ?_
  rw [sum_congr (g := fun _ => 1 / ((m : ℝ)-1)) rfl
      (fun i hi => by simp [fee, bit, (mem_erase.mp hi).1]),
    sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub hm.le, Nat.cast_one, one_div,
    mul_inv_cancel₀ (sub_pos.mpr (by exact_mod_cast hm : 1 < (m : ℝ))).ne']

theorem bitFee_nonneg (m : ℕ) (hm : 1 ≤ m) : 0 ≤ bitFee m := by
  have hl : 0 ≤ log m := log_nonneg (by exact_mod_cast hm)
  unfold bitFee
  positivity

private theorem fee_bound (hm : 1 < m) (hh : 0 ≤ h) :
    (Read.tap (up h) (fun _ => bit) : Test L.series I (fun _ => Fin m)).Bound ⊥
      (Asymptotic.const (U B) (h * bitFee m)) := by
  have ha := Read.tap_bound (L := L.series) (I := I) (f := fun _ => bit (m := m))
    (up h) 0 etype (fun _ => fee m)
    (.of_forall fun _ a _ => fee_budget hm a)
  simp only [Read.tap_zero, temp_up, temp_zero, sub_zero, max_eq_left hh, Sector.width_const,
    fee_sum hm, Nat.card_fin, Asymptotic.mk_const] at ha
  exact ha.weaken (Asymptotic.const_le.mpr (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left hh I.mass_le_one) (bitFee_nonneg m hm.le)))

end Bit

private theorem recovers_teich (hs : 0 ≤ s) :
    request L I (teichLabel L emb n) h s ≤
      request L I (slotLabel L emb n) h s ⊔ Read.tap (up h) (fun _ => bit) := by
  let mask (i) (b : Bool) : L.R i := if b then 0 else 1
  have hr := request_mul (I := I) (h := h) (slotLabel L emb n)
    (fun i z => mask i (bit z)) hs (le_refl 0)
  have eq (i z) : slotLabel L emb n i z * mask i (bit z) = teichLabel L emb n i z := by
    by_cases hz : z = 0 <;> simp [slotLabel, teichLabel, teich, mask, bit, hz]
  simp_rw [eq, add_zero] at hr
  exact hr.trans (sup_le_sup le_rfl (request_le_tap (fun _ => bit) mask le_rfl))

/-- Gap bound for the slot with a duplicate unit. -/
theorem slot_bound (hh : 0 < h) (hs : 0 < s) :
    L.pot I h s ≤ testPrice L I (slotLabel L emb n) h s +
      (boseCost h (q p n * s) + h * bitFee (q p n)) := by
  rw [add_comm (boseCost ..), ← add_assoc, ← sub_le_iff_le_add]
  refine (teich_bound L I emb n hh hs).trans ?_
  have hb := (((fee_bound L I (one_lt_q p n) hh.le).sup_left _).mono
    (recovers_teich L I emb n hs.le) le_rfl).cost
  rwa [sup_bot_eq, cost_request _ _ _ _ hs, cost_request _ _ _ _ hs, ← map_add,
    Asymptotic.const_le] at hb

omit [Costs] in
theorem tends_bitFee : Tendsto bitFee atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => (log x + 1) / x) atTop (𝓝 0) := by
    simpa only [add_div, zero_add, id] using isLittleO_log_id_atTop.tendsto_div_nhds_zero.add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_id)
  exact ht.comp tendsto_natCast_atTop_atTop

theorem tends_slot (hh : 0 < h) (hs : 0 < s) :
    Tendsto (fun n => testPrice L I (slotLabel L emb n) h s) atTop (𝓝 (L.pot I h s)) := by
  have ht : Tendsto (fun n => L.pot I h s - (boseCost h (q p n * s) + h * bitFee (q p n)))
      atTop (𝓝 (L.pot I h s)) := by
    simpa only [mul_zero, zero_add, sub_zero, Function.comp_def] using
      (tendsto_const_nhds (x := L.pot I h s)).sub
        ((tends_tail p h hs).add ((tends_bitFee.comp (tends_q p)).const_mul h))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (fun n => sub_le_iff_le_add.mpr (slot_bound _ _ emb n hh hs))
    (fun _ => testPrice_le _ _ _ _ hs)

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end

end

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

open Seed Real Topology
variable {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
variable (L : LocalModel B p) (I : Sector) (emb : A →+* B) {h s b : ℝ}

omit [CharZero A] [IsAlgClosed A] in
theorem eventually_root {x : A} (hx : IsOfFinOrder x) :
    ∀ᶠ i in U B, emb x ∈ L.S i := by
  obtain ⟨n,hn,h⟩ := hx.exists_pow_eq_one
  exact L.eventually_mem_S (L.mem_O_of_isIntegral (IsIntegral.of_pow hn
    (by rw [← map_pow, h, map_one]; exact isIntegral_one)))

omit [CharZero A] [IsAlgClosed A] in
theorem inv_finOrder {x : A} (hx : IsOfFinOrder x) : IsOfFinOrder x⁻¹ := by
  obtain ⟨n, hn, he⟩ := hx.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [inv_pow, he, inv_one]⟩

abbrev seedLabel (b : ℝ) (i : ι B) (x : Seed b) : L.R i :=
  L.red i (emb (Seed.value A x))

private theorem seed_slot [Costs] (hp : p.val < cutoff b) (h : ℝ) (hs : 0 < s) :
    testPrice L I (slotLabel L emb (cutoff b)) h s ≤ testPrice L I (seedLabel L emb b) h s := by
  classical
  let j : Index b := ⟨p, hp⟩
  let := Fintype.ofFinite (Index b)
  let X (k : Index b) := Fin (q k.val (cutoff b))
  let Y := (k : {k // k ≠ j}) → X k.val
  let e : X j × Y ≃ Seed b := (Equiv.piSplitAt j X).symm
  let r (y : Y) := ∏ k, slot A (y k)
  have hr (y : Y) : IsOfFinOrder (r y) :=
    Finset.prod_induction _ IsOfFinOrder (fun _ _ => IsOfFinOrder.mul) (by simp)
      (fun _ _ => slot_finOrder A _)
  have he (z) : Seed.value A (e z) = slot A z.1 * r z.2 := by
    rw [Seed.value_eq, Fintype.prod_eq_mul_prod_subtype_ne _ j]
    have eq : ((e z) j, (fun k : {k // k ≠ j} => (e z) k.val)) = z :=
      (Equiv.piSplitAt j X).apply_symm_apply z
    exact congrArg (fun w => slot A w.1 * r w.2) eq
  rw [testPrice_equiv (fun _ => e) (.of_forall fun _ _ => rfl)]
  refine testPrice_recover hs (Y := fun _ => Y)
    (fun i y => L.red i (emb (r y)⁻¹)) ?_
  apply eventually_all.mpr
  intro z
  filter_upwards [eventually_root L emb (Seed.value_finOrder A (e z)),
    eventually_root L emb (inv_finOrder (hr z.2))] with i hv hu
  rw [seedLabel, slotLabel, ← L.red_mul hv hu, ← map_mul, he z, mul_assoc,
    mul_inv_cancel₀ (hr z.2).isUnit.ne_zero, mul_one]

theorem seed_bound [Costs] (h b : ℝ) (hs : 0 < s) :
    L.pot I h s ≤ testPrice L I (seedLabel L emb b) h s + Seed.loss p h b s := by
  unfold Seed.loss
  split
  next hp =>
    rcases le_or_gt h 0 with hh|hh
    · rw [pot_of_nonpos _ _ hh hs, boseCost_of_nonpos hh, max_eq_right hh, zero_mul, zero_add,
        add_zero]
      exact testPrice_nonneg _ _ _ _ hs
    rw [max_eq_left hh.le]
    exact (slot_bound L I emb (cutoff b) hh hs).trans
      (add_le_add (seed_slot L I emb hp h hs) le_rfl)
  next =>
    exact (pot_le _ _ _ hs).trans (le_add_of_nonneg_left (testPrice_nonneg _ _ _ _ hs))

theorem ask_seed [Costs] (h b : ℝ) (hs : 0 < s) :
    (L.ask I 0 (up h) s).cap 0 ≤
      (request L I (seedLabel L emb b) h s).cost +
        Asymptotic.const (U B) (Seed.loss p h b s) := by
  change (radial L I h s).cap 0 ≤ _
  rw [Probe.cap_zero, len_radial _ _ _ hs, cost_request _ _ _ _ hs,
    ← map_add, Asymptotic.const_le]
  exact seed_bound _ _ emb h b hs

theorem tends_seed_loss {Z : Type} {z : Filter Z} (p : Nat.Primes) (h : ℝ)
    {b s : Z → ℝ} (hb : Tendsto b z atTop)
    {c : ℝ} (hc : 0 < c) (hs : ∀ᶠ i in z, c ≤ b i * s i) :
    Tendsto (fun i => Seed.loss p h (b i) (s i)) z (𝓝 0) := by
  let m i := q p (cutoff (b i))
  have hcut := tends_cutoff.comp hb
  have ht : Tendsto (fun i => (m i : ℝ)*s i) z atTop := by
    apply tendsto_atTop.mpr
    intro a
    have h0 : Tendsto (fun i => a*b i / m i) z (𝓝 0) := by
      simpa only [mul_div_assoc, m, Function.comp_def, mul_zero] using
        ((tends_div_q p).comp hb).const_mul a
    filter_upwards [h0.eventually (gt_mem_nhds hc), hs,
      hb.eventually (eventually_gt_atTop 0)] with i hi hsi hbi
    have hm : 0 < (m i : ℝ) := by exact_mod_cast NeZero.pos (q p (cutoff (b i)))
    rw [← mul_le_mul_iff_of_pos_right hbi]
    exact ((div_le_iff₀ hm).mp ((show a*b i / m i < c from hi).le.trans hsi)).trans_eq
      (by ring)
  have hz := ((boseCost_tendsto_atTop h).comp ht).add
    ((tends_bitFee.comp ((tends_q p).comp hcut)).const_mul (max h 0))
  rw [mul_zero, zero_add] at hz
  apply hz.congr'
  filter_upwards [hcut.eventually (eventually_gt_atTop p.val)] with i hi
  rw [Seed.loss, ite_eq_left (show p.val < cutoff (b i) from hi)]
  rfl

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
