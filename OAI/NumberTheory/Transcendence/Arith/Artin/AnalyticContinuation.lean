module

public import OAI.NumberTheory.Transcendence.Arith.Artin.Euler
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.RingTheory.Henselian
public import OAI.NumberTheory.Transcendence.Arith.Artin.Rank
public import OAI.NumberTheory.Transcendence.Arith.Relative
public import OAI.NumberTheory.Transcendence.Arith.Place.RelativeLemmas
import OAI.NumberTheory.Transcendence.Arith.CFT.Twisting
public import OAI.NumberTheory.Transcendence.Arith.CFT.GalLocal
public import OAI.NumberTheory.Transcendence.Arith.Local.PointedFrob
public import OAI.NumberTheory.Transcendence.Arith.Artin.EulerPolynomial
public import OAI.NumberTheory.Transcendence.Arith.CFT.GalLocalLemmas
public import OAI.NumberTheory.Transcendence.Arith.Place.Below
public import OAI.NumberTheory.Transcendence.Arith.Artin.Complex
public import OAI.NumberTheory.Transcendence.Arith.Artin.ScalarAction
public import OAI.NumberTheory.Transcendence.Arith.Artin.Open
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.GroupTheory.Nilpotent
public import OAI.NumberTheory.Transcendence.Arith.Artin.Decompose
public import OAI.NumberTheory.Transcendence.Arith.Artin.Additive
public import OAI.NumberTheory.Transcendence.Arith.Artin.Line
public import OAI.NumberTheory.Transcendence.Arith.CFT.Spec
public import OAI.NumberTheory.Transcendence.Arith.Thesis.Mero
public import OAI.NumberTheory.Transcendence.Arith.Thesis.L
public import OAI.NumberTheory.Transcendence.Arith.Artin.BrauerRelative
public import OAI.NumberTheory.Transcendence.Arith.CFT.GalMatch

section
-- merged from OAI.NumberTheory.Transcendence.Arith.Artin.EulerMackey

/-!
# Mackey for invariants

Restrict an induction to D and take D-invariants. Evaluation on
double coset representatives identifies with the product of spaces
of subgroup invariants.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin

variable {k G H ι : Type} [Field k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [Group H] [TopologicalSpace H]
  (A : Artin k H) (f : H →* G) (ho : IsOpenMap f)
  (D : Subgroup G)
  (r : ι → G) (S : ι → Subgroup H)

private lemma right_fixed (v : (A.coind f ho).invariants D) (g : G) (d : D) :
    A.eval f ho (g*d) v.val = A.eval f ho g v.val := by
  rw [← eval_rho, ((A.coind f ho).mem_invariants D).mp v.prop _ d.prop]

lemma finrank_coind_invariants [Fintype ι]
    (cover : ∀ g, ∃ (i : ι) (h : H) (d : D), f h * (r i * d) = g)
    (stab : ∀ i j h, (r j)⁻¹ * (f h * r i) ∈ D ↔ i = j ∧ h ∈ S i) :
    Module.finrank k ((A.coind f ho).invariants D) =
      ∑ i, Module.finrank k (A.invariants (S i)) := by
  have hv (v : (A.coind f ho).invariants D) (i : ι) :
      A.eval f ho (r i) v.val ∈ A.invariants (S i) := by
    rw [mem_invariants]
    intro h hh
    simpa only [mul_inv_cancel_left, eval_mul] using
      right_fixed A f ho D v (r i) ⟨_,(stab i i h).mpr ⟨rfl,hh⟩⟩
  let T : ((A.coind f ho).invariants D) →ₗ[k] (∀ i, A.invariants (S i)) := {
    toFun v i := ⟨_, hv v i⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  suffices b : Function.Bijective T from
    (LinearEquiv.ofBijective T b).finrank_eq.trans (Module.finrank_pi_fintype k)
  constructor
  · intro v v' e
    refine Subtype.ext (A.eval_ext f ho fun g => ?_)
    obtain ⟨i,h,d,rfl⟩ := cover g
    rw [eval_mul,eval_mul,right_fixed,right_fixed]
    exact congrArg (A.ρ h) (congrArg Subtype.val (congrFun e i))
  intro x
  have cover' := cover
  choose i h d hd using cover'
  let F (g : G) := A.ρ (h g) (x (i g)).val
  have spec (j : ι) (t : H) (u : D) :
      F (f t * (r j * u)) = A.ρ t (x j).val := by
    generalize he : f t * (r j * u) = g
    have ht : i g = j ∧ t⁻¹ * h g ∈ S (i g) := by
      rw [← stab, map_mul, map_inv]
      have eq : (r j)⁻¹ * ((f t)⁻¹ * f (h g) * r (i g)) = u.val * (d g).val⁻¹ := by
        apply (mul_right_cancel (b := (d g).val))
        simp only [mul_assoc,hd,inv_mul_cancel,mul_one]
        rw [inv_mul_eq_iff_eq_mul,inv_mul_eq_iff_eq_mul,he]
      rw [eq]
      exact (u * (d g)⁻¹).prop
    rw [← ht.1]
    have := (A.mem_invariants _).mp (x (i g)).prop _ ht.2
    nth_rw 1 [← this, ← rho_mul_apply, mul_inv_cancel_left]
  have hf (t : H) (g : G) : F (f t * g) = A.ρ t (F g) := by
    obtain ⟨j,s,u,rfl⟩ := cover g
    rw [spec, ← mul_assoc, ← map_mul,spec,rho_mul_apply]
  let v : (A.coind f ho).V := ⟨F,hf⟩
  have hv : v ∈ (A.coind f ho).invariants D := by
    intro u
    refine Subtype.ext (funext fun g => ?_)
    change F (g * u) = F g
    obtain ⟨j,s,t,rfl⟩ := cover g
    rw [spec,mul_assoc,mul_assoc]
    exact spec j s (t*u)
  refine ⟨⟨v,hv⟩,funext fun j => Subtype.ext ?_⟩
  change F (r j) = _
  simpa using spec j 1 1

end Artin

end OAI.NumberTheory.Transcendence
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Arith.Artin.EulerTwist

/-!
# Twists locally unramified with prescribed value

Variant of `CFT.Twisting` test construction, generalized from
character values to arbitrary roots of unity; reuses order argument.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Arith.CFT
open Descent Local

variable {K : IntermediateField ℚ ℂ} [NumberField K] (v : FinPlace K)
  {m : ℕ} (φ : (ZMod m)ˣ →* qbar)
  (hm : ¬ v.resPrime.val ∣ m)

include hm in
private lemma mod_frob :
    (modCyc m (arithFrob v)).val = v.asIdeal.absNorm := by
  simpa [resCard_eq_absNorm] using (arithFrobAt_spec K (pointAt v)).modCyc_inv hm

include hm in
private lemma atPrime_cyc :
    (cycChar K φ).atPrime v = φ (modCyc m (arithFrob v)) := by
  have hu : (cycChar K φ).IsUnramified v := by
    rintro _ ⟨g,hg,rfl⟩
    change φ (modCyc m (resQ (pointAt v) g)) = 1
    exact (congrArg φ (modCyc_inertia (pointAt v) hg hm)).trans (map_one _)
  rw [Char.atPrime, ite_eq_left hu]; rfl


theorem exists_atPrime (z : qbar) (hz : IsOfFinOrder z) :
    ∃ χ : GalChar K, χ.atPrime v = z ∧
      ∀ {L : IntermediateField ℚ ℂ} [NumberField L] (e : K ≤ L) (w : FinPlace L),
        w.comap (inc e) = v → (χ.baseChange e).atPrime w = z ^ w.relF (inc e) := by
  let q := v.asIdeal.absNorm
  have he : q = v.resPrime.val ^ v.f := v.absNorm_eq
  have hp := v.resPrime.property
  have hq : 1 < q := he.symm ▸ one_lt_pow₀ hp.one_lt v.f_pos.ne'
  let m := q ^ orderOf z - 1
  have hqd := one_lt_pow₀ hq hz.orderOf_pos.ne'
  have : NeZero m := ⟨(Nat.sub_pos_of_lt hqd).ne'⟩
  have hm : ¬ v.resPrime.val ∣ m := by
    have ha : v.resPrime.val ∣ q := he.symm ▸ dvd_pow_self _ v.f_pos.ne'
    intro hb
    exact hp.not_dvd_one ((Nat.dvd_add_right hb).mp
      ((Nat.sub_add_cancel hqd.le).symm ▸ dvd_pow ha hz.orderOf_pos.ne'))
  have ho := Descent.order_test hq hz.orderOf_pos _ (mod_frob v hm)
  obtain ⟨φ,hφ⟩ := exists_char_eq (modCyc m (arithFrob v)) (z := z)
    (by rw [ho,pow_orderOf_eq_one])
  refine ⟨cycChar K φ,(atPrime_cyc v φ hm).trans hφ,?_⟩
  rintro L _ e w hw
  have hm' : ¬w.resPrime.val ∣ m := by rwa [← hw, FinPlace.resPrime_comap] at hm

  have hr : modCyc m (arithFrob w) = modCyc m (arithFrob v) ^ w.relF (inc e) :=
    Units.ext (by rw [mod_frob w hm', Units.val_pow_eq_pow_val, mod_frob v hm, FinPlace.absNorm_relF hw,
      Nat.cast_pow])
  change (cycChar L φ).atPrime w = _
  rw [atPrime_cyc w φ hm', hr, map_pow, hφ]

end Arith.CFT

end OAI.NumberTheory.Transcendence
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Arith.Artin.EulerMultiplicity

/-!
# Euler multiplicity by local rank of twist

Given finite place v, take a Galois character unramified at v with
value z on arithmetic Frobenius. The multiplicity of z in the
Euler polynomial equals the local rank of the representation
twisted by this character. Also deduce independence of Frobenius choices.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Polynomial Representation
namespace Artin
open Arith Local

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Artin qbar G) (χ : CFT.Char G)

@[implicit_reducible]
def twist : Artin qbar G where
  V := A.V
  ρ := {
    toFun g := χ g • A.ρ g
    map_one' := by rw [map_one,map_one,one_smul]
    map_mul' g t := by rw [map_mul,map_mul,smul_mul_assoc,mul_smul_comm,smul_smul] }
  isOpen_ker := by
    apply Subgroup.isOpen_of_mem_nhds
    filter_upwards [χ.isOpen_ker.mem_nhds χ.ker.one_mem, A.isOpen_ker.mem_nhds A.ρ.ker.one_mem]
      with g hg hg'
    change χ g • A.ρ g = 1
    rw [show χ g = 1 from hg, one_smul]; exact hg'

theorem character_twist :
    (A.twist χ).character = A.character * χ := by
  funext g
  rw [Pi.mul_apply,mul_comm,character_apply,character_apply]
  exact (LinearMap.trace qbar _).map_smul _ _

theorem character_twist_tensor :
    (A.twist χ).character = (A.tensor χ.toArtin).character := by
  rw [character_twist,character_tensor,χ.toArtin_character]


theorem twist_fixed (g : G) (x : A.V) :
    (A.twist χ).ρ g x = x ↔ A.ρ g x = (χ g)⁻¹ • x := by
  rw [eq_inv_smul_iff₀ (χ.ne_zero g)]
  rfl

omit [IsTopologicalGroup G] in
lemma eulerWith_of_acts (H : Subgroup G) (g : G) (hg)
    (c : qbar) (hc : A.Acts g c) :
    A.eulerWith H g hg =
      ((X + C (-c)) ^ Module.finrank qbar (A.invariants H)).reverse := by
  have e : A.onInvariants H g hg = 0 - (-c) • 1 := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    change A.ρ g x.val = 0 - (-c) • x.val
    rw [hc.apply, neg_smul, sub_neg_eq_add, zero_add]
  rw [eulerWith, e, LinearMap.charpoly_sub_smul, LinearMap.charpoly_zero, pow_comp, X_comp]

omit [IsTopologicalGroup G] in
def stab (x : A.V) : Subgroup G where
  carrier := {g | A.ρ g x = x}
  one_mem' := by simp
  mul_mem' {g t} (h : A.ρ g x = x) (h' : A.ρ t x = x) := by
    show A.ρ _ _ = _
    rw [rho_mul_apply,h',h]
  inv_mem' {g} (h : A.ρ g x = x) := by
    show A.ρ _ _ = _
    conv_lhs => arg 2; rw [← h]
    rw [← rho_mul_apply,inv_mul_cancel,map_one]; rfl

lemma stab_closed (x : A.V) : IsClosed (A.stab x : Set G) :=
  (A.stab x).isClosed_of_isOpen ((A.stab x).isOpen_of_mem_nhds
    (Filter.mem_of_superset (A.isOpen_ker.mem_nhds A.ρ.ker.one_mem)
      (fun _ hg => LinearMap.congr_fun hg x)))

lemma onInvariants_finite [CompactSpace G] (H : Subgroup G) (g : G) (hg) :
    IsOfFinOrder (A.onInvariants H g hg) := by
  obtain ⟨n,hn,h⟩ := A.uniform_order
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,?_⟩
  rw [onInvariants, Module.End.pow_restrict]
  exact LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (h g) _)

end

variable {K : IntermediateField ℚ ℂ} [NumberField K]
  (A B : Artin qbar (GK K)) (v : FinPlace K)
  {p : ℕ} [Fact p.Prime] {ι : qbar →+* Qpbar p} {g : GK K}

omit [NumberField K] in
lemma normalizes_inertia (hg : IsGeoFrobK K ι g⁻¹) : g ∈ Subgroup.normalizer (inertiaAt K ι) :=
  decompAt_le_normalizer K ι ((decompAt K ι).inv_mem_iff.mp hg.mem_decompAt)

lemma mem_decomp_invariants (hg : IsGeoFrobK K ι g⁻¹) (x : A.V) :
    x ∈ A.invariants (decompAt K ι) ↔ x ∈ A.invariants (inertiaAt K ι) ∧ A.ρ g x = x := by
  rw [mem_invariants,mem_invariants]
  exact ⟨fun h => ⟨fun _ ht => h _ (inertiaAt_le_decompAt K ι ht),
    h g ((decompAt K ι).inv_mem_iff.mp hg.mem_decompAt)⟩,
    fun h _ ht => hg.decompAt_le (A.stab_closed x) h.1 ((A.stab x).inv_mem h.2) ht⟩

omit [NumberField K] in
lemma good_eulerWith (H : Subgroup (GK K)) (t : GK K) (ht) :
    Euler.Good (A.eulerWith H t ht) :=
  Euler.good_reverse_charpoly _ (A.onInvariants_finite H t ht)

lemma good_localPoly : Euler.Good (A.localPoly v) := A.good_eulerWith ..

lemma mult_eulerWith (hg : IsGeoFrobK K ι g⁻¹)
    (χ : CFT.GalChar K) (z : qbar) (hz : z ≠ 0) (e : χ.atPrime (finPlace K ι) = z) :
    rootMultiplicity z (A.eulerWith _ g (normalizes_inertia hg)) =
      (A.twist χ).localRank (finPlace K ι) := by
  have hu := (χ.atPrime_ne_zero_iff _).mp (e.symm ▸ hz)
  have hk := (χ.isUnramified_finPlace ι).mp hu
  have hχ := (hu.atPrime_eq hg).symm.trans e
  let I := A.invariants (inertiaAt K ι)
  let W := (A.onInvariants _ g (normalizes_inertia hg)).eigenspace z⁻¹
  have he : W.map I.subtype = ((A.twist χ).invariants (decompAt K ι) : Submodule qbar A.V) := by
    ext x
    have hi : x ∈ (A.twist χ).invariants (inertiaAt K ι) ↔ x ∈ I := by
      unfold I
      rw [mem_invariants,mem_invariants]
      exact forall_congr' fun t => forall_congr' fun ht => by
        rw [twist_fixed, show χ t = 1 from hk ht,inv_one,one_smul]
    rw [Submodule.mem_map,mem_decomp_invariants _ hg,hi,twist_fixed,hχ]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.prop,congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hy)⟩
    · rintro ⟨hx,h⟩
      exact ⟨⟨x,hx⟩,Module.End.mem_eigenspace_iff.mpr (Subtype.ext h),rfl⟩
  rw [localRank_finPlace, eulerWith,
    Euler.mult_reverse_charpoly _ (A.onInvariants_finite ..) z hz]
  exact ((Submodule.equivMapOfInjective I.subtype I.subtype_injective W).trans
    (LinearEquiv.ofEq _ _ he)).finrank_eq

theorem mult_localPoly (χ : CFT.GalChar K) (z : qbar) (hz : z ≠ 0) (e : χ.atPrime v = z) :
    rootMultiplicity z (A.localPoly v) = (A.twist χ).localRank v := by
  simpa only [finPlace_pointAt] using!
    A.mult_eulerWith (arithFrobAt_spec K (pointAt v)) χ z hz (by rwa [finPlace_pointAt])

theorem localPoly_finPlace (hg : IsGeoFrobK K ι g⁻¹) :
    A.localPoly (finPlace K ι) = A.eulerWith _ g (normalizes_inertia hg) := by
  refine (A.good_localPoly _).ext (A.good_eulerWith ..) fun z hz => ?_
  obtain ⟨χ,e,-⟩ := CFT.exists_atPrime (finPlace K ι) z hz
  rw [mult_localPoly _ _ χ z hz.isUnit.ne_zero e, mult_eulerWith _ hg χ z hz.isUnit.ne_zero e]


lemma isAdditive_twistLocalRank (χ : CFT.GalChar K) :
    IsAdditive (fun A => (twist A χ).localRank v) where
  base := (localRank_congr v (B := null _ _) (by simp [character_twist])).trans (by simp)
  congr h := localRank_congr v (by rw [character_twist, character_twist,h])
  prod A B := by
    rw [← localRank_prod]
    exact localRank_congr v (by simp [character_twist,add_mul])

lemma isMultiplicative_localPoly :
    IsMultiplicative (fun A : Artin qbar (GK K) => A.localPoly v) where
  base := (good_localPoly ..).ext .one fun z hz => by
    obtain ⟨χ,e,-⟩ := CFT.exists_atPrime v z hz
    rw [mult_localPoly _ v χ z hz.isUnit.ne_zero e,(isAdditive_twistLocalRank v χ).base]
    exact (rootMultiplicity_eq_zero (by simp)).symm
  congr h := (good_localPoly ..).ext (good_localPoly ..) fun z hz => by
    obtain ⟨χ,e,-⟩ := CFT.exists_atPrime v z hz
    simp only [mult_localPoly _ v χ z hz.isUnit.ne_zero e]
    exact (isAdditive_twistLocalRank v χ).congr h
  prod A B := by
    have h := (A.good_localPoly v).mul (B.good_localPoly v)
    refine (good_localPoly ..).ext h fun z hz => ?_
    obtain ⟨χ,e,-⟩ := CFT.exists_atPrime v z hz
    rw [rootMultiplicity_mul h.ne]
    simp only [mult_localPoly _ v χ z hz.isUnit.ne_zero e]
    exact (isAdditive_twistLocalRank v χ).prod A B

variable (χ : CFT.GalChar K)
open scoped Classical

omit [NumberField K] in
lemma invariants_char (H : Subgroup (GK K)) :
    Module.finrank qbar (χ.toArtin.invariants H) = if H ≤ χ.ker then 1 else 0 := by
  have he : Module.finrank qbar (χ.toArtin.invariants H) = χ.toArtin.dim ↔ H ≤ χ.ker := by
    rw [← χ.toArtin_ker, ← invariants_top_iff]
    exact ⟨Submodule.eq_top_of_finrank_eq, fun h => by rw [h,finrank_top]; rfl⟩
  have hl : Module.finrank qbar (χ.toArtin.invariants H) ≤ χ.toArtin.dim := Submodule.finrank_le _
  rw [χ.toArtin_dim] at he hl
  rw [← he]
  split
  · assumption
  · omega

lemma localPoly_char :
    χ.toArtin.localPoly v = 1 - C (χ.atPrime v) * X := by
  rw [localPoly, eulerWith_of_acts _ _ _ _ _ (χ.acts _), invariants_char,
    CFT.Char.atPrime, CFT.Char.IsUnramified]
  have reverse_one : reverse (1 : Polynomial qbar) = 1 := by rw [← C_1, reverse_C]
  have reverse_X : reverse (X : Polynomial qbar) = 1 := by rw [← mul_one X, reverse_X_mul, reverse_one]
  split
  · rw [pow_one,reverse_add_C]
    simp [sub_eq_add_neg, reverse_X]
    exact neg_mul _ _
  · simp [reverse_one]

end Artin

end OAI.NumberTheory.Transcendence
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Arith.Artin.EulerInduction

/-!
# Local induction

Double cosets of the decomposition group correspond to places above the
given one; stabilizer corresponds to the decomposition group upstairs.
Thus ranks for induction are sums of ranks. Applying also to twists,
obtain induction of Euler polynomials by root multiplicities.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open NumberField Arith Local
namespace Artin

variable {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]
  (e : F ≤ L) (v : FinPlace F)

open scoped Classical in
abbrev above := overPlaces (inc e) ({v} : Finset (FinPlace F))

@[simp] theorem mem_above {w} : w ∈ above e v ↔ w.comap (inc e) = v := by
  simp [above]

namespace Double

variable {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

def point (r : GK F) : qbar →+* Qpbar p :=
  ι.comp (r⁻¹ : GK F).val.toRingHom

theorem point_above (r : GK F) :
    finPlace L (point ι r) ∈ above e (finPlace F ι) := by
  rw [mem_above,comap_finPlace]
  exact ((finPlace_eq_iff ..).mpr (samePlace_pre ι r⁻¹)).symm


theorem exists_point (w : above e (finPlace F ι)) :
    ∃ r : GK F, finPlace L (point ι r) = w := by
  have hw := (mem_above ..).mp w.prop
  have hp : w.val.resPrime.val = p := by
    rw [← FinPlace.resPrime_comap (inc e), hw, resPrime_finPlace]
  obtain ⟨κ,hκ⟩ := pPlace_surjective L p ⟨w,hp⟩
  have hk : finPlace L κ = w := congrArg Subtype.val hκ
  rw [← hk,comap_finPlace] at hw
  obtain ⟨g,r,rfl⟩ := samePlace_iff_orbit.mp ((finPlace_eq_iff ..).mp hw.symm)
  refine ⟨r⁻¹,?_⟩
  rw [← hk,point,inv_inv]
  exact (finPlace_eq_iff ..).mpr (samePlace_post _ _ g)

omit [NumberField F] [NumberField L] in
theorem relate (a b : GK F) (t : GK L) :
    b⁻¹ * (inclusion_GK e t * a) ∈ decompAt F ι ↔
      ∀ x : qbar, ‖point ι b (t.val x)‖ = ‖point ι a x‖ := by
  rw [decompAt,mem_range_resK,(a⁻¹).val.surjective.forall]
  exact forall_congr' fun x => by
    have hx : a.val ((a⁻¹).val x) = x :=
      (DFunLike.congr_fun (congrArg Subtype.val (mul_inv_cancel a)) x)
    change (‖point ι b (t.val (a.val ((a⁻¹).val x)))‖ = ‖point ι a x‖) ↔ _
    rw [hx]

variable (r : above e (finPlace F ι) → GK F)
  (hr : ∀ i, finPlace L (point ι (r i)) = i)
include hr

lemma cover (a : GK F) :
    ∃ i, ∃ t : GK L, ∃ d : decompAt F ι, inclusion_GK e t * (r i * d) = a := by
  let i := (⟨_,point_above e ι a⟩ : above e (finPlace F ι))
  obtain ⟨g,t,h⟩ := samePlace_iff_orbit.mp
    ((finPlace_eq_iff L _ (point ι a)).mp (hr i))
  have hd := (relate e ι a (r i) t).mpr (fun x => by
    rw [← h]
    exact (norm_gqp_apply g _).symm)
  refine ⟨i,t⁻¹,⟨_,hd⟩,?_⟩
  dsimp only
  rw [map_inv,mul_inv_cancel_left,inv_mul_cancel_left]

lemma stab (i j) (t : GK L) :
    (r j)⁻¹ * (inclusion_GK e t * r i) ∈ decompAt F ι ↔
      i = j ∧ t ∈ decompAt L (point ι (r i)) := by
  rw [relate,decompAt,mem_range_resK]
  constructor
  · intro h
    have he : i = j := by
      apply Subtype.ext
      rw [← hr, ← hr, finPlace_eq_iff]
      intro x hx
      rw [← h,(mem_GK L).mp t.prop x hx]
    subst j; exact ⟨rfl,h⟩
  · rintro ⟨rfl,h⟩; exact h

end Double

variable {k : Type} [Field k]

theorem localRank_ind (A : Artin k (GK L)) :
    (A.ind e).localRank v = ∑ w ∈ above e v, A.localRank w := by
  let ι := pointAt v
  choose r hr using Double.exists_point e ι
  rw [← show finPlace F ι = v from finPlace_pointAt _, localRank_finPlace, ind,
    A.finrank_coind_invariants _ _ _ _ _
      (Double.cover e ι r hr) (Double.stab e ι r hr), ← Finset.sum_attach (above e _)]
  apply Finset.sum_congr rfl
  intro i _
  exact (A.localRank_finPlace _).symm.trans (congrArg A.localRank (hr i))

open Polynomial

variable (A : Artin qbar (GK L))

omit [NumberField F] in
theorem character_ind_twist (χ : CFT.GalChar F) :
    ((A.ind e).twist χ).character =
      ((A.twist (χ.baseChange e)).ind e).character := by
  rw [character_twist_tensor, ← A.character_tensor_ind]
  rw [← CFT.GalChar.toArtin_baseChange]
  exact character_ind_congr e (A.character_twist_tensor (χ.baseChange e)).symm

/-- Local Artin formalism. -/
theorem localPoly_ind :
    (A.ind e).localPoly v =
      ∏ w ∈ above e v, (A.localPoly w).comp (X ^ w.relF (inc e)) := by
  have hw (w : FinPlace L) (_ : w ∈ above e v) :=
    (A.good_localPoly w).comp (w.relF_pos (inc e))
  refine (good_localPoly ..).ext (Euler.Good.finset hw) fun z hz => ?_
  obtain ⟨χ,he,hχ⟩ := CFT.exists_atPrime v z hz
  have hn := hz.isUnit.ne_zero
  rw [mult_localPoly _ _ χ z hn he, localRank_congr _ (character_ind_twist e A χ),
    localRank_ind, Euler.Good.mult_finset hw]
  refine Finset.sum_congr rfl fun w hm => ?_
  rw [(A.good_localPoly w).mult_comp (w.relF_pos (inc e)) _ hn,
    mult_localPoly A _ _ _ (pow_ne_zero _ hn) (hχ e w ((mem_above ..).mp hm))]


end Artin

end OAI.NumberTheory.Transcendence
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Arith.Artin.EulerDen

/-!
# Denominators of Euler factors

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Arith NumberField Polynomial
namespace Artin

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  (A : Artin qbar (GK K)) (v : FinPlace K) (s : ℂ)

namespace Euler

lemma isMultiplicative_eulerDen :
    IsMultiplicative (fun A : Artin qbar (GK K) => A.eulerDen v s) where
  base := by rw [eulerDen,(isMultiplicative_localPoly v).base,eval₂_one]
  congr h := by rw [eulerDen,eulerDen,(isMultiplicative_localPoly v).congr h]
  prod A B := by rw [eulerDen,eulerDen,eulerDen,(isMultiplicative_localPoly v).prod,eval₂_mul]

lemma eulerDen_char (χ : CFT.GalChar K) :
    χ.toArtin.eulerDen v s =
      1 - (χ.atPrime v : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s) := by
  rw [eulerDen,localPoly_char,eval₂_sub,eval₂_one,eval₂_mul,eval₂_C,eval₂_X]
  rfl

lemma eulerDen_ind (e : K ≤ L) (B : Artin qbar (GK L)) :
    (B.ind e).eulerDen v s = ∏ w ∈ above e v, B.eulerDen w s := by
  rw [eulerDen, localPoly_ind, eval₂_finsetProd]
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [eval₂_comp,eval₂_pow,eval₂_X,eulerDen,
    FinPlace.absNorm_relF ((mem_above ..).mp hw)]

  rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]

lemma Good.eval₂_eq {P : Polynomial qbar} (h : Good P) (z : ℂ) :
    P.eval₂ qbar.val.toRingHom z =
      (P.roots.map fun a : qbar => 1 - (a : ℂ)⁻¹ * z).prod := by
  conv_lhs => rw [h.factor]
  rw [eval₂_multiset_prod,Multiset.map_map]
  simp

lemma Good.norm_of_mem_roots {P : Polynomial qbar} (h : Good P) {a} (ha : a ∈ P.roots) :
    ‖(a : ℂ)‖ = 1 :=
  (h.finite_of_mem_roots ha).norm_eq_one

lemma Good.eval₂_ne {P : Polynomial qbar} (h : Good P) (z : ℂ) (hz : ‖z‖ ≠ 1) :
    P.eval₂ qbar.val.toRingHom z ≠ 0 := by
  rw [h.eval₂_eq]
  intro he
  obtain ⟨a,ha,e⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp he)
  have := congrArg norm (sub_eq_zero.mp e).symm
  rw [norm_mul,norm_inv,h.norm_of_mem_roots ha,inv_one,one_mul,norm_one] at this
  exact hz this

lemma eulerDen_ne (hs : s.re ≠ 0) : A.eulerDen v s ≠ 0 := by
  have h := HeightOneSpectrum.one_lt_absNorm v
  have hm : StrictMono (fun x : ℝ => (v.asIdeal.absNorm : ℝ) ^ x) :=
    fun _ _ he => Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast h) he
  apply (A.good_localPoly v).eval₂_ne
  rw [Complex.norm_natCast_cpow_of_pos (lt_trans zero_lt_one h),Complex.neg_re]
  exact fun he => neg_ne_zero.mpr hs (hm.injective (he.trans (Real.rpow_zero _).symm))

end Euler

end Artin

end OAI.NumberTheory.Transcendence
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Arith.Artin.AnalyticEuler

/-!
# Euler product propagation

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Arith NumberField Filter
open scoped Classical
namespace Artin.Euler

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  (A B : Artin qbar (GK K)) (S : Finset (FinPlace K))

def factors (s : ℂ) (v : FinPlace K) : ℂ :=
  if v ∈ S then 1 else (A.eulerDen v s)⁻¹

lemma isMultiplicative_factors (s : ℂ) :
    IsMultiplicative (fun A => factors A S s) where
  base := by
    funext v
    rw [factors,(isMultiplicative_eulerDen v s).base]
    simp
  congr h := by
    funext v
    rw [factors,factors,(isMultiplicative_eulerDen v s).congr h]
  prod A B := by
    funext v
    rw [Pi.mul_apply,factors,factors,factors,(isMultiplicative_eulerDen v s).prod]
    split <;> simp [mul_comm]

lemma factors_ind (e : K ≤ L) (V : Artin qbar (GK L)) (s : ℂ) (v : FinPlace K) :
    factors (V.ind e) S s v =
      ∏ w ∈ above e v, factors V (overPlaces (inc e) S) s w := by
  rw [factors, eulerDen_ind]
  split
  · symm
    exact Finset.prod_eq_one (fun w hw => by
      rw [factors,ite_eq_left (by rwa [mem_overPlaces, (mem_above ..).mp hw])])
  · rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun w hw => by
      rw [factors,ite_eq_right (by rwa [mem_overPlaces, (mem_above ..).mp hw])]

lemma factors_hasProd_ind (e : K ≤ L) (V : Artin qbar (GK L)) (s x : ℂ)
    (h : HasProd (factors V (overPlaces (inc e) S) s) x) :
    HasProd (factors (V.ind e) S s) x := by
  have ht : Tendsto (overPlaces (inc e)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro T
    refine ⟨T.image (FinPlace.comap (inc e)),?_⟩
    intro T' h' w hw
    exact mem_overPlaces.mpr (h' (Finset.mem_image_of_mem _ hw))
  refine Tendsto.congr' ?_ (h.comp ht)
  refine Eventually.of_forall fun T => ?_
  rw [Function.comp_apply]
  simp_rw [factors_ind]
  rw [← Finset.prod_biUnion]
  · apply Finset.prod_congr _ (by intros; rfl)
    ext w; simp
  · intro v _ u _ hne
    exact Finset.disjoint_left.mpr fun w hw hw' =>
      hne (((mem_above ..).mp hw).symm.trans ((mem_above ..).mp hw'))

variable {A B S} {s x y : ℂ}

lemma hasProd_prod (ha : HasProd (factors A S s) x) (hb : HasProd (factors B S s) y) :
    HasProd (factors (A.prod B) S s) (x*y) := by
  rw [(isMultiplicative_factors S s).prod]
  exact ha.mul hb

lemma hasProd_of_prod (ha : HasProd (factors A S s) x) (hx : x ≠ 0)
    (hb : HasProd (factors (A.prod B) S s) y) :
    HasProd (factors B S s) (y / x) := by
  rw [(isMultiplicative_factors S s).prod] at hb
  refine Tendsto.congr' ?_ (Tendsto.div hb ha hx)
  filter_upwards [ha.eventually_ne hx] with T ht
  simp only [Pi.div_apply, Pi.mul_apply, Finset.prod_mul_distrib]
  exact mul_div_cancel_left₀ _ ht

end Artin.Euler

end OAI.NumberTheory.Transcendence
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Arith.Artin.BrauerParity

/-!
# Brauer induction of prescribed parity

Relative Brauer induction tests d on subgroups containing the center.
Thus projection to a specified sign under a central involution tests
only characters of that sign.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin.Brauer
open Arith

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]

/-- Relative Brauer induction in subgroup form. -/
lemma span
    (N : Subgroup G) (hn : commutator G ≤ N)
    (S : AddSubgroup (G → qbar))
    (ht : ∀ H : Subgroup G, Subgroup.center G ≤ H → ∀ χ : CFT.Char H,
      (∃ t : H, t.val ∈ N ∧ χ t ≠ 1) →
      χ.toArtin.pushSub.character ∈ S)
    (A : Artin qbar G) (ha : A.Irred) (hk : ¬N ≤ A.ρ.ker) :
    A.character ∈ S := by
  let q := QuotientAddGroup.mk' S
  refine (QuotientAddGroup.eq_zero_iff _).mp
    (relative N hn (fun A => q A.character) ?_ ?_ A ha hk)
  · exact {
      base := by rw [character_null,map_zero]
      congr := fun he => congrArg q he
      prod := fun _ _ => by rw [character_prod,map_add]
    }
  · exact fun H hz χ hx => (QuotientAddGroup.eq_zero_iff _).mpr (ht H hz χ hx)


end Artin.Brauer

end OAI.NumberTheory.Transcendence
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Arith.Artin.BrauerGalois

/-!
# Brauer induction for Galois representations

A two-of-three property propagates

* from induced characters to all representations,
* from induced totally odd characters to totally odd representations,
* similarly to totally odd irreps nontrivial on N, using only totally
  odd characters nontrivial on the preimage of N,

where N contains the commutator subgroup. In the odd cases put
a totally real hypothesis on both sides.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open NumberField Arith
namespace Artin.TwoOfThree

variable {F : IntermediateField ℚ ℂ} [NumberField F]
  {P : Artin qbar (GK F) → Prop} (h : TwoOfThree P)
  (A : Artin qbar (GK F))

private def preSpan {Q : Type} (P : Artin qbar (GK F) → Prop) (q : GK F → Q) :=
  (charSpan P).comap (show (Q → qbar) →+ (GK F → qbar) from
    ⟨⟨fun a g => a (q g), rfl⟩, fun _ _ => rfl⟩)

include h


theorem brauer
    (ht : ∀ (L : IntermediateField ℚ ℂ) [NumberField L] (e : F ≤ L) (χ : CFT.GalChar L),
      P (χ.toArtin.ind e)) :
    P A := by
  refine induction_on A h.base ?_ (fun _ _ => h.prod) (fun _ _ e => (h.congr e.character).mp)
  intro A ha
  let K := A.kernel.toSubgroup
  let q := QuotientGroup.mk' K
  have hq := QuotientGroup.mk'_surjective K
  have qc : Continuous q := QuotientGroup.continuous_mk
  let B := A.quotient K le_rfl
  have he : B.comp q qc = A := quotient_comp ..
  have hb : B.Irred := (B.irred_comp q qc hq).mp (he.symm ▸ ha)
  by_cases hk : ⊤ ≤ B.ρ.ker
  · obtain ⟨χ,hχ⟩ := A.exists_toArtin (by
      rw [← he]
      exact hb.dim_of_commutator_le (le_top.trans hk))
    exact (h.congr (hχ.trans χ.toArtin.character_ind_refl.symm)).mpr (ht F _ χ)
  rw [← he, ← h.mem_span]
  refine Brauer.span ⊤ le_top (preSpan P q) ?_ B hb hk
  intro H _ ψ _
  obtain ⟨L,_,e,hL⟩ := exists_GKrel_eq (H.comap q)
    ((isOpen_discrete (H : Set (GK F ⧸ K))).preimage qc)
  obtain ⟨χ,_,hc⟩ := Brauer.inflate q qc hq H ψ (inclusion_GK e)
    (continuous_inclusion_GK e) (isOpenMap_inclusion_GK e)
    ((range_inclusion_GK e).trans hL)
  exact mem_charSpan ((h.congr hc).mp (ht L e χ))


end Artin.TwoOfThree

end OAI.NumberTheory.Transcendence
end
end

end

/-!
# Meromorphic continuation via Brauer induction

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Arith NumberField Filter Set
open scoped Classical Topology

namespace Artin

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  (A B : Artin qbar (GK K)) (S : Finset (FinPlace K))

open Euler

lemma near_two : ∀ᶠ s : ℂ in 𝓝[≠] 2, 1 < s.re :=
  mem_nhdsWithin_of_mem_nhds (Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (by norm_num)))

variable {A B S}

namespace IsComplexL

variable {f g : ℂ → ℂ}

lemma hasProd (h : A.IsComplexL S f) {s : ℂ} (hs : 1 < s.re) :
    HasProd (factors A S s) (f s) := h.euler _ hs

lemma unique (h : A.IsComplexL S f) (h' : A.IsComplexL S g) : f = g :=
  Thesis.meroNF_ext h.nf h'.nf (near_two.mono fun _ hs => (h.hasProd hs).unique (h'.hasProd hs))

lemma congr (h : A.IsComplexL S f) (e : A.character = B.character) :
    B.IsComplexL S f where
  nf := h.nf
  euler s hs := by
    change HasProd (factors B S s) _
    rw [← (isMultiplicative_factors S s).congr e]
    exact h.hasProd hs

lemma ind (V : Artin qbar (GK L)) (e : K ≤ L) (h : V.IsComplexL (overPlaces (inc e) S) f) :
    (V.ind e).IsComplexL S f where
  nf := h.nf
  euler s hs := factors_hasProd_ind S e V s _ (h.hasProd hs)


lemma null (S : Finset (FinPlace K)) : (Artin.null qbar (GK K)).IsComplexL S 1 where
  nf := fun _ _ => analyticAt_const.meromorphicNFAt
  euler s _ := by
    change HasProd (factors _ S s) _
    rw [(isMultiplicative_factors S s).base]
    exact hasProd_one

variable (S)

lemma char [Thesis.LTheory.{0}] [CFT.Reciprocity] {χ : CFT.GalChar K} {ψ : CFT.Hecke K}
    (h : CFT.Match χ ψ) :
    χ.toArtin.IsComplexL S (ψ.L S) where
  nf := ψ.L_meromorphicNFOn S
  euler s hs := by
    simpa only [eulerDen_char, CFT.Hecke.eulerDen, h.euler_eq_atPrime] using ψ.L_hasProd S hs

end IsComplexL

namespace Euler

variable (A S)

def HasContinuation : Prop :=
  ∃ f, A.IsComplexL S f ∧ ∀ s : ℂ, 1 < s.re → f s ≠ 0

variable {A S}

lemma analytic_of_ne_zero {f : ℂ → ℂ} {s : ℂ} (h : MeromorphicNFAt f s) (hne : f s ≠ 0) :
    AnalyticAt ℂ f s :=
  h.meromorphicOrderAt_nonneg_iff_analyticAt.mp
    (h.meromorphicOrderAt_eq_zero_iff.mpr hne).ge

lemma continuation_of_mero (f : ℂ → ℂ) (hm : MeromorphicOn f univ)
    (hf : ∀ s : ℂ, 1 < s.re → AnalyticAt ℂ f s ∧ HasProd (factors A S s) (f s) ∧ f s ≠ 0) :
    HasContinuation A S := by
  let g := toMeromorphicNFOn f univ
  have hg : MeromorphicNFOn g univ := meromorphicNFOn_toMeromorphicNFOn ..

  have he (s : ℂ) (hs : 1 < s.re) : g s = f s :=
    Thesis.mero_eval (hg trivial) (hf s hs).1.meromorphicNFAt
      (hm.toMeromorphicNFOn_eq_self_on_nhdsNE trivial)
  exact ⟨g,⟨hg,fun s hs => by rw [he s hs]; exact (hf s hs).2.1⟩,
    fun s hs => by rw [he s hs]; exact (hf s hs).2.2⟩

lemma prop_continuation (S : Finset (FinPlace K)) :
    TwoOfThree (fun A => HasContinuation A S) where
  base := ⟨1,IsComplexL.null S,fun _ _ => one_ne_zero⟩
  congr e := ⟨fun ⟨f,h,h'⟩ => ⟨f,h.congr e,h'⟩, fun ⟨f,h,h'⟩ => ⟨f,h.congr e.symm,h'⟩⟩
  iff_right := by
    rintro A B ⟨f,hf,hn⟩
    constructor <;> rintro ⟨g,hg,hm⟩
    · exact continuation_of_mero (g/f) (hg.nf.meromorphicOn.div hf.nf.meromorphicOn)
        (fun s hs => ⟨(analytic_of_ne_zero (hg.nf trivial) (hm s hs)).div
          (analytic_of_ne_zero (hf.nf trivial) (hn s hs)) (hn s hs),
          hasProd_of_prod (hf.hasProd hs) (hn s hs) (hg.hasProd hs),
          div_ne_zero (hm s hs) (hn s hs)⟩)
    · exact continuation_of_mero (f*g) (hf.nf.meromorphicOn.mul hg.nf.meromorphicOn)
        (fun s hs => ⟨(analytic_of_ne_zero (hf.nf trivial) (hn s hs)).mul
          (analytic_of_ne_zero (hg.nf trivial) (hm s hs)),
          hasProd_prod (hf.hasProd hs) (hg.hasProd hs),
          mul_ne_zero (hn s hs) (hm s hs)⟩)

variable [Thesis.LTheory.{0}] [CFT.Reciprocity] (A S)

theorem continuation : A.IsComplexL S (A.complexL S) ∧ ∀ s : ℂ, 1 < s.re → A.complexL S s ≠ 0 := by
  have hc : HasContinuation A S := (prop_continuation S).brauer A fun L _ e χ =>
    ⟨_, IsComplexL.ind _ e (IsComplexL.char _ χ.match_hecke), fun _ hs => χ.hecke.L_ne_zero _ hs⟩
  obtain ⟨f,hf,hn⟩ := hc
  have h : A.IsComplexL S (A.complexL S) := Classical.epsilon_spec ⟨f,hf⟩
  rw [h.unique hf]
  exact ⟨hf,hn⟩

theorem theory : ComplexTheory where
  atField K _ := {
    frob := Arith.arithFrobAt_spec K
    poly := fun A _ _ _ _ hg => ⟨_,A.localPoly_finPlace hg⟩
    rank := fun A => A.localRank_finPlace
    spec := fun A S _ =>
      ⟨fun h => h.unique (continuation A S).1, fun e => e.symm ▸ (continuation A S).1⟩
    ne := fun A S => (continuation A S).2
    den_ne := eulerDen_ne
  }

end Euler

end Artin

end OAI.NumberTheory.Transcendence
