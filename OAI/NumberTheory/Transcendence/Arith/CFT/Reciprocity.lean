module

public import OAI.NumberTheory.Transcendence.Arith.CFT.SpecNorm
public import OAI.NumberTheory.Transcendence.Arith.CFT.SpecUpper
public import OAI.NumberTheory.Transcendence.Arith.CFT.Dual
public import OAI.NumberTheory.Transcendence.Arith.CFT.BaseChange
public import OAI.NumberTheory.Transcendence.Arith.Local.Frob
public import OAI.NumberTheory.Transcendence.Arith.CFT.Twisting
import OAI.NumberTheory.Transcendence.Arith.CFT.CharPowers
public import OAI.NumberTheory.Transcendence.Arith.CFT.FieldLocal
public import OAI.NumberTheory.Transcendence.Arith.Local.PointedFrob

section
-- merged from OAI.NumberTheory.Transcendence.Arith.CFT.NormCharacter

/-!
# Characters trivial on norms from a cyclic field

Prove uniqueness on the Galois side, by the lower norm bound
(which precludes a cyclic extension splitting almost everywhere).
The upper bound therefore controls all Hecke characters trivial on
norms whenever there's at least one match for a faithful character.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Filter NumberField Place Local

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]

lemma inc_over (h : K ≤ L) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) :
    Place.comap (inc h) (fin (finPlace L ι)) = fin (finPlace K ι) :=
  FinPlace.over (comap_finPlace ι h)

lemma relF_of_frob (h : K ≤ L) {p : ℕ} [Fact p.Prime] {ι : qbar →+* Qpbar p}
    {g : GK K} (hg : IsGeoFrobK K ι g⁻¹) (hm : (g : GQ) ∈ GK L) :
    (finPlace L ι).relF (inc h) = 1 := by
  have he := hg.resDeg_eq h (inv_mem hm)
  have hv : FinPlace.comap (inc h) (finPlace L ι) = finPlace K ι := comap_finPlace ι h
  rw [resDeg_eq_f, resDeg_eq_f, FinPlace.f_eq hv] at he
  exact (mul_eq_left₀ (finPlace K ι).f_pos.ne').mp he

lemma Match.trivial_left (lo : NormBound) {χ : GalChar K} (h : Match χ 1) : χ = 1 := by
  have hb := lo K χ.H
  suffices he : Idele.diag.range ⊔ (Idele.normMap (algebraMap K χ.H)).range = ⊤ by
    have := hb.index.2
    rwa [he, Subgroup.index_top, Nat.dvd_one, χ.finrank_H, orderOf_eq_one_iff] at this
  apply Idele.eq_top_of_uniformizers (Subgroup.isOpen_mono le_sup_right hb.isOpen) le_sup_left
  rw [match_iff_frobMatch] at h
  rw [eventually_finPlace]
  filter_upwards [h] with p hp ι
  specialize hp ι
  obtain ⟨g,hg⟩ := exists_inverse_frob K ι
  have hm : g ∈ GKrel K χ.H := by
    rw [Char.GKrel_H, Char.mem_ker, hp g hg _ (finPlace K ι).ord_uniformizer]
    simp
  refine ⟨normMap (inc_over χ.le_H ι) (finPlace χ.H ι).uniformizer, ?_,
    Subgroup.mem_sup_right ?_⟩
  · rw [FinPlace.ord_normMap, relF_of_frob χ.le_H hg hm]; simp
  · exact ⟨_,Idele.normMap_single (inc_over χ.le_H ι) _⟩

lemma Match.eq_left {χ χ' : GalChar K} {ψ} (h : Match χ ψ) (h' : Match χ' ψ)
    (lo : NormBound) : χ = χ' :=
  div_eq_one.mp ((div_self' ψ ▸ h.div h').trivial_left lo)

lemma Match.order_eq {χ : GalChar K} {ψ} (h : Match χ ψ) (lo : NormBound) :
    _root_.orderOf χ = _root_.orderOf ψ := by
  apply Nat.dvd_antisymm <;> apply orderOf_dvd_of_pow_eq_one
  · exact (pow_orderOf_eq_one ψ ▸ h.pow (_root_.orderOf ψ)).trivial_left lo
  · exact (pow_orderOf_eq_one χ ▸ h.pow (_root_.orderOf χ)).eq_right Match.one

namespace Descent

/-- Norm subgroup for a cyclic character. -/
def norms (χ : GalChar K) : Subgroup (Idele K) :=
  Idele.diag.range ⊔ (Idele.normMap (inc χ.le_H)).range

/-- The Hecke characters trivial on norms for the cyclic extension cut out by χ. -/
def ann (χ : GalChar K) := Hecke.ann (norms χ)

variable {χ : GalChar K} {ψ η : Hecke K}

lemma mem_ann :
    ψ ∈ ann χ ↔ ψ.baseChange (inc χ.le_H) = 1 := by
  rw [ann, Hecke.mem_ann, norms, sup_le_iff, and_iff_right ψ.le_ker_diag,
    Hecke.baseChange_eq_one]

lemma matched_mem (h : Match χ ψ) : ψ ∈ ann χ :=
  mem_ann.mpr ((ψ.baseChange_eq_one _).mpr (h.trivial_norm _ χ.GKrel_H.le))

lemma ann_baseChange (h : ψ ∈ ann χ) (hL : K ≤ L) :
    ψ.baseChange (inc hL) ∈ ann (χ.baseChange hL) := by
  have hl : χ.H ≤ (χ.baseChange hL).H := by rw [Char.baseChange_H]; exact le_sup_right
  rw [mem_ann, ← Hecke.baseChange_comp,
    show (inc (χ.baseChange hL).le_H).comp (inc hL) = (inc hl).comp (inc χ.le_H) from rfl,
    Hecke.baseChange_comp, mem_ann.mp h]
  exact map_one (Hecke.baseChangeHom _)

/-- Both norm bounds. -/
class Counts : Prop where
  lo : NormBound
  hi : UpperNorm

lemma Counts.assemblyStep (lo : NormBound) (hi : UpperNorm) : Counts := ⟨lo,hi⟩

variable [Counts]

lemma ann_card (χ : GalChar K) : Nat.card (ann χ) = orderOf χ := by
  have hb := Counts.lo K χ.H
  have hi : (norms χ).index ≤ _ := Counts.hi K χ.H hb.isOpen
  have : (norms χ).FiniteIndex := ⟨hb.index.1⟩
  have ho : IsOpen ((norms χ) : Set (Idele K)) := Subgroup.isOpen_mono le_sup_right hb.isOpen
  rw [ann, Hecke.card_ann ho le_sup_left, ← Char.finrank_H]
  exact hi.antisymm (Nat.le_of_dvd (Nat.pos_of_ne_zero hb.index.1) hb.index.2)

lemma finite_ann (χ : GalChar K) : Finite (ann χ) :=
  (Nat.card_pos_iff.mp ((ann_card χ).symm ▸ χ.orderOf_pos)).2

lemma exists_match_pow (hψ : ψ ∈ ann χ) (h : Match χ η) :
    ∃ k : ℕ, Match (χ ^ k) ψ := by
  have := finite_ann χ
  let e : ann χ := ⟨η,matched_mem h⟩
  have he : orderOf e = Nat.card (ann χ) := by
    rw [ann_card, ← orderOf_injective (ann χ).subtype (ann χ).subtype_injective]
    exact (h.order_eq Counts.lo).symm
  have hall : Subgroup.zpowers e = ⊤ := Subgroup.eq_top_of_card_eq _ (by rwa [Nat.card_zpowers])
  obtain ⟨n,hn⟩ := mem_powers_iff_mem_zpowers.mpr
    (hall.ge (Subgroup.mem_top ⟨ψ,hψ⟩))
  rw [← show η ^ n = ψ from congrArg Subtype.val hn]
  exact ⟨n,h.pow n⟩

end Descent
end OAI.NumberTheory.Transcendence.Arith.CFT
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Arith.CFT.Descent

/-!
# Descent to obtain global matching

Let `ψ` be trivial on norms for the field cut by `χ`. Over any base change
where `χ` admits a match (in particular when `χ` becomes cyclotomic),
`ψ` matches a power of `χ`. We unify the exponent across base changes
using auxiliary twists, then descend matching on Frobenius values
using other auxiliary twists.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Filter NumberField Place Local

variable {K L M : IntermediateField ℚ ℂ} [NumberField K] [NumberField L] [NumberField M]
  {χ : GalChar K} {ψ : Hecke K}

lemma FrobMatch.pow {p : ℕ} [Fact p.Prime] {ι : qbar →+* Qpbar p}
    (h : FrobMatch χ ψ ι) (k : ℕ) : FrobMatch (χ ^ k) (ψ ^ k) ι := by
  intro g hg x hx; simp [h g hg x hx]

namespace Descent

def Over (χ : GalChar K) (ψ : Hecke K) (k : ℕ) (h : K ≤ L) : Prop :=
  Match (χ.baseChange h ^ k) (ψ.baseChange (inc h))

lemma Over.mono {k : ℕ} {h : K ≤ L} (ho : Over χ ψ k h) (h' : L ≤ M) :
    Over χ ψ k (h.trans h') := by
  unfold Over at *
  have hs := ho.baseChange h'
  rw [← Hecke.baseChange_comp] at hs
  convert! hs using 1
  apply Char.ext
  intro g
  simp only [GalChar.baseChange_apply, Char.pow_apply]
  rfl

def All (χ : GalChar K) (ψ : Hecke K) (k : ℕ) : Prop :=
  ∀ {L : IntermediateField ℚ ℂ} [NumberField L] (h : K ≤ L),
    (∃ η, Match (χ.baseChange h) η) → Over χ ψ k h

section
variable [Counts]

lemma exists_over (ha : ψ ∈ ann χ) (h : K ≤ L) (hm : ∃ η, Match (χ.baseChange h) η) :
    ∃ k, Over χ ψ k h := by
  obtain ⟨η,he⟩ := hm
  exact exists_match_pow (ann_baseChange ha h) he

lemma Over.consistent {k m : ℕ} {h : K ≤ L} {h' : K ≤ M}
    (ho : Over χ ψ k h) (ho' : Over χ ψ m h')
    (g : GK K) (hl : g ∈ GKrel K L) (hm : g ∈ GKrel K M) :
    χ g ^ k = χ g ^ m := by
  have hg : g ∈ GKrel K (L ⊔ M) := by rw [GKrel_sup]; exact ⟨hl,hm⟩
  have he := Match.eq_left (ho.mono (le_sup_left (b := M))) (ho'.mono le_sup_right) Counts.lo
  have he' := DFunLike.congr_fun he ⟨g,hg⟩
  rw [Char.pow_apply,Char.pow_apply] at he'
  exact he'

variable [CycloAux]

lemma exists_all (ha : ψ ∈ ann χ) : ∃ k, All χ ψ k := by
  obtain ⟨L,hNL,hL,hmatch,hfresh⟩ := fresh χ K
  obtain ⟨k,hk⟩ := exists_over ha hL hmatch
  refine ⟨k, fun {M} _ hM hm => ?_⟩
  obtain ⟨m,hm⟩ := exists_over ha hM hm
  obtain ⟨N,hNN,hN,hmatch',hfresh'⟩ := fresh χ (L ⊔ M)
  simp_rw [GKrel_sup] at hfresh'
  obtain ⟨n,hn⟩ := exists_over ha hN hmatch'
  have he (g : GK K) : χ g ^ k = χ g ^ n := by
    obtain ⟨δ,_,hL,hδ⟩ := hfresh g
    obtain ⟨δ',h,hN,hδ'⟩ := hfresh' (g * δ)
    rw [← hδ, ← hδ']
    exact hk.consistent hn _ (mul_mem hL h.1) hN
  unfold Over at hm ⊢
  convert hm using 1
  apply Char.ext
  intro s
  let g := Subgroup.inclusion (GK_antitone hM) s
  have hg : g ∈ GKrel K M := s.prop
  obtain ⟨δ,h,hN,hδ⟩ := hfresh' g
  rw [Char.pow_apply,Char.pow_apply]
  change χ g ^ k = χ g ^ m
  rw [he,← hδ]
  exact hn.consistent hm _ hN (mul_mem hg h.2)

end

lemma all_one (h : Match χ ψ) : All χ ψ 1 := by
  intro L _ hL _
  simpa [Over] using h.baseChange hL

namespace All

variable [CycloAux] {k : ℕ} (h : All χ ψ k) {m p : ℕ} [NeZero m] [Fact p.Prime]
include h

lemma frob_test (φ : (ZMod m)ˣ →* qbar) (hm : ¬ p ∣ m) (ι : qbar →+* Qpbar p) :
    FrobMatch (χ.baseChange (le_test χ φ) ^ k) (ψ.baseChange (inc (le_test χ φ))) ι := by
  obtain ⟨η,he,hf,_⟩ := exists_cycChar (test χ φ) φ
  have ho := h (le_test χ φ) (match_test χ φ)
  unfold Over at ho
  rw [base_test] at ho ⊢
  rw [ho.eq_right (he.pow k)]
  exact (hf _ hm _).pow _

lemma exists_uniformizer {ι : qbar →+* Qpbar p} {g : GK K} (hg : IsGeoFrobK K ι g⁻¹) :
    ∃ x, (finPlace K ι).ord x = 1 ∧
      (χ ^ k) g = ψ.component (fin (finPlace K ι)) x := by
  obtain ⟨m,hn,φ,hm,hφ⟩ := test_frob χ hg
  have hg' := (mem_test χ φ g).mpr hφ
  let s : GK (test χ φ) := ⟨_,hg'⟩
  have hs : IsGeoFrobK (test χ φ) ι s⁻¹ :=
    hg.baseChange (le_test χ φ) (inv_mem hg')
  have he := h.frob_test φ hm ι s hs _ (finPlace _ ι).ord_uniformizer
  rw [Char.pow_apply, GalChar.baseChange_apply,
    Hecke.component_baseChange ψ (inc_over (le_test χ φ) ι)] at he
  rw [Char.pow_apply]
  refine ⟨_,?_,he⟩
  rw [FinPlace.ord_normMap, relF_of_frob (le_test χ φ) hg hg']
  simp

lemma matched : Match (χ ^ k) ψ := by
  filter_upwards [eventually_finPlace.mp ψ.eventually_unramified] with p hp ι g hg x hx
  obtain ⟨y,hy,he⟩ := h.exists_uniformizer hg
  rw [he, (hp ι).component_eq x, (hp ι).component_eq y, hx, hy]

end All

variable [Counts] [CycloAux]

lemma matches_power (ha : ψ ∈ ann χ) : ∃ k : ℕ, Match (χ ^ k) ψ :=
  (exists_all ha).imp fun _ h => h.matched

lemma exists_match (χ : GalChar K) : ∃ ψ, Match χ ψ := by
  have hm (ψ : ann χ) : ∃ ρ : χ.powers, Match ρ.val ψ.val := by
    obtain ⟨k,hk⟩ := matches_power ψ.prop
    exact ⟨⟨_, Char.mem_powers.mpr (χ.ker_le_pow _)⟩,hk⟩
  choose f hf using hm
  have hi : Function.Injective f := by
    intro a b he
    exact Subtype.ext ((hf a).eq_right (he.symm ▸ hf b))
  have := finite_ann χ
  have hs : Function.Surjective f := by
    refine (Finite.injective_iff_surjective_of_equiv (Finite.card_eq.mp ?_).some).mp hi
    rw [ann_card, Nat.card_eq_finsetCard, Char.card_powers]
  obtain ⟨ψ,hψ⟩ := hs ⟨χ, Char.mem_powers.mpr le_rfl⟩
  have := hf ψ
  rw [hψ] at this
  exact ⟨_,this⟩

end Descent

open Descent

lemma WeakExistence.assemblyStep [Counts] [CycloAux] : WeakExistence := by
  intro K _ χ ψ h
  obtain ⟨_,he⟩ := matches_power (χ := χ) (mem_ann.mpr ((ψ.baseChange_eq_one _).mpr h))
  exact ⟨_,he⟩

lemma Match.exists_uniformizer [CycloAux] (h : Match χ ψ)
    {p : ℕ} [Fact p.Prime] {ι : qbar →+* Qpbar p} {g : GK K} (hg : IsGeoFrobK K ι g⁻¹) :
    ∃ x, (finPlace K ι).ord x = 1 ∧ χ g = ψ.component (fin (finPlace K ι)) x := by
  simpa only [pow_one] using All.exists_uniformizer (all_one h) hg

end OAI.NumberTheory.Transcendence.Arith.CFT
end
end

end

/-!
# Local compatibility and reciprocity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Descent Filter NumberField Place Local

namespace Match

variable [CycloAux] {K : IntermediateField ℚ ℂ} [NumberField K]
  {χ : GalChar K} {ψ : Hecke K}
  (h : Match χ ψ) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

include h

private lemma unram (hi : inertiaAt K ι ≤ χ.ker) :
    ψ.Unramified (finPlace K ι) := by
  obtain ⟨g,hg⟩ := exists_inverse_frob K ι
  obtain ⟨m,hn,φ,hm,hφ⟩ := test_frob χ hg
  have hdec : decompAt K ι ≤ GKrel K (test χ φ) := by
    refine hg.range_le _ ?_ ?_ (inv_mem ((mem_test χ φ g).mpr hφ))
    · exact Subgroup.isClosed_of_isOpen _ isOpen_GKrel
    · intro i hi'
      rw [mem_GKrel,mem_test]
      have hs : χ (resK K ι i) = 1 := hi ⟨i,hi',rfl⟩
      rw [hs,cycChar_apply]
      change φ (modCyc m (resQ ι i)) = 1
      rw [modCyc_inertia ι hi' hm,map_one]
  have hd := (decompAt_le_GKrel_iff (le_test χ φ) ι).mp hdec
  have hu := (All.frob_test (all_one h) φ hm ι).unramified
  apply Hecke.unramified_iff.mpr
  intro x hx
  have hv := inc_over (le_test χ φ) ι
  have hz := Hecke.unramified_iff.mp hu (mapUnits hv x) (by rw [FinPlace.ord_mapUnits,hx,mul_zero])
  rwa [Hecke.component_baseChange ψ hv,normMap_mapUnits,hd,pow_one] at hz

private lemma frob_of_unram (hu : ψ.Unramified (finPlace K ι)) : FrobMatch χ ψ ι := by
  intro g hg x hx
  obtain ⟨y,hy,he⟩ := h.exists_uniformizer hg
  rw [he,hu.component_eq,hu.component_eq x,hx,hy]

private lemma inertia_iff :
    inertiaAt K ι ≤ χ.ker ↔
      (fin (finPlace K ι)).subgroup ≤ (ψ.component (fin (finPlace K ι))).ker := by
  refine ⟨fun hi _ hx => h.unram ι hi _ hx, ?_⟩
  rintro hu _ ⟨i,hi,rfl⟩
  exact (h.frob_of_unram ι (fun _ hx => hu hx)).inertia_trivial hi

private lemma decomp_iff :
    decompAt K ι ≤ χ.ker ↔ ⊤ ≤ (ψ.component (fin (finPlace K ι))).ker := by
  obtain ⟨g,hg⟩ := exists_inverse_frob K ι
  have hv := (finPlace K ι).ord_uniformizer
  constructor
  · intro hd x _
    have hu := h.unram ι ((inertiaAt_le_decompAt K ι).trans hd)
    have he : χ g = 1 := hd (by simpa using inv_mem hg.mem_decompAt)
    have : ψ.euler (finPlace K ι) = 1 := by
      rw [hu.euler_eq, ← h.frob_of_unram ι hu _ hg _ hv, he]
    rw [Char.mem_ker, hu.component_eq, this, one_zpow]
  · intro he
    have hf := h.frob_of_unram ι (fun _ _ => he trivial)
    apply hg.range_le _ (Subgroup.isClosed_of_isOpen _ χ.isOpen_ker) (fun i hi => hf.inertia_trivial hi)
    apply inv_mem
    rw [Char.mem_ker,hf g hg _ hv]
    exact he trivial

end Match

private lemma finiteIndex_comap {G H : Type*} [Group G] [Group H] {S : Subgroup H} [S.Normal]
    (h : S.FiniteIndex) (f : G →* H) : (S.comap f).FiniteIndex := by
  constructor
  rw [Subgroup.index_comap]
  exact ne_zero_of_dvd_ne_zero h.index_ne_zero (S.relIndex_dvd_index_of_normal _)

namespace Char

variable {G : Type*} [Group G] [TopologicalSpace G]

lemma mem_range_iff (χ : Char G) (hf : χ.ker.FiniteIndex) (z : qbar) :
    z ∈ Set.range χ ↔ ∀ n : ℕ, (∀ g, χ g ^ n = 1) → z ^ n = 1 := by
  refine ⟨by rintro ⟨g,rfl⟩ n h; exact h g, fun hz => ?_⟩
  let φ := QuotientGroup.lift χ.ker χ.toMonoidHom le_rfl
  have hi : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro a
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ a
    exact fun h => (QuotientGroup.eq_one_iff _).mpr h
  have := χ.isCyclic_quotient hf
  obtain ⟨a,ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G ⧸ χ.ker)
  have hp := IsPrimitiveRoot.orderOf (φ a)
  rw [orderOf_injective φ hi,ha] at hp
  obtain ⟨i,_,hi⟩ := hp.eq_pow_of_pow_eq_one (hz _ (fun g => by
    rw [← map_pow]; exact χ.ker.pow_index_mem g))
  rw [← map_pow] at hi
  obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective _ (a ^ i)
  rw [← hg] at hi
  exact ⟨g,hi⟩

lemma mem_image_iff [IsTopologicalGroup G] (χ : Char G) (hf : χ.ker.FiniteIndex)
    (S : Subgroup G) (z : qbar) :
    z ∈ χ '' (S : Set G) ↔ ∀ n : ℕ, S ≤ (χ ^ n).ker → z ^ n = 1 := by
  have he : Set.range (χ.restrict S) = χ '' (S : Set G) := Set.range_domRestrict ..
  have : (χ.restrict S).ker.FiniteIndex := finiteIndex_comap hf S.subtype
  rw [← he, mem_range_iff _ this]
  simp only [restrict_apply, SetLike.le_def,mem_ker,pow_apply,Subtype.forall]

end Char

namespace Match

variable {K : IntermediateField ℚ ℂ} [NumberField K]

private lemma finiteIndex_component (ψ : Hecke K) (v : Place K) :
    (ψ.component v).ker.FiniteIndex :=
  finiteIndex_comap ψ.finiteIndex_ker (Idele.single v)

variable [CycloAux] {χ : GalChar K} {ψ : Hecke K}
  (h : Match χ ψ) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)
include h

lemma image_inertia :
    χ '' (inertiaAt K ι : Set (GK K)) =
    ψ.component (fin (finPlace K ι)) '' ((fin (finPlace K ι)).subgroup : Set _) := by
  ext z
  rw [Char.mem_image_iff _ χ.finiteIndex_ker,
    Char.mem_image_iff _ (finiteIndex_component ψ _)]
  simp_rw [← Hecke.component_pow, (h.pow _).inertia_iff]

lemma toLocalInfo : LocalInfo χ ψ ι where
  frobenius := by
    apply Set.Subset.antisymm
    · rintro _ ⟨g,hg,rfl⟩
      obtain ⟨x,hx,he⟩ := h.exists_uniformizer hg
      exact ⟨x,hx,he.symm⟩
    · rintro _ ⟨x,(hx : (finPlace K ι).ord x = 1),rfl⟩
      obtain ⟨g,hg⟩ := exists_inverse_frob K ι
      obtain ⟨y,hy,he⟩ := h.exists_uniformizer hg
      have hu : x / y ∈ (fin (finPlace K ι)).subgroup := by
        simpa [FinPlace.ord_eq_iff] using
          (show (finPlace K ι).ord (x / y) = 0 by rw [FinPlace.ord_div,hx,hy,sub_self])
      obtain ⟨t,ht,het⟩ := (h.image_inertia ι).ge ⟨_,hu,rfl⟩
      refine ⟨t * g, ?_, ?_⟩
      · change IsGeoFrobK _ _ _
        rw [mul_inv_rev]
        exact (hg.inertiaAt_iff _).mp ((inertiaAt K ι).inv_mem ht)
      · rw [map_mul, he, het, ← map_mul, div_mul_cancel]
  ramification := by
    rw [← h.image_inertia ι,inertiaAt,Subgroup.coe_map,Set.image_image]
    rfl
  decomposition := by
    change Set.range (χ ∘ resK K ι) = _
    rw [← Set.image_univ (f := ψ.component _), Set.range_comp, ← Subgroup.coe_top]
    change χ '' (decompAt K ι : Set (GK K)) = _
    ext z
    rw [Char.mem_image_iff _ χ.finiteIndex_ker, Char.mem_image_iff _ (finiteIndex_component ψ _)]
    simp_rw [← Hecke.component_pow, (h.pow _).decomp_iff]

lemma arch (g : GQ) (hg : archConj g ∈ GK K) :
    ψ.parity (.mk (archEmb K g)) = χ ⟨_, hg⟩ := by
  obtain ⟨φ,hφ⟩ := test_arch χ g hg
  have hg' := (mem_test χ φ _).mpr hφ
  obtain ⟨η,he,_,ha⟩ := exists_cycChar (test χ φ) φ
  have hm := h.baseChange (le_test χ φ)
  rw [base_test] at hm
  have hv : Place.comap (inc (le_test χ φ))
      (Place.inf (.mk (archEmb (test χ φ) g))) = Place.inf (.mk (archEmb K g)) := by
    rw [Place.comap_inf,InfinitePlace.comap_mk]
    rfl
  have hr := InfinitePlace.isReal_mk_iff.mpr ((archConj_mem_GK_iff _ g).mp hg')
  rw [← ψ.parity_baseChange hv hr, hm.eq_right he, ha g hg']
  exact hφ

end Match

lemma Reciprocity.assemblyStep [Counts] [CycloAux] : Reciprocity where
  atField _ := {
    unique_left := fun h h' => h.eq_left h' Counts.lo
    unique_right := fun h h' => h.eq_right h'
    exists_match := exists_match
    fin_loc := fun h _ _ ι => h.toLocalInfo ι
    arch_loc := fun h g hg => h.arch g hg }

end OAI.NumberTheory.Transcendence.Arith.CFT
