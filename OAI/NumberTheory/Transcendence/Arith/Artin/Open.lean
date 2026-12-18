module

public import OAI.NumberTheory.Transcendence.Arith.Artin.Quotient
public import OAI.NumberTheory.Transcendence.Arith.Artin.Additive

section
-- merged from OAI.NumberTheory.Transcendence.Arith.Artin.CoindCharacter

section
-- merged from OAI.NumberTheory.Transcendence.Arith.Artin.Coind

/-!
# Induction of Artin representations; Frobenius reciprocity

We use the usual coinduction model. Besides the usual right adjunction,
in our open finite-index situation with injective group map
we also give the left adjunction, using the natural extension-by-zero
inside the function model. In particular our inductions include
from open subgroups.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G H : Type} [Field k]
  [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] [CompactSpace H]
  (A : Artin k G) (B : Artin k H)
  (f : G →* H) (ho : IsOpenMap f) (hc : Continuous f)
  (hi : Function.Injective f)

theorem finite_quotient_range (ho : IsOpenMap f) : Finite (H ⧸ f.range) :=
  f.range.quotient_finite_of_isOpen ho.isOpen_range

/-- Evaluation on the induced representation. -/
def eval (h : H) : (A.coind f ho).V →ₗ[k] A.V where
  toFun x := x.val h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem eval_rho (h t : H) (x : (A.coind f ho).V) :
    A.eval f ho t ((A.coind f ho).ρ h x) = A.eval f ho (t*h) x := rfl

theorem eval_mul (g : G) (t : H) (x : (A.coind f ho).V) :
    A.eval f ho (f g * t) x = A.ρ g (A.eval f ho t x) := x.prop g t


theorem eval_ext {x y : (A.coind f ho).V}
    (e : ∀ h, A.eval f ho h x = A.eval f ho h y) : x = y :=
  Subtype.ext (funext e)

def coindCounit : ((A.coind f ho).comp f hc).Hom A :=
  ⟨A.eval f ho 1, fun g => LinearMap.ext fun x => by
    change A.eval f ho (1 * f g) x = _
    rw [one_mul, ← mul_one (f g), eval_mul]
    rfl⟩

section Right

def liftToCoind (p : (B.comp f hc).Hom A) :
    B.Hom (A.coind f ho) where
  toLinearMap := {
    toFun x := ⟨fun h => p (B.ρ h x), fun g h => by
      change p (B.ρ (f g * h) x) = _
      rw [B.rho_mul_apply]
      exact p.map_rho g _⟩
    map_add' x y := Subtype.ext (funext fun h => by
      change p (B.ρ h _) = p (B.ρ h x) + p (B.ρ h y)
      rw [map_add,map_add])
    map_smul' c x := Subtype.ext (funext fun h => by
      change p (B.ρ h _) = c • p (B.ρ h x)
      rw [map_smul,map_smul]) }
  isIntertwining' t := LinearMap.ext fun x => Subtype.ext (funext fun h => by
    change p (B.ρ h (B.ρ t x)) = p (B.ρ (h*t) x)
    rw [B.rho_mul_apply])


/-- Right adjunction, evaluation at the identity. -/
def homToCoind : B.Hom (A.coind f ho) ≃ₗ[k] (B.comp f hc).Hom A where
  toFun p := (A.coindCounit f ho hc).comp (B.homComp _ f hc p)
  invFun := A.liftToCoind B f ho hc
  left_inv p := DFunLike.ext _ _ fun x => A.eval_ext f ho fun h => by
    change A.eval f ho 1 (p (B.ρ h x)) = _
    rw [p.map_rho,eval_rho,one_mul]
  right_inv p := DFunLike.ext _ _ fun x => by
    change p (B.ρ 1 x) = p x
    rw [map_one]; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pair_coind_right : B.pair (A.coind f ho) = (B.comp f hc).pair A :=
  (A.homToCoind B f ho hc).finrank_eq

end Right


section Generator

/-- Generator in the identity coset. -/
def generator (hi : Function.Injective f) : A.V →ₗ[k] (A.coind f ho).V where
  toFun v := ⟨fun h => Function.extend f A.ρ 0 h v, by
    intro g h
    change Function.extend f A.ρ 0 (f g * h) v =
      A.ρ g (Function.extend f A.ρ 0 h v)
    by_cases hh : h ∈ f.range
    · obtain ⟨y,rfl⟩ := hh
      rw [← map_mul, hi.extend_apply, hi.extend_apply, A.rho_mul_apply]
    · have nh : f g * h ∉ f.range :=
        mt (f.range.mul_mem_cancel_left ⟨g,rfl⟩).mp hh
      rw [Function.extend_apply' _ _ _ nh, Function.extend_apply' _ _ _ hh]
      simp⟩
  map_add' v w := Subtype.ext (funext fun h => (Function.extend f A.ρ 0 h).map_add v w)
  map_smul' c v := Subtype.ext (funext fun h => (Function.extend f A.ρ 0 h).map_smul c v)

theorem eval_generator (h : H) (v : A.V) :
    A.eval f ho h (A.generator f ho hi v) = Function.extend f A.ρ 0 h v := rfl

@[simp] theorem eval_generator_apply (g : G) (v : A.V) :
    A.eval f ho (f g) (A.generator f ho hi v) = A.ρ g v := by
  rw [eval_generator, hi.extend_apply]

@[simp] theorem eval_one_generator (v : A.V) :
    A.eval f ho 1 (A.generator f ho hi v) = v := by
  simpa using eval_generator_apply A f ho hi 1 v


theorem eval_generator_of_notMem {h : H} (hn : h ∉ f.range) (v : A.V) :
    A.eval f ho h (A.generator f ho hi v) = 0 := by
  rw [eval_generator, Function.extend_apply' _ _ _ hn]
  rfl

theorem generator_map (g : G) (v : A.V) :
    A.generator f ho hi (A.ρ g v) = (A.coind f ho).ρ (f g) (A.generator f ho hi v) := by
  refine A.eval_ext f ho fun h => ?_
  rw [eval_rho]
  by_cases hh : h ∈ f.range
  · obtain ⟨y,rfl⟩ := hh
    rw [← map_mul, eval_generator_apply, eval_generator_apply, A.rho_mul_apply]
  · have hn : h * f g ∉ f.range :=
      mt (f.range.mul_mem_cancel_right ⟨g,rfl⟩).mp hh
    rw [eval_generator_of_notMem _ _ _ _ hh, eval_generator_of_notMem _ _ _ _ hn]

def coindUnit (hi : Function.Injective f) :
    A.Hom ((A.coind f ho).comp f hc) :=
  ⟨A.generator f ho hi, fun g => LinearMap.ext (generator_map A f ho hi g)⟩

/-- Generator in coset `h`, represented by `h`. -/
def packet (hi : Function.Injective f) (h : H) :
    A.V →ₗ[k] (A.coind f ho).V :=
  (A.coind f ho).ρ h ∘ₗ A.generator f ho hi


theorem rho_packet (h t : H) (v : A.V) :
    (A.coind f ho).ρ h (A.packet f ho hi t v) = A.packet f ho hi (h*t) v :=
  ((A.coind f ho).rho_mul_apply ..).symm

theorem eval_packet (h t : H) (v : A.V) :
    A.eval f ho h (A.packet f ho hi t v) = A.eval f ho (h * t) (A.generator f ho hi v) := rfl

@[simp] theorem eval_inv_packet (t : H) (v : A.V) :
    A.eval f ho t⁻¹ (A.packet f ho hi t v) = v := by
  rw [eval_packet, inv_mul_cancel, eval_one_generator]

theorem eval_inv_packet_ne (s t : H)
    (hn : (s : H ⧸ f.range) ≠ (t : H ⧸ f.range)) (v : A.V) :
    A.eval f ho s⁻¹ (A.packet f ho hi t v) = 0 := by
  rw [eval_packet, eval_generator_of_notMem _ _ _ _ (mt QuotientGroup.eq.mpr hn)]


section Reps

variable {ι : Type} (r : ι → H)

theorem eval_ext_reps (hr : Function.Surjective (fun i => (r i : H ⧸ f.range)))
    {x y : (A.coind f ho).V}
    (h : ∀ i, A.eval f ho (r i)⁻¹ x = A.eval f ho (r i)⁻¹ y) : x = y := by
  refine A.eval_ext f ho fun t => ?_
  obtain ⟨i,hi⟩ := hr ↑(t⁻¹)
  obtain ⟨g,hg⟩ := QuotientGroup.eq.mp hi.symm
  rw [inv_inv] at hg
  rw [show t = f g * (r i)⁻¹ by rw [hg,mul_inv_cancel_right], eval_mul, eval_mul, h]

variable [Fintype ι]

theorem eval_sum_packet (hr : Function.Injective (fun i => (r i : H ⧸ f.range)))
    (v : ι → A.V) (i : ι) :
    A.eval f ho (r i)⁻¹ (∑ j, A.packet f ho hi (r j) (v j)) = v i := by
  rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _), eval_inv_packet]
  exact fun j _ h => eval_inv_packet_ne _ _ _ _ _ _ (hr.ne (Ne.symm h)) _

theorem sum_packet_of_reps (hr : Function.Bijective (fun i => (r i : H ⧸ f.range)))
    (x : (A.coind f ho).V) :
    ∑ i, A.packet f ho hi (r i) (A.eval f ho (r i)⁻¹ x) = x :=
  A.eval_ext_reps f ho r hr.surjective
    (eval_sum_packet A f ho hi r hr.injective (fun i => A.eval f ho (r i)⁻¹ x))

end Reps

omit [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] in
lemma bijective_out : Function.Bijective
    (fun t : H ⧸ f.range => (t.out : H ⧸ f.range)) := by
  rw [show (fun t : H ⧸ f.range => (t.out : H ⧸ f.range)) = id from funext Quotient.out_eq]
  exact Function.bijective_id

theorem sum_packet [Fintype (H ⧸ f.range)] (x : (A.coind f ho).V) :
    ∑ t : H ⧸ f.range, A.packet f ho hi t.out (A.eval f ho t.out⁻¹ x) = x :=
  sum_packet_of_reps _ _ _ _ _ (bijective_out f) _

include ho hi in
theorem atReps_surjective : Function.Surjective (A.atReps f) := by
  -- ho needed to have cosets finite
  have := finite_quotient_range f ho
  let := Fintype.ofFinite (H ⧸ f.range)
  intro v
  exact ⟨_, funext (eval_sum_packet A f ho hi _ (bijective_out f).injective v)⟩

def coindEquiv (hi : Function.Injective f) :
    (A.coind f ho).V ≃ₗ[k] ((H ⧸ f.range) → A.V) :=
  LinearEquiv.ofBijective (A.atReps f)
    ⟨A.atReps_injective f, A.atReps_surjective f ho hi⟩


include hi in
theorem dim_coind : (A.coind f ho).dim = f.range.index * A.dim := by
  have := finite_quotient_range f ho
  let := Fintype.ofFinite (H ⧸ f.range)
  rw [dim, (A.coindEquiv f ho hi).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_eq_nat_card]
  rfl

variable {V : Type} [AddCommGroup V] [Module k V]

theorem ext_packet {p q : (A.coind f ho).V →ₗ[k] V}
    (e : ∀ t v, p (A.packet f ho hi t v) = q (A.packet f ho hi t v)) : p = q := by
  have := finite_quotient_range f ho
  let := Fintype.ofFinite (H ⧸ f.range)
  refine LinearMap.ext fun x => ?_
  rw [← sum_packet A f ho hi x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun _ _ => e ..

/-- Push out of the induction, on the underlying vector spaces. -/
def fromCoind (d : H → A.V →ₗ[k] V) :
    (A.coind f ho).V →ₗ[k] V :=
  have := finite_quotient_range f ho
  letI := Fintype.ofFinite (H ⧸ f.range)
  ∑ t : H ⧸ f.range, d t.out ∘ₗ A.eval f ho t.out⁻¹


theorem fromCoind_packet (d : H → A.V →ₗ[k] V)
    (hd : ∀ t g v, d (t * f g) v = d t (A.ρ g v))
    (t : H) (v : A.V) :
    A.fromCoind f ho d (A.packet f ho hi t v) = d t v := by
  have := finite_quotient_range f ho
  let := Fintype.ofFinite (H ⧸ f.range)
  let s : H ⧸ f.range := t
  have e : (s.out : H ⧸ f.range) = s := s.out_eq
  unfold fromCoind
  rw [LinearMap.sum_apply, Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
  · obtain ⟨g,hg⟩ := (QuotientGroup.eq (b := t)).mp e
    rw [LinearMap.comp_apply, eval_packet, ← hg, eval_generator_apply, ← hd, hg,
      mul_inv_cancel_left]
  · intro a _ hn
    have ne : (a.out : H ⧸ f.range) ≠ (t : H ⧸ f.range) :=
      fun he => hn (a.out_eq.symm.trans he)
    rw [LinearMap.comp_apply, eval_inv_packet_ne _ _ _ _ _ _ ne, map_zero]

end Generator


section Left

def preGenerator (hi : Function.Injective f) :
    (A.coind f ho).Hom B →ₗ[k] A.Hom (B.comp f hc) where
  toFun p := (homComp _ _ f hc p).comp (A.coindUnit f ho hc hi)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ext_generator {p q : (A.coind f ho).Hom B}
    (e : ∀ v, p (A.generator f ho hi v) = q (A.generator f ho hi v)) :
    p = q := by
  refine IntertwiningMap.ext (A.ext_packet f ho hi (fun t v => ?_))
  change p ((A.coind f ho).ρ t (A.generator f ho hi v)) = q ((A.coind f ho).ρ t _)
  rw [p.map_rho, q.map_rho, e]

theorem preGenerator_surjective :
    Function.Surjective (A.preGenerator B f ho hc hi) := by
  intro p
  let d (t : H) : A.V →ₗ[k] B.V := B.ρ t ∘ₗ p.toLinearMap
  let F := A.fromCoind f ho d
  have hF (t : H) (v : A.V) : F (A.packet f ho hi t v) = B.ρ t (p v) :=
    A.fromCoind_packet f ho hi d (fun t g v => by
      change B.ρ (t * f g) (p v) = B.ρ t (p (A.ρ g v))
      rw [rho_mul_apply, p.map_rho]
      rfl) t v

  have hm (h : H) : F ∘ₗ (A.coind f ho).ρ h = B.ρ h ∘ₗ F := by
    apply A.ext_packet f ho hi
    intros
    rw [LinearMap.comp_apply, rho_packet, LinearMap.comp_apply, hF, hF, rho_mul_apply]
  refine ⟨⟨F,hm⟩, DFunLike.ext _ _ fun v => ?_⟩
  change F (A.generator f ho hi v) = p v
  have e := hF 1 v
  rw [packet, LinearMap.comp_apply, map_one, map_one] at e
  exact e

/-- Left adjunction, precomposition with the natural generator. -/
def homFromCoind (hi : Function.Injective f) :
    (A.coind f ho).Hom B ≃ₗ[k] A.Hom (B.comp f hc) :=
  LinearEquiv.ofBijective (A.preGenerator B f ho hc hi)
    ⟨fun _ _ h => A.ext_generator B f ho hi (DFunLike.congr_fun h),
     A.preGenerator_surjective B f ho hc hi⟩


end Left

end Artin

end OAI.NumberTheory.Transcendence
end
end

end

/-!
# Induction of Artin characters

Coset sum formula (also with arbitrary representatives).
Projection formula, transitivity, etc.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G H : Type} [Field k]
  [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] [CompactSpace H]
  (A : Artin k G) (B : Artin k H)
  (f : G →* H) (ho : IsOpenMap f) (hc : Continuous f)
  (hi : Function.Injective f)

include hi in
theorem character_coind_of_reps {ι : Type} [Fintype ι] (r : ι → H)
    (hr : Function.Bijective (fun i => (r i : H ⧸ f.range))) (h : H) :
    (A.coind f ho).character h =
      ∑ i, Function.extend f A.character 0 ((r i)⁻¹ * h * r i) := by
  rw [character_apply,
    trace_sum_of_resolution _ (fun i => A.packet f ho hi (r i))
      (fun i => A.eval f ho (r i)⁻¹) (A.sum_packet_of_reps f ho hi r hr)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq : A.eval f ho (r i)⁻¹ ∘ₗ (A.coind f ho).ρ h ∘ₗ A.packet f ho hi (r i) =
      Function.extend f A.ρ 0 ((r i)⁻¹ * h * r i) := by
    apply LinearMap.ext
    intro v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, eval_rho, eval_packet, eval_generator]
  rw [eq]
  generalize (r i)⁻¹ * h * r i = t
  by_cases e : t ∈ f.range
  · obtain ⟨g,rfl⟩ := e
    rw [hi.extend_apply, hi.extend_apply]
    rfl
  · rw [Function.extend_apply' _ _ _ e, Function.extend_apply' _ _ _ e]
    simp


include hi in
theorem character_coind [Fintype (H ⧸ f.range)] (h : H) :
    (A.coind f ho).character h =
      ∑ t : H ⧸ f.range, Function.extend f A.character 0 (t.out⁻¹ * h * t.out) :=
  character_coind_of_reps _ _ _ hi _ (bijective_out f) h

/-- Induced character as linear operation (on general functions,
use the fixed representatives). -/
def induce (ho : IsOpenMap f) : (G → k) →ₗ[k] (H → k) :=
  have := finite_quotient_range f ho
  letI := Fintype.ofFinite (H ⧸ f.range)
  {
    toFun := fun x h =>
      ∑ t : H ⧸ f.range, Function.extend f x 0 (t.out⁻¹ * h * t.out)
    map_add' x y := by
      have e := Function.extend_add f x y 0 0
      rw [zero_add] at e
      funext h
      simp only [e, Pi.add_apply, Finset.sum_add_distrib]
    map_smul' c x := by
      have e := Function.extend_smul c f x 0
      rw [smul_zero] at e
      funext h
      simp only [e, Pi.smul_apply, ← Finset.smul_sum, RingHom.id_apply] }

include hi in
theorem character_coind_eq :
    (A.coind f ho).character = induce f ho A.character := by
  have := finite_quotient_range f ho
  let := Fintype.ofFinite (H ⧸ f.range)
  exact funext (character_coind _ _ _ hi)


section Compact

variable [IsTopologicalGroup G] [CompactSpace G] [CharZero k]

/-- Left reciprocity on characters does not need injectivity. -/
theorem pair_coind : (A.coind f ho).pair B = A.pair (B.comp f hc) := by
  rw [pair_comm, pair_coind_right _ _ _ _ hc, pair_comm]

include hc

theorem character_coind_congr {A A' : Artin k G}
    (e : A.character = A'.character) :
    (A.coind f ho).character = (A'.coind f ho).character := by
  rw [character_eq_iff]
  intro i
  rw [mult, mult, pair_coind_right _ _ _ _ hc, pair_coind_right _ _ _ _ hc]
  exact pair_congr_right _ e

omit [CompactSpace G] in
theorem character_prod_coind (A' : Artin k G) :
    ((A.prod A').coind f ho).character =
      (A.coind f ho).character + (A'.coind f ho).character := by
  rw [← character_prod, character_eq_iff]
  intro i
  simp only [mult, pair_prod_right, pair_coind_right _ _ _ _ hc]

theorem isAdditive_character_coind :
    IsAdditive (fun A : Artin k G => (A.coind f ho).character) where
  base := by
    rw [← character_null, character_eq_iff]
    simp [mult, pair_coind_right _ _ _ _ hc]
  congr := character_coind_congr f ho hc
  prod _ _ := character_prod_coind _ f ho hc _


theorem character_tensor_coind :
    ((A.tensor (B.comp f hc)).coind f ho).character =
      ((A.coind f ho).tensor B).character := by
  rw [character_eq_iff]
  intro i
  rw [mult, mult, pair_comm, pair_comm i.rep,
    pair_coind _ _ _ _ hc, pair_tensor, pair_tensor, pair_coind _ _ _ _ hc]
  exact pair_congr_right _ (by ext; simp)

variable {I : Type} [Group I] [TopologicalSpace I] [IsTopologicalGroup I] [CompactSpace I]

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem character_coind_trans (g : H →* I) (hgo : IsOpenMap g) (hgc : Continuous g) :
    ((A.coind f ho).coind g hgo).character =
      (A.coind (g.comp f) (hgo.comp ho)).character := by
  rw [character_eq_iff]
  intro i
  rw [mult, mult, pair_coind_right _ _ _ _ hgc, pair_coind_right _ _ _ _ hc,
    pair_coind_right _ _ _ _ (show Continuous (g.comp f) from hgc.comp hc)]
  rfl

omit hc


theorem character_coind_id :
    (A.coind (MonoidHom.id G) IsOpenMap.id).character = A.character := by
  rw [character_eq_iff]
  intro i
  rw [mult, pair_coind_right _ _ _ _ (show Continuous (MonoidHom.id G) from continuous_id)]
  rfl


include hc in
omit [IsTopologicalGroup G] [CompactSpace G] in
theorem character_coind_comp_of_surjective (h : Function.Surjective f) :
    ((B.comp f hc).coind f ho).character = B.character := by
  rw [character_eq_iff]
  intro i
  rw [mult, pair_coind_right _ _ _ _ hc, pair_comp _ _ _ _ h]
  rfl


end Compact

/-- If a normal subgroup already acts trivially, so too after induction. -/
theorem le_ker_coind (N : Subgroup H) [hn : N.Normal]
    (h : N ≤ A.ρ.ker.map f) :
    N ≤ (A.coind f ho).ρ.ker := by
  intro n hx
  change (A.coind f ho).ρ _ = 1
  refine LinearMap.ext fun x => A.eval_ext f ho fun t => ?_
  obtain ⟨g,hg,e⟩ := h (hn.conj_mem n hx t)
  change A.ρ g = 1 at hg
  rw [eval_rho, show t*n = f g * t by rw [e,inv_mul_cancel_right], eval_mul,hg]
  rfl


end Artin

end OAI.NumberTheory.Transcendence
end
end

end

/-!
# Induction from open subgroups

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

variable [IsTopologicalGroup G] [CompactSpace G] {H : Subgroup G}
  (ho : IsOpen (H : Set G)) (W : Artin k H)

/-- Induction from an open subgroup. -/
abbrev fromOpen {H : Subgroup G} (W : Artin k H)
    (ho : IsOpen (H : Set G)) : Artin k G :=
  W.coind H.subtype ho.isOpenMap_subtype_val

variable (k) in
/-- Permutation module of an open subgroup. -/
abbrev perm {H : Subgroup G} (ho : IsOpen (H : Set G)) : Artin k G :=
  (triv k H).fromOpen ho

@[simp] theorem dim_fromOpen :
    (W.fromOpen ho).dim = H.index * W.dim := by
  simpa using W.dim_coind H.subtype ho.isOpenMap_subtype_val H.subtype_injective

/-- Equivariant maps from a permutation representation give subgroup invariants. -/
def homPerm : (perm k ho).Hom A ≃ₗ[k] (A.restrict H).ρ.invariants :=
  ((triv k H).homFromCoind A H.subtype ho.isOpenMap_subtype_val
      continuous_subtype_val H.subtype_injective).trans
    (A.restrict H).homTriv

theorem pair_perm :
    (perm k ho).pair A = Module.finrank k (A.restrict H).ρ.invariants :=
  (A.homPerm ho).finrank_eq

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem invariants_restrict_of_le_ker (h : H ≤ A.ρ.ker) :
    (A.restrict H).ρ.invariants = ⊤ := by
  apply top_unique
  intro x _ g
  exact DFunLike.congr_fun (show A.ρ g = 1 from h g.prop) x

theorem pair_perm_of_le_ker (h : H ≤ A.ρ.ker) :
    (perm k ho).pair A = A.dim := by
  rw [pair_perm, invariants_restrict_of_le_ker A h, finrank_top]
  rfl


open scoped Classical in
theorem character_fromOpen_of_reps {ι : Type} [Fintype ι] (r : ι → G)
    (hr : Function.Bijective (fun i => (r i : G ⧸ H))) (g : G) :
    (W.fromOpen ho).character g =
      ∑ i, if h : (r i)⁻¹ * g * r i ∈ H then W.character ⟨_,h⟩ else 0 := by
  have he : Function.Bijective (fun i => (r i : G ⧸ H.subtype.range)) := by
    rwa [Subgroup.range_subtype]
  erw [fromOpen, W.character_coind_of_reps _ _ H.subtype_injective r he]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  next h =>
    exact H.subtype_injective.extend_apply W.character 0 ⟨_,h⟩
  next h =>
    have : (r i)⁻¹ * g * r i ∉ H.subtype.range := by simpa using h
    exact Function.extend_apply' _ _ _ this

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem fixes_coset_iff (t : G ⧸ H) (g : G) :
    g • t = t ↔ t.out⁻¹ * g * t.out ∈ H := by
  have e : t = g • t ↔
      (t.out : G ⧸ H) = g • (t.out : G ⧸ H) := by
    rw [show (t.out : G ⧸ H) = t from t.out_eq]
  rw [eq_comm, e, mul_assoc]
  exact QuotientGroup.eq


open scoped Classical in
theorem character_fromOpen [Fintype (G ⧸ H)] (g : G) :
    (W.fromOpen ho).character g =
      ∑ t : G ⧸ H, if h : t.out⁻¹ * g * t.out ∈ H then W.character ⟨_,h⟩ else 0 := by
  exact character_fromOpen_of_reps _ _ _ (by
    rw [show (fun t : G ⧸ H => (t.out : G ⧸ H)) = id from funext Quotient.out_eq]
    exact Function.bijective_id) g

theorem character_perm (g : G) :
    (perm k ho).character g = Nat.card {t : G ⧸ H // g • t = t} := by
  classical
  have := H.quotient_finite_of_isOpen ho
  let := Fintype.ofFinite (G ⧸ H)
  rw [perm, character_fromOpen, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [← fixes_coset_iff]


theorem le_ker_fromOpen (N : Subgroup G) [N.Normal] (hn : N ≤ H)
    (hw : N.subgroupOf H ≤ W.ρ.ker) :
    N ≤ (W.fromOpen ho).ρ.ker :=
  W.le_ker_coind _ _ N (fun x hx => ⟨⟨x,hn hx⟩,hw hx,rfl⟩)

theorem le_ker_perm (N : Subgroup G) [N.Normal] (hn : N ≤ H) :
    N ≤ (perm k ho).ρ.ker :=
  le_ker_fromOpen ho _ N hn (fun _ _ => rfl)

/-- Constituents of the permutation representation of an open normal subgroup. -/
theorem mem_constituents_perm [CharZero k] [H.Normal] (i : Irr k G) :
    i ∈ (perm k ho).constituents ↔ H ≤ i.rep.ρ.ker := by
  rw [mem_constituents]
  constructor
  · intro h
    obtain ⟨f,hf⟩ := ((perm k ho).mult_pos_iff _).mp h
    exact (le_ker_perm ho H le_rfl).trans (ker_le_of_injective f hf)
  · intro h
    rw [mult,pair_comm,pair_perm_of_le_ker _ _ h]
    exact i.irred.dim_pos


end Artin

end OAI.NumberTheory.Transcendence
