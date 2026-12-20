module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Basic
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.PriceImage
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.PriceLaws

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Singleton

/-!
# Singleton convention

Adapted from TensorPrice/Labels, colocation and empty sites.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

lemma res_lone {K S : Type} [Field K] [Subsingleton S]
    {x : Obj K S} (hx : x ≠ 0) (y : Obj K S) :
    x.Res y := by
  obtain ⟨r,rfl⟩ := y.exists_rep
  rcases isEmpty_or_nonempty S with _ | ⟨⟨a⟩⟩
  · by_cases hz : r.obj = 0
    · rw [hz]; exact .zero x
    obtain ⟨i,_⟩ := r.exists_ne hz
    exact .pure hx ((r.lay.pure_const (r.val i)).congr (fun _ =>
      congrArg r.val (r.lay.separate (by simp))))
  · have h : r.lay.At a r.val :=
      fun _ _ e => congrArg r.val (r.lay.separate (fun b => Subsingleton.elim a b ▸ e))
    exact .pure hx h.pure

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end

end

/-!
# From finite prices to all placements

In particular, for ordinary prices, we can work directly in the
TensorPrice API by first extending the field beyond number fields.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

variable {K F S T : Type} [Field K] [Field F]

/-- A lift through a field extension. -/
def PriceLift (σ : K →+* F) (p : Obj K S → ℝ) (q : Price F S) : Prop :=
  ∀ x, q (Obj.base σ x) = p x

lemma PriceLift.d {σ : K →+* F} {p : Obj K S → ℝ} {q : Price F S} (h : PriceLift σ p q)
    (a b : S) :
    q.d a b = p (Raw.edge K a b (Fin 2)).obj := by
  rw [← h,← Raw.base_obj,Raw.base_edge]; rfl

lemma PriceLift.width {σ : K →+* F} {p : Obj K S → ℝ} {q : Price F S} (h : PriceLift σ p q)
    {I : Type} [Finite I] (f : I → S) :
    q.width f = p (Raw.label K f (Fin 2)).obj := by
  rw [← h,← Raw.base_obj,Raw.base_label]; rfl

/-- Finite to global (adapted from `TensorPrice.extend_field`). -/
lemma lift_global (σ : K →+* F) (p : Obj K S → ℝ)
    (h : ∀ s : Finset S, ∃ q,
      PriceLift σ (fun x => p (Obj.map (Subtype.val : s → S) x)) q) :
    ∃ q, PriceLift σ p q := by
  let C (s : Finset S) : Set (Price F S) :=
    {q | ∀ x, x.supp ⊆ (s : Set S) → q (Obj.base σ x) = p x}
  have closed (s) : IsClosed (C s) := by
    simp only [C,Set.ofPred_forall]
    exact isClosed_iInter (fun _ => isClosed_iInter (fun _ =>
      isClosed_eq (Price.continuous_eval _) continuous_const))
  have mono : Antitone C := fun _ _ g _ hq x hx => hq x (hx.trans g)
  let D (a b : S) := p (Raw.edge K a b (Fin 2)).obj
  have step (s : Finset S) (f : S → s)
      (e : Set.EqOn (Subtype.val ∘ f) id s) :
      ∃ q ∈ C s, ∀ a ∈ s, ∀ b ∈ s, q.d a b = D a b := by
    obtain ⟨v,hv⟩ := h s
    refine ⟨v.pull f, ?_, fun a ha b hb => ?_⟩
    · intro x hx
      rw [Price.pull_apply, Obj.map_base, hv]
      dsimp only
      rw [Obj.map_map,
        Obj.map_congr (e.mono hx), Obj.map_id]
    · rw [Price.d_pull, hv.d,← Raw.map_obj,Raw.map_edge]
      exact congrArg₂ D (e ha) (e hb)
  cases isEmpty_or_nonempty S
  · obtain ⟨q,hq,_⟩ := step ∅ isEmptyElim (fun x => isEmptyElim x)
    exact ⟨q,fun x => hq x (fun {a} => isEmptyElim a)⟩
  obtain ⟨q,_,hq⟩ := glue D C closed mono (by
    intro s _
    exact step s (fun a => if ha : a ∈ s then ⟨a,ha⟩ else Classical.ofNonempty)
      (fun _ ha => by simp [Finset.mem_coe.mp ha]))
  exact ⟨q,fun x => hq x.finite_supp.toFinset x (by simp)⟩

lemma lift_zero (σ : K →+* F) (p : Obj K S → ℝ) (h : ∀ x, p x = 0) :
    ∃ q, PriceLift σ p q := ⟨0, fun x => (h x).symm⟩

lemma lift_scaled (σ : K →+* F)
    (φ : Point K S) (a : ℝ) (ha : 0 ≤ a) {p : Obj K S → ℝ}
    (hp : ∀ x, p x = a * Real.logb 2 (φ x))
    (q : Price F S) (hq : ∀ x, q.ρ (Obj.base σ x) = φ x) :
    ∃ r, PriceLift σ p r := by
  refine ⟨q.scale a ha,fun x => ?_⟩
  rw [Price.scale_apply,hp,← hq,Full.log]

lemma price_id {p : Obj K S → ℝ} (h : ∃ q, PriceLift (RingHom.id K) p q) : IsPrice p := by
  obtain ⟨q,hq⟩ := h
  rw [show p = (q : Obj K S → ℝ) by funext; rw [← hq,base_id]]
  exact q.spec

lemma scaled_lone [Subsingleton S] (p : Obj K S → ℝ) :
    Scaled p ↔ ∀ x, p x = 0 := by
  refine ⟨?_,Or.inl⟩
  rintro (g|⟨φ,a,_,g⟩) x
  · exact g x
  rw [g]
  by_cases z : x = 0
  · simp [z,φ.2.zero]
  rw [show φ x = φ 1 from le_antisymm (φ.res (res_lone one_ne_zero x)) (φ.res (res_lone z 1)),
    φ.2.one,Real.logb_one,mul_zero]

lemma Scaled.base (σ : K →+* F) {p : Obj F S → ℝ} (h : Scaled p) :
    Scaled (fun x => p (Obj.base σ x)) := by
  rcases h with g | ⟨φ,a,ha,g⟩
  · exact Or.inl (fun _ => g _)
  exact Or.inr ⟨φ.base σ,a,ha,fun _ => g _⟩

lemma Scaled.lift [Finite S] (σ : K →+* F) (nf : ¬ NumberField F)
    {p : Obj K S → ℝ} (h : Scaled p) :
    ∃ q, PriceLift σ p q := by
  cases isEmpty_or_nonempty S
  · exact lift_zero σ p ((scaled_lone p).mp h)
  rcases h with g | ⟨φ,a,ha,g⟩
  · exact lift_zero σ p g
  obtain ⟨q,_,hq⟩ := Full.priced_nf σ nf φ
  exact lift_scaled σ φ a ha.le g q hq

lemma IsRates.lift (σ : K →+* F) (nf : ¬ NumberField F)
    {p : Obj K S → ℝ} (h : IsRates p) :
    ∃ q, PriceLift σ p q :=
  lift_global σ p (fun s => (h s).lift σ nf)

lemma Rates.big (p : Rates K S) :
    ∃ (E : Type) (_ : Field E) (σ : K →+* E) (_ : ¬ NumberField E)
      (_ : Infinite E) (q : Price E S),
      PriceLift σ (p : Obj K S → ℝ) q := by
  obtain ⟨E,_,σ,nf,ie⟩ := exists_big K
  exact ⟨E,_,σ,nf,ie,p.2.lift σ nf⟩

lemma IsRates.base (σ : K →+* F) {p : Obj F S → ℝ} (h : IsRates p) :
    IsRates (fun x => p (Obj.base σ x)) := by
  intro s
  simp_rw [← Obj.map_base]
  exact (h s).base σ

theorem priceCorrespondence : PriceCorrespondence where
  rates := Full.rates
  price h p := price_id (p.2.lift _ h)

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
