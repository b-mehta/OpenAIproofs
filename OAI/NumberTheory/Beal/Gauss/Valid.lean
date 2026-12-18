module

public import OAI.NumberTheory.Beal.Cone.Leg
public import OAI.NumberTheory.Beal.Cone.Environment
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Defs
public import OAI.NumberTheory.Beal.Gauss.System
public import OAI.NumberTheory.Beal.Gauss.Integral
public import OAI.NumberTheory.Beal.Cone.PriceModel
public import OAI.NumberTheory.Transcendence.Tensor.Price
public import OAI.NumberTheory.Beal.Cone.Price
public import OAI.NumberTheory.Beal.Cone.AtSite
public import OAI.NumberTheory.Beal.Mean.Basic
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs

section
-- merged from OAI.NumberTheory.Beal.Gauss.Trial

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss

open OAI.NumberTheory.Transcendence.Arith Cone OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators

structure Trial (A ν X : Type) [Field A] where
  env : Env X
  tap : View Plane X
  S : Type
  idx : S → Type
  [finS : Fintype S]
  [finIdx : ∀ s, Finite (idx s)]
  site : S → Plane
  coeff : ∀ s, idx s → X → MvPolynomial ν A
  sep : ∀ x y, (∀ a, tap.rel a x y) → x = y
  unit : ∀ s, ∃ k, ∀ x, coeff s k x = 1
  integral : ∀ s k x, coeff s k x ∈ intPoly ν A

namespace Trial

attribute [instance] finS finIdx

variable {A B K ν X : Type} [Field A] [Field B] [Field K]
variable (T : Trial A ν X)

instance (s : T.S) : Nonempty (T.idx s) := (T.unit s).nonempty

def scale (g : ℝ) : Trial A ν X :=
  { T with
    site := fun s => g • T.site s
    tap := T.tap.map (g • ·)
    sep := fun x y h => T.sep x y (fun a => h (g • a) a rfl) }

def dim : ℝ := Real.log (Nat.card X) + ∑ s, Real.log (Nat.card (T.idx s))

/-- An archimedean bound on geometric mean over assignments and sign copies,
uniform on a torus; can vary with embedding of the base field. -/
def Arch [Fintype X] (i : K →+* A)
    (radius : (K →+* ℂ) → ν → ℝ) (M : (K →+* ℂ) → ℝ)
    {J : Type} [Fintype J] (sign : J → ν → Bool) : Prop :=
  ∀ (σ : A →+* ℂ) (z : ν → ℂ),
    (∀ v, ‖z v‖ = Real.exp (radius (σ.comp i) v)) →
    ∃ b : J → X → ℝ,
      (∀ j x (k : ∀ s, T.idx s),
        (∏ s, ‖MvPolynomial.eval₂Hom σ
          (fun v => if sign j v then -z v else z v) (T.coeff s (k s) x)‖) ≤ Real.exp (b j x)) ∧
      (𝔼 j, 𝔼 x, b j x) ≤ M (σ.comp i)

variable [Finite ν] (a : Arena A B) (p : PriceAt B) (w : ν → ℝ) (s : T.S)

def leg : Leg p.lab X :=
  Leg.span _ (fun k x => a.eval w (T.coeff s k x)) (by
    obtain ⟨k,hk⟩ := T.unit s
    apply Submodule.subset_span
    exact ⟨k, funext fun x => by dsimp only; rw [hk, map_one]; rfl⟩)

theorem gen_leg : (T.leg a p w s).Gen (fun k x => a.eval w (T.coeff s k x)) := rfl

end Trial
end OAI.NumberTheory.Beal.Gauss
end
end

end

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Transcendence.Arith Cone OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators

variable {K A B : Type} [Field K] [NumberField K] [Field A] [Field B] {i : K →+* A}
variable {ν X : Type} [Finite ν] [Finite X]

namespace Trial

variable (T : Trial A ν X) (a : Arena A B) (p : PriceAt B) (w : ν → ℝ)

def body : Body p.lab X :=
  Body.view p.lab T.tap + ∑ s, (T.leg a p w s).atSite (T.site s)

theorem body_sep : (T.body a p w).Sep :=
  (Body.sep_view (V := T.tap) (fun _ _ => T.sep _ _)).add_right _

def price : ℝ := (T.body a p w).cost T.env

end Trial

namespace System

def coldPrice (S : System i) (T : Trial A ν X) (w : ν → ℝ) :=
  T.price S.arena S.cold w

def loss (S : System i) (T : Trial A ν X) (w : ν → ℝ) {v t} (s : S.Ω v t) :=
  S.coldPrice T w - T.price S.arena (S.lab s) w

structure Valid (S : System i) : Prop where
  hom {ν X : Type} [Finite ν] [Finite X] [Nonempty X]
      (T : Trial A ν X) (w : ν → ℝ) {g : ℝ} (hg : 0 < g) :
    S.coldPrice (T.scale g) (g • w) = g * S.coldPrice T w
  nonneg {ν X : Type} [Finite ν] [Finite X] [Nonempty X]
      (T : Trial A ν X) (w) {v t} (ht : 0 < t) (s : S.Ω v t) :
    0 ≤ S.loss T w s
  bdd {ν X : Type} [Finite ν] [Finite X] [Nonempty X]
      (T : Trial A ν X) (w) (v) {t} (ht : 0 < t) :
    Mean.Bdd (S.loss T w : S.Ω v t → ℝ)
  bound {ν X : Type} [Finite ν] [Finite X] [Nonempty X] (T : Trial A ν X) (v) :
    ∃ C : ℝ, ∀ w, ∀ t, 0 < t → S.mean v t (S.loss T w) ≤ t * C
  pf {ν X : Type} [Finite ν] [Fintype X] [Nonempty X]
      (T : Trial A ν X) (w : ν → ℝ) (V : Finset (FinPlace K))
      {t} (ht : 0 < t)
      (M : (K →+* ℂ) → ℝ) (w₁ w₂ : (K →+* ℂ) → ν → ℝ)
      (q : ℝ) (hq : 0 ≤ q)
      {J : Type} [Fintype J] [Nonempty J] (sign : J → ν → Bool)
      (h : T.Arch i
        (fun σ j => (w₁ σ j - w j + q * (w₂ σ j - w j)) / t) M sign) :
    ∑ v ∈ V, v.place.weight * S.mean v t (S.loss T w) ≤
      𝔼 σ, (t * (M σ + T.dim)
        + (S.coldPrice T (w₁ σ) - S.coldPrice T w)
        + q * (S.coldPrice T (w₂ σ) - S.coldPrice T w))

end System

def Existence : Prop :=
  ∀ {K A : Type} [Field K] [NumberField K]
    [Field A] [CharZero A] [IsAlgClosed A] [Algebra.IsAlgebraic ℚ A] (i : K →+* A),
    ∃ S : System i, S.Valid

end OAI.NumberTheory.Beal.Gauss
