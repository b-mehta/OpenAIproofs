module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Upper
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.LambertData

/-!
# Weight-normalized elliptic functions

`weierX`, `weierY` are ℘ and its derivative normalized with powers
of 2πi, so they admit the arithmetic Lambert series expansions.

Interface with modular q-expansions, joint holomorphicity.
-/

@[expose] public section
noncomputable section

open UpperHalfPlane CongruenceSubgroup PeriodPair
open scoped ComplexConjugate

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

local notation "ω" => tatePeriod

def weierX (τ : ℍ) (t : ℂ) : ℂ := (stdPair τ).weierstrassP t / ω ^ 2

def weierY (τ : ℍ) (t : ℂ) : ℂ := (stdPair τ).derivWeierstrassP t / ω ^ 3

/-- Analytic input. -/
class Weighted : Prop where
  analytic_X {τ : ℍ} {t : ℂ} (ht : t ∉ lat τ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => weierX (ofComplex p.1) p.2) ((τ : ℂ), t)
  analytic_Y {τ : ℍ} {t : ℂ} (ht : t ∉ lat τ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => weierY (ofComplex p.1) p.2) ((τ : ℂ), t)
  lambert : ∃ L : LambertData,
    ∀ (τ : ℍ) (t q u v : ℂ),
      Complex.exp (ω * (τ : ℂ)) = q → Complex.exp (ω * t) = u → u * v = q →
      LambertDomain q u → LambertDomain q v →
      t ∉ lat τ ∧ weierX τ t = L.X q u v ∧ weierY τ t = L.Y q u v

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
