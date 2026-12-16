module

public import OAI.NumberTheory.ABC.Count.Statement
public import Mathlib.FieldTheory.Perfect

/-!
# Simultaneous vanishing in Witt coordinates: stability and targets

§§3.2 and 3.4 of “Witt jets, the abc conjecture, and uniform heights on marked curves”.

* `StabilityLemma` is the loss estimate for divisibility under translation.
* `TargetLemma` is the form of `wit:target` needed in §4. Together with
  `StabilityLemma`, it gives simultaneous vanishing on power jets and
  nonvanishing at almost any desired target.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Vanishing
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count MvPolynomial Filter

/-- Translation of a power, expressed via a weight on substituted variables.

For example take independent Witt variables `G`, `Z`, `Δ`, `Y` and weight charging only
* 1 for the base of `G`,
* `e*s*p^j` for slot `j` of `Δ`.

Then `Low w b` on the result says that through Δ-weight `d`, divisibility in the base of G has
order ≥ `b - e*s*d`. We use `e*s` instead of `e+s-1`, which suffices. -/
def StabilityLemma : Prop :=
  ∀ {p s : ℕ} [Fact p.Prime] [NeZero s] {R σ : Type} [CommRing R] [CharP R p]
    {w : σ → ℝ}, (∀ i, 0 ≤ w i) →
    ∀ {e : ℕ}, 0 < e → e < p →
    ∀ {b : ℝ} {f : WP (Fin 2) s R}, Low xBase b (powX p e f) →
    ∀ {G Z Δ Y : W p s (MvPolynomial σ R)}, Low w 1 (W.base G) → WLow w (e*s) Δ →
    Low w b (waeval ![G^e * Z + Δ, Y] f)

section
variable {s : ℕ} [NeZero s] {R ι : Type*} [CommRing R]

/-- Directional properties of the target polynomial, stated *after* pullback to that
direction's coordinate system. Compared to `Strong`, the allowances have loosened
to pay for differentiation (and we keep only exponents `e<p`).

Given the second condition, stability gives the order
`((e-1)/2 - 2*ε*e)*D` through Δ-weight `ε*D/(2*s)`. -/
def DirGood (p : ℕ) [Fact p.Prime] (ε D : ℝ) (f : WP (Fin 2) s R) : Prop :=
  Low (xWt p) ((1/2 - ε) * D) f ∧ ∀ e : ℕ, 0 < e → e < p →
    Low xBase ((((e : ℝ) - 1)/2 - (3/2) * ε * e) * D) (powX p e f)

/-- Overall degree and directional properties of target polynomial. -/
def TargetGood {p : ℕ} [Fact p.Prime] (ε D : ℝ)
    (c : ι → Matrix (Fin 2) (Fin 2) (W p s R)) (f : WP (Fin 2) s R) : Prop :=
  Deg (wt p) D f ∧ ∀ i, DirGood p ε D (pull (c i) f)
end

end OAI.NumberTheory.ABC.Vanishing
