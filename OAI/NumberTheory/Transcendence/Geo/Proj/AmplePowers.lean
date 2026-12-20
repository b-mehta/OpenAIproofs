module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Ample
import OAI.NumberTheory.Transcendence.Geo.Proj.LineExtension

/-!
# Powers of ample line bundles

Basis of opens, immersion pullback, very ample powers.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.LineBundle

open Filter Topology

theorem eventually_of_progressions {p : ℕ → Prop} {d : ℕ} (hd : 0 < d)
    (h : ∀ r : ℕ, ∀ᶠ n in atTop, p (d*n+r)) :
    ∀ᶠ n in atTop, p n := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp (eventually_all.mpr fun r : Fin d => h r)
  filter_upwards [eventually_ge_atTop (k*d)] with n hn
  simpa [Nat.div_add_mod] using hk (n/d) ((Nat.le_div_iff_mul_le hd).mpr hn)
    ⟨n % d, Nat.mod_lt n hd⟩

theorem eventually_of_add {p : ℕ → Prop} (k : ℕ)
    (h : ∀ᶠ n in atTop, p (k+n)) :
    ∀ᶠ n in atTop, p n := by
  obtain ⟨m, h⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (k+m)] with n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ n by omega)
  exact h j (by omega)


variable {X Y S : Scheme.{0}} {L : X.Line}

variable {f : X ⟶ S}

/-! ## Very ample powers -/

end OAI.NumberTheory.Transcendence.LineBundle
