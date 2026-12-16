module

public import OAI.NumberTheory.Transcendence.Curves.Integrals.Line
public import Mathlib.Algebra.Polynomial.Laurent

/-!
# Gm as a punctured line

Puncture at zero, with singleton index type. We consistently work with
the coordinate algebra of that punctured line; we also provide an
isomorphism with Laurent polynomials.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.GM

open Polynomial

variable (k : Type) [Field k]

def puncture : Unit ↪ k := ⟨fun _ => 0, Function.injective_of_subsingleton _⟩

@[simp] theorem puncture_apply (i) : puncture k i = 0 := rfl

abbrev line := poleLine (puncture k)

abbrev R := (line k).R

abbrev t : R k := (line k).t

@[simp] theorem d_eq : (line k).d = X := by
  have h : (Set.finite_range (puncture k)).toFinset = {0} := by ext; simp [eq_comm]
  simp only [line, poleLine, h, Line.punctured, Finset.prod_singleton, map_zero, sub_zero]

theorem isUnit_t : IsUnit (t k) := by
  have h := (line k).d_unit
  rwa [d_eq] at h

abbrev ω : KaehlerDifferential k (R k) := poleDlog (puncture k) ()

variable {k}

section
variable {M : Type*} [CommRing M] (ι : k →+* M)

def pt (z : M) (hz : IsUnit z) : Sol ι (R k) :=
  polePt (puncture k) ι z (by simpa using hz)

@[simp] theorem pt_t (z : M) (hz) : pt ι z hz (t k) = z := polePt_t ..

theorem ext {x y : Sol ι (R k)} (h : x (t k) = y (t k)) : x = y :=
  (line k).sol_ext h

end

@[simp] theorem val_ne_zero {ι : k →+* ℂ} (x : Sol ι (R k)) : x (t k) ≠ 0 :=
  ((isUnit_t k).map x).ne_zero

def base (k : Type) [Field k] : Sol (RingHom.id k) (R k) :=
  pt (RingHom.id k) 1 isUnit_one

@[simp] theorem base_t : (base k) (t k) = 1 := pt_t ..

variable {ι : k →+* ℂ} {x y : Sol ι (R k)}

open Complex

/-- A path with chosen logarithm. -/
def expPath (ℓ : ℂ) (h : exp ℓ = y (t k) / x (t k)) : Path x y where
  toFun s := pt ι (exp (ℓ * (s : ℝ)) * x (t k)) (by simp)
  continuous_toFun := by
    rw [(poleEquiv (puncture k) ι).isInducing.continuous_iff, continuous_induced_rng]
    simp only [Function.comp_def, poleEquiv_apply, pt_t]
    fun_prop
  source' := ext ι (by simp)
  target' := ext ι (by simp [h])

@[simp] theorem expPath_val (ℓ : ℂ) (h : exp ℓ = y (t k) / x (t k)) (s) :
    expPath ℓ h s (t k) = exp (ℓ * (s : ℝ)) * x (t k) :=
  pt_t _ _ (by simp)

theorem single_expPath (ℓ : ℂ) (h : exp ℓ = y (t k) / x (t k)) :
    iteratedIntegral ((Path.Homotopic.Quotient.mk (expPath ℓ h)).map (poleEquiv (puncture k) ι))
      [poleForm (poleMap (puncture k) ι) ()] = ℓ := by
  have H := single_pole_log (poleMap (puncture k) ι) ()
    ((expPath ℓ h).map (poleEquiv (puncture k) ι).continuous)
    (fun s => ℓ * (s : ℝ)) (by fun_prop) (by simp [poleEquiv_apply])
  simpa using! H

section
variable [CurveTopo]

attribute [local instance] analyticCurve

theorem regularWord_ω (γ : πpath x y) :
    regularWord γ [ω k] =
      iteratedIntegral (γ.map (poleEquiv (puncture k) ι))
        [poleForm (poleMap (puncture k) ι) ()] := by
  rw [iteratedIntegral_map _ _ (hol_poleEquiv (puncture k) ι)]
  simp only [regularWord, ω, List.map_cons, List.map_nil, oneForm_poleDlog]
  rfl

theorem regularWord_expPath (ℓ : ℂ) (h : exp ℓ = y (t k) / x (t k)) :
    regularWord (.mk (expPath ℓ h)) [ω k] = ℓ := by
  rw [regularWord_ω, single_expPath]

end

end OAI.NumberTheory.Transcendence.Curves.GM
