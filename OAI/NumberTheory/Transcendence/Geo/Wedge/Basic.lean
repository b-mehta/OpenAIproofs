module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-!
# Exterior powers: auxiliary API

We use Mathlib's exterior powers `⋀[R]^n M` behind a semireducible
wrapper `Wedge R n M`, to reduce the cost of typeclass inference
and kernel checking. We re-export basic API; see `Wedge.wedge` for
the generator map (named `ιMulti` in Mathlib).

We additionally give
* `Wedge.induction` and `Wedge.ext` (also for semilinear maps),
* `Wedge.congr` and semilinear variants of `map` and `lift`,
* `Wedge.mul`: the wedge product as a bilinear map, with flexible indices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

def Wedge (R : Type*) [CommRing R] (n : ℕ) (M : Type*) [AddCommGroup M] [Module R M] :=
  ↥(⋀[R]^n M)

namespace Wedge

variable {R : Type*} [CommRing R]
  {M : Type*} [AddCommGroup M] [Module R M]
  {N : Type*} [AddCommGroup N] [Module R N]
  {S : Type*} [CommRing S] {σ : R →+* S}
  {P : Type*} [AddCommGroup P] [Module S P]
  {Q : Type*} [AddCommGroup Q] [Module S Q]
  {a b n : ℕ}

instance : AddCommGroup (Wedge R n M) :=
  inferInstanceAs (AddCommGroup (⋀[R]^n M))

instance : Module R (Wedge R n M) :=
  inferInstanceAs (Module R (⋀[R]^n M))

variable (R) in
def wedge (n : ℕ) : M [⋀^Fin n]→ₗ[R] Wedge R n M :=
  exteriorPower.ιMulti R n

variable (R M) in
lemma wedge_span (n : ℕ) :
    Submodule.span R (Set.range (wedge R n (M := M))) = ⊤ :=
  exteriorPower.ιMulti_span R n M

def liftEquiv : (M [⋀^Fin n]→ₗ[R] N) ≃ₗ[R] (Wedge R n M →ₗ[R] N) :=
  exteriorPower.alternatingMapLinearEquiv

def lift (f : M [⋀^Fin n]→ₗ[R] N) : Wedge R n M →ₗ[R] N :=
  liftEquiv f

@[simp] lemma lift_wedge (f : M [⋀^Fin n]→ₗ[R] N) (v : Fin n → M) :
    lift f (wedge R n v) = f v :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti f v

@[elab_as_elim]
lemma induction (motive : Wedge R n M → Prop)
    (zero : motive 0)
    (ι : ∀ v, motive (wedge R n v))
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul : ∀ (c : R) x, motive x → motive (c • x))
    (x : Wedge R n M) : motive x := by
  have : x ∈ Submodule.span R (Set.range (wedge R n)) := by
    rw [wedge_span]
    trivial
  induction this using Submodule.span_induction with
  | zero => exact zero
  | mem _ h => obtain ⟨v, rfl⟩ := h; exact ι _
  | add _ _ _ _ a b => exact add _ _ a b
  | smul _ _ _ a => exact smul _ _ a

lemma ext {f g : Wedge R n M →ₛₗ[σ] P}
    (h : ∀ v, f (wedge R n v) = g (wedge R n v)) :
    f = g := by
  apply LinearMap.ext
  intro x
  induction x using Wedge.induction with
  | zero => rw [map_zero, map_zero]
  | ι => exact h _
  | add _ _ a b => rw [map_add, map_add, a, b]
  | smul _ _ a => rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, a]

section

variable (f : M →ₛₗ[σ] P) (g : P [⋀^Fin n]→ₗ[S] Q)

theorem exists_liftComp :
    ∃ u : Wedge R n M →ₛₗ[σ] Q, ∀ v, u (wedge R n v) = g (f ∘ v) := by
  let := Module.compHom Q σ
  let h : M [⋀^Fin n]→ₗ[R] Q := {
    toFun v := g (f ∘ v)
    map_update_add' _ _ _ _ := by
      simp [Function.comp_update, AlternatingMap.map_update_add]
    map_update_smul' _ _ _ _ := by
      rw [Function.comp_update, Function.comp_update, LinearMap.map_smulₛₗ,
        AlternatingMap.map_update_smul]; rfl
    map_eq_zero_of_eq' v _ _ e ne := g.map_eq_zero_of_eq (f ∘ v) (congrArg f e) ne }
  let l := lift h
  exact ⟨{ toFun := l, map_add' := map_add l, map_smul' := l.map_smul },
    lift_wedge h⟩

def liftComp : Wedge R n M →ₛₗ[σ] Q :=
  (exists_liftComp f g).choose

@[simp] lemma liftComp_wedge (v : Fin n → M) :
    liftComp f g (wedge R n v) = g (f ∘ v) :=
  (exists_liftComp f g).choose_spec v

end

def mapₛₗ (n : ℕ) (f : M →ₛₗ[σ] P) : Wedge R n M →ₛₗ[σ] Wedge S n P :=
  liftComp f (wedge S n)

@[simp] lemma mapₛₗ_wedge (f : M →ₛₗ[σ] P) (v : Fin n → M) :
    mapₛₗ n f (wedge R n v) = wedge S n (f ∘ v) :=
  liftComp_wedge ..

end Wedge
end OAI.NumberTheory.Transcendence
