module

public import OAI.NumberTheory.Transcendence.Geo.An.HolFamily
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Models

/-!
# Holomorphic function germs

`HolOs x` is the local ring of germs of `HolAt` scalar functions on a plot
space. On complex manifolds this is the usual analytic local ring via charts.
We supply `holGerm x f` for total functions (only meaningful if `HolAt f x`),
representatives, substitution of germs, and the `HolRing` structure.
-/

@[expose] public section

noncomputable section

open Topology Filter

namespace OAI.NumberTheory.Transcendence.Analytic
open HolRing

variable {X Y Z : Type*} [TopologicalSpace X] [Plots X]
    [TopologicalSpace Y] [Plots Y] [TopologicalSpace Z] [Plots Z]

def holFamily (x : X) : HolRing.Family (fun _ => ℂ) x where
  allowed :=
    { carrier := {f | HolAt f x}
      mul_mem' := fun h g => RegAt.mul h g
      add_mem' := fun h g => RegAt.add h g
      algebraMap_mem' := fun _ => regAt_const }
  cont _ h := RegAt.continuousAt h
  op_mem f u h hf := by
    have hu : HolAt (fun y i => u i y) x := regAt_pi.mpr h
    change AnalyticAt ℂ f (fun i => u i x) at hf
    apply ((holAt_of_analyticAt hf).comp hu).congr
    filter_upwards [hu.continuousAt.tendsto.eventually hf.eventually_analyticAt] with _ hy
    exact (op_complex hy).symm

/-- Germs of holomorphic functions at a point of a plot space. -/
def HolOs (x : X) := (holFamily x).Stalk

variable {x : X}

instance : CommRing (HolOs x) := inferInstanceAs (CommRing (holFamily x).Stalk)
instance : Algebra ℂ (HolOs x) := inferInstanceAs (Algebra ℂ (holFamily x).Stalk)
instance : HolRing (HolOs x) := inferInstanceAs (HolRing (holFamily x).Stalk)
open scoped Classical in
/-- Germ represented by a holomorphic function near `x`. -/
def holGerm (x : X) (f : X → ℂ) : HolOs x :=
  if h : HolAt f x then (holFamily x).germ ⟨f, h⟩ else 0

variable {f g : X → ℂ}

theorem holGerm_of_holAt (h : HolAt f x) :
    holGerm x f = (holFamily x).germ ⟨f, h⟩ := dite_eq_left h

/-- A representative, chosen noncanonically. -/
def HolOs.rep (a : HolOs x) : X → ℂ := ((holFamily x).repr a).1

theorem HolOs.holAt_rep (a : HolOs x) : HolAt a.rep x := ((holFamily x).repr a).2

@[simp]
theorem HolOs.holGerm_rep (a : HolOs x) : holGerm x a.rep = a := by
  rw [holGerm_of_holAt a.holAt_rep]
  exact (holFamily x).germ_repr a

theorem holGerm_eq_iff (hf : HolAt f x) (hg : HolAt g x) :
    holGerm x f = holGerm x g ↔ f =ᶠ[𝓝 x] g := by
  rw [holGerm_of_holAt hf, holGerm_of_holAt hg]
  exact (holFamily x).germ_eq_iff

theorem holGerm_congr (h : f =ᶠ[𝓝 x] g) : holGerm x f = holGerm x g := by
  by_cases hf : HolAt f x
  · exact (holGerm_eq_iff hf (hf.congr h)).mpr h
  · have hg : ¬ HolAt g x := fun hg => hf (hg.congr h.symm)
    simp [holGerm, hf, hg]

theorem value_holGerm (hf : HolAt f x) : value (holGerm x f) = f x := by
  rw [holGerm_of_holAt hf]
  rfl

@[simp]
theorem holGerm_const (c : ℂ) : holGerm x (fun _ => c) = algebraMap ℂ _ c := by
  rw [holGerm_of_holAt regAt_const]
  exact (holFamily x).germ.commutes c

theorem holGerm_add (hf : HolAt f x) (hg : HolAt g x) :
    holGerm x (fun y => f y + g y) = holGerm x f + holGerm x g := by
  have h : HolAt (fun y => f y + g y) x := hf.add hg
  rw [holGerm_of_holAt h, holGerm_of_holAt hf, holGerm_of_holAt hg]
  exact map_add (holFamily x).germ ⟨f, hf⟩ ⟨g, hg⟩

theorem holGerm_mul (hf : HolAt f x) (hg : HolAt g x) :
    holGerm x (fun y => f y * g y) = holGerm x f * holGerm x g := by
  have h : HolAt (fun y => f y * g y) x := hf.mul hg
  rw [holGerm_of_holAt h, holGerm_of_holAt hf, holGerm_of_holAt hg]
  exact map_mul (holFamily x).germ ⟨f, hf⟩ ⟨g, hg⟩

end OAI.NumberTheory.Transcendence.Analytic
