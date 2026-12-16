module

public import OAI.NumberTheory.EffectiveVojta.IntermediatePatches

/-!
# Transitions between coordinate patches

Graph equations give exact partial transitions on field points. Composing with these
transitions combines lifts on a cover into a single lift to a chosen patch. The proofs
use the methods of `HeightGraphEquations` and `ModelContactEncoding`.
-/

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta

open AlgebraicGeometry CategoryTheory

variable {K : Type} [Field K] {X Y : Scheme.{0}} {π : X ⟶ Sp K} {ρ : Y ⟶ Sp K}

/-- Transition recipe: given coordinates in the first patch, emits precisely
the coordinates in the second patch (if the point is there). -/
def Patch.Transition (a b : Patch π) (α : K) (r : Recipe) : Prop :=
  ∀ {F : Type} [Field F] (x : X.pt F), x.support ∈ a.U →
    ∀ ys : List F, ys ∈ r.eval ((π.pt x).toRingHom α) (a.coord x) ↔
      x.support ∈ b.U ∧ ys = b.coord x

namespace Routes

/-- Exact lift recipe: emits precisely the target coordinates, where applicable. -/
def Exact (f : Y ⟶ X) (a : Patch π) (α : K) (b : Patch ρ) (r : Recipe) : Prop :=
  ∀ {F : Type} [Field F] (y : Y.pt F), (f.pt y).support ∈ a.U →
    ∀ ys : List F, ys ∈ r.eval ((π.pt (f.pt y)).toRingHom α) (a.coord (f.pt y)) ↔
      y.support ∈ b.U ∧ ys = b.coord y

variable {a : Patch π} {b : Patch ρ} {f : Y ⟶ X} {α : K} {r : Recipe}

theorem exact_id_iff {b : Patch π} :
    Exact (𝟙 X) a α b r ↔ a.Transition b α r := by
  simp only [Exact, Scheme.pt.pt_id, Patch.Transition]

end Routes

theorem GraphEqs.transition {a b : Patch π} {α : K} {E : List Poly}
    (h : GraphEqs a b (𝟙 X) α E) :
    a.Transition b α (Recipe.graph a.n b.n E) :=
  Routes.exact_id_iff.mp (fun y hy => h.eval (fun _ _ _ he => by simpa using he) y hy)

end OAI.NumberTheory.EffectiveVojta
