module

public import OAI.NumberTheory.EffectiveVojta.HomogeneousPresentation
public import OAI.NumberTheory.EffectiveVojta.HeightGraphEquations
public import OAI.NumberTheory.EffectiveVojta.ContactCode.Exclusions

/-!
# Encoding homogeneous contact

`HomInput` uses guards for excluded places, graph equations for patch
transitions, local laws for the embedding, and homogeneous equations.
The general statement also allows other transition recipes. On the
standard patches of the contact embedding the identity recipe suffices.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}

variable {α : K} {a : Patch π} {e : ProjectiveEmbedding π}

open Primrec

-- Primcodable on nested products
set_option synthInstance.maxSize 512

namespace ContactCode

/-- Assemble the statement input. -/
@[expose] def homogeneous (gs : List Coeff) (r : Recipe) (B : List Poly) : ContactCode :=
  (gs, true, [(r, B)])

end ContactCode

variable [NumberField K] {D : Set X}

theorem HomogContact.presented (c : HomogContact π D)
    {gs : List Coeff} {r : Recipe} {B : List Poly}
    (hc : ContactCode.Covers α c.S gs)
    (hr : c.embedding.Presented α a r)
    (hB : B.map (fun p => p.val α c.embedding.n) = c.equations) :
    c.Presented α a (ContactCode.homogeneous gs r B) :=
  ⟨hc, rfl, _, _, rfl, hr, hB⟩

/-- Guards, embedding via other patches, homogeneous equations. -/
abbrev HomInput := List Coeff × Via × List Poly

namespace HomInput

@[expose] def Valid (c : HomogContact π D) (a : Patch π) (α : K) (i : HomInput) : Prop :=
  ContactCode.Covers α c.S i.1 ∧
  Via.Valid π (𝟙 X) a α c.embedding.j c.embedding.index i.2.1 ∧
  i.2.2.map (fun p => p.val α c.embedding.n) = c.equations

@[expose] def compile (n : ℕ) (i : HomInput) : ContactCode :=
  ContactCode.homogeneous i.1 (i.2.1.compile n) i.2.2

theorem Valid.sound {c : HomogContact π D} {i : HomInput} (h : Valid c a α i) :
    c.Presented α a (i.compile a.n) :=
  c.presented h.1
    (fun x hx => ⟨(h.2.1.eval_id x hx).1, fun _ hw => (h.2.1.eval_id x hx).2 hw⟩) h.2.2

theorem exists_valid [IsProper π] (c : HomogContact π D) (a : Patch π)
    {q : Coeff} (hα : q.Represents α) :
    ∃ i, Valid c a α i := by
  obtain ⟨gs, hgs⟩ := ContactCode.exists_covers α c.S
  obtain ⟨v, hv⟩ := Via.exists_valid π (𝟙 X) a (Category.id_comp π) hα
    c.embedding.j c.embedding.index
  obtain ⟨B, hB⟩ := (Poly.val_surjective hα _).list_map c.equations
  exact ⟨(gs, v, B), hgs, hv, hB⟩

end HomInput

end OAI.NumberTheory.EffectiveVojta
