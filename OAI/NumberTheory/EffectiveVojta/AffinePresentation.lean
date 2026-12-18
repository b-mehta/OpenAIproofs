module

public import OAI.NumberTheory.EffectiveVojta.IntermediatePatches
import OAI.NumberTheory.EffectiveVojta.InterpretingHeights
import OAI.NumberTheory.Transcendence.Geo.Proj.VectorLine
public import OAI.NumberTheory.EffectiveVojta.HeightPresentation
public import OAI.NumberTheory.Transcendence.Geo.Proj.Vector
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.Basic
public import OAI.NumberTheory.Transcendence.Geo.Point.AChart
public import OAI.NumberTheory.EffectiveVojta.HeightGraphEquations
import OAI.NumberTheory.EffectiveVojta.UniqueLift
public import OAI.NumberTheory.EffectiveVojta.HeightRecipes
public import OAI.NumberTheory.EffectiveVojta.HomogeneousPresentation
public import OAI.NumberTheory.EffectiveVojta.ContactCode.Exclusions
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import OAI.NumberTheory.EffectiveVojta.Patch.PrincipalOpens
import OAI.NumberTheory.Vojta.Geometry.Counting.ContactIndicator
public import OAI.NumberTheory.EffectiveVojta.Problem.PatchEncoding
import OAI.NumberTheory.EffectiveVojta.ProjectiveSetup
import OAI.NumberTheory.Transcendence.Eff.External

section
-- merged from OAI.NumberTheory.EffectiveVojta.ChartTransitions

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
end

end

section
-- merged from OAI.NumberTheory.EffectiveVojta.ProjectiveHeights

/-!
# Projective interpretation of heights

The generating sections determine a unique map to projective space by
their values on points over local rings. Local tuples defining this map
give a recipe for the height.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open PSpace (Rep)

namespace OAI.NumberTheory.EffectiveVojta

variable {Y : Scheme.{0}}

namespace Generator
variable (G : Generator Y)

/-- The morphism defined by the generating sections. -/
@[expose] def Defines (j : Y ⟶ PSpace (Fin G.n)) : Prop :=
  ∀ {R : Type} [CommRing R] [IsLocalRing R] (y : Y.pt R) (v),
    Rep (j.pt y) v ↔ List.ofFn v ∈ G.valueLists y

theorem existsUnique_defines : ∃! j, G.Defines j := by
  obtain ⟨L, ⟨e⟩⟩ := isLine_iff_exists_representation.mp G.line
  obtain ⟨j, hj⟩ := PSpace.exists_hom (G.generates e)
  have h : G.Defines j := by
    intro R _ _ y v
    rw [G.valueLists_eq e]
    constructor
    · intro hv
      obtain ⟨u, rfl⟩ := (hj.rep y).exists_unit_smul hv
      exact ⟨u, rfl⟩
    · rintro ⟨u, hu⟩
      rw [List.ofFn_injective hu]
      exact (hj.rep y).unit_smul u
  refine ⟨j, h, fun k hk => ?_⟩
  exact k.ext_ptOs j fun y =>
    let rep := hj.rep (Y.ptOs y)
    ((hk _ _).mpr ((h _ _).mp rep)).unique rep

def map : Y ⟶ PSpace (Fin G.n) :=
  G.existsUnique_defines.exists.choose

theorem defines : G.Defines G.map :=
  G.existsUnique_defines.exists.choose_spec

end Generator

end OAI.NumberTheory.EffectiveVojta
end
end

end

section
-- merged from OAI.NumberTheory.EffectiveVojta.HeightEncoding

/-!
# Encoding heights from graph equations and local sections

Each of the two line bundles is presented by a pair of generating
systems. For each system, `Via.Valid` uses a cover of the preimage of
the source patch, graph equations for the lift, and tuples presenting
the projective map. `ViaHeight` combines the data for a pair. Conversion
to the height code is primitive recursive.

These presentations exist for each source patch. For the identity
modification one may give the tuples directly on that patch.
`Routes.Valid.realizes` also allows local recipes for the lift.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

variable {X Y : Scheme.{0}} {K : Type} [Field K] {π : X ⟶ Sp K}
variable {f : Y ⟶ X} {a : Patch π} {α : K} {G : Generator Y}

theorem Routes.Valid.realizes {ρ : Y ⟶ Sp K} {R}
    (h : Routes.Valid f a α (fun b : Patch ρ => LocalLaws b α G.map (Equiv.refl _)) R)
    (hf : f ≫ π = ρ) :
    G.Realizes f a α (Routes.compile a.n R) := by
  intro F _ _ y hπ hx
  have hv := h.rep hf y hx
  rw [hπ, Sp.toRingHom_pt] at hv
  refine ⟨hv.1, fun v h => ?_⟩
  obtain ⟨u, hu, rfl⟩ := hv.2 h
  exact (G.defines y u).mp hu

theorem Via.Valid.realizes {v}
    (h : Via.Valid (f ≫ π) f a α G.map (Equiv.refl _) v)
    (hi : IsIso (f ∣_ a.U)) :
    G.Realizes f a α (Via.compile a.n v) :=
  (h.routes fun y _ hy he => (existsUnique_lift hi (f.pt y) hy).unique rfl he.symm).realizes rfl

abbrev ViaHeight := Via × Via

namespace ViaHeight

variable {L : Y.Modules}

def Valid (P : Presentation L) (f : Y ⟶ X) (a : Patch π) (α : K) (v : ViaHeight) : Prop :=
  Via.Valid (f ≫ π) f a α P.pos.map (Equiv.refl _) v.1 ∧
  Via.Valid (f ≫ π) f a α P.neg.map (Equiv.refl _) v.2

def compile (n : ℕ) (v : ViaHeight) : HeightCode :=
  (Via.compile n v.1, Via.compile n v.2)

-- Large product
theorem Valid.realizes {P : Presentation L} {v}
    (h : Valid P f a α v) (hi : IsIso (f ∣_ a.U)) :
    P.Realizes f a α (compile a.n v) :=
  ⟨h.1.realizes hi, h.2.realizes hi⟩

theorem exists_valid [NumberField K] (P : Presentation L) (f : Y ⟶ X) (a : Patch π)
    [IsSeparated π] [LocallyOfFiniteType (f ≫ π)] [QuasiCompact (f ≫ π)]
    {q : Coeff} (hα : q.Represents α) :
    ∃ v, Valid P f a α v := by
  obtain ⟨v, hv⟩ := Via.exists_valid _ f a rfl hα P.pos.map (Equiv.refl _)
  obtain ⟨w, hw⟩ := Via.exists_valid _ f a rfl hα P.neg.map (Equiv.refl _)
  exact ⟨(v, w), hv, hw⟩

end ViaHeight

end OAI.NumberTheory.EffectiveVojta
end

end

section
-- merged from OAI.NumberTheory.EffectiveVojta.HomogeneousContactEncoding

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
end
end

end

section
-- merged from OAI.NumberTheory.EffectiveVojta.ModelContactEncoding

/-!
# Encoding contact data from a model

The model input uses the same field element codes throughout, including
for coefficients in the ring of S-integers. It consists of

* A list of generators for the excluded primes, flattened to one list of field elements.
* An affine cover of the model with coordinates generating each patch ring over the S-integers.
* Graph equations for the identification of generic fibres. Coordinates on the source patch
  come first, followed by those on the model patch. Include patch equations where needed.
* Equations on each model patch for the support of the closed subscheme.

The conversion from `ModelInput` to `ContactCode` is primitive recursive.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta.Geometry

namespace OAI.NumberTheory.EffectiveVojta

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
  {π : X ⟶ Sp k} {D : Set X}

namespace ModelContact

variable (m : ModelContact π D)

/-- Equations in the encoding (as used by `ChartAt`). -/
def EncodesTarget (q : Patch m.model) (α : k) (ps : List Poly) : Prop :=
  ∃ B, m.Equations q B ∧ ps.map (Poly.val · α q.n) =
    B.map (MvPolynomial.map (countingBase m.S).val.toRingHom)

theorem exists_encodesTarget (q : Patch m.model) {α : k} {k₀ : Coeff}
    (hα : k₀.Represents α) : ∃ ps, m.EncodesTarget q α ps := by
  have := countingBase_finiteType m.S
  have : IsNoetherianRing (countingBase m.S) :=
    Algebra.FiniteType.isNoetherianRing ℤ _
  have := QuasiCompact.compactSpace_of_compactSpace m.model
  have := LocallyOfFiniteType.isLocallyNoetherian m.model
  have : AlgebraicGeometry.IsNoetherian m.Y := {}
  obtain ⟨B, hB⟩ := q.exists_equations m.target m.closed
  obtain ⟨ps, e⟩ := (Poly.val_surjective hα q.n).list_map
    (B.map (MvPolynomial.map (countingBase m.S).val.toRingHom))
  exact ⟨ps, B, hB, e⟩

/-- The model graph is simply a chart transition **in X** from the
source patch to the generic fibre of a model patch.  For instance, if using
`ContactCode` directly with local data in place of graph equations,
`Routes.Valid.transition` applies: route into some intermediate patch
and then follow the transition to this one. -/
theorem graph_iff_transition (a : Patch π) (q : Patch m.model) (α : k) (r : Recipe) :
    m.Graph α a q r ↔ a.Transition (q.pullback m.pb) α r := by
  simp only [Graph, Scheme.pt.support_pt, Patch.Transition, q.pullback_coord]
  rfl

end ModelContact

/-- Model data: exclusion guards; list (for each chart): ((arity,
graph equations), target equations). -/
abbrev ModelInput := List Coeff × List ((ℕ × List Poly) × List Poly)

namespace ModelInput

abbrev Piece := (ℕ × List Poly) × List Poly

def Piece.Valid (m : ModelContact π D) (a : Patch π) (α : k)
    (q : Patch m.model) (p : Piece) : Prop :=
  p.1.1 = q.n ∧ GraphEqs a (q.pullback m.pb) (𝟙 X) α p.1.2 ∧
    m.EncodesTarget q α p.2

/-- Each piece corresponds to a chart; corresponding charts cover the model. -/
def Valid (m : ModelContact π D) (a : Patch π) (α : k) (i : ModelInput) : Prop :=
  ContactCode.Covers α m.S i.1 ∧
  (∀ p ∈ i.2, ∃ q, Piece.Valid m a α q p) ∧
  (∀ y : m.Y, ∃ p ∈ i.2, ∃ q, Piece.Valid m a α q p ∧ y ∈ q.U)

def Piece.compile (n : ℕ) (p : Piece) : Recipe × List Poly :=
  (Recipe.graph n p.1.1 p.1.2, p.2)

def compile (n : ℕ) (i : ModelInput) : ContactCode :=
  (i.1, false, i.2.map (Piece.compile n))

theorem Piece.Valid.sound {m : ModelContact π D} {a : Patch π} {α : k}
    {q : Patch m.model} {p : Piece} (h : Piece.Valid m a α q p) :
    m.ChartAt α a q (p.compile a.n) := by
  rw [Piece.compile, h.1]
  exact ⟨(m.graph_iff_transition a q α _).mpr (GraphEqs.transition h.2.1), h.2.2⟩

theorem Valid.sound {m : ModelContact π D} {a : Patch π} {α : k}
    {i : ModelInput} (h : Valid m a α i) : m.Presented α a (i.compile a.n) where
  flag := rfl
  omits := h.1
  chart := by
    intro p hp
    obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
    obtain ⟨q, hq⟩ := h.2.1 p hp'
    exact ⟨q, hq.sound⟩
  cover y := by
    obtain ⟨p, hp, q, hq, hx⟩ := h.2.2 y
    exact ⟨_, List.mem_map_of_mem hp, q, hq.sound, hx⟩

theorem exists_valid [IsSeparated π] (m : ModelContact π D) (a : Patch π)
    {α : k} {k₀ : Coeff} (hα : k₀.Represents α) : ∃ i, Valid m a α i := by
  obtain ⟨gs, hg⟩ := ContactCode.exists_covers α m.S
  obtain ⟨qs, hqs⟩ := Patch.exists_cover m.model
  have each (q : Patch m.model) : ∃ p, Piece.Valid m a α q p := by
    obtain ⟨E, he⟩ := exists_graphEqs a (q.pullback m.pb) (𝟙 X) (Category.id_comp π) hα
    obtain ⟨ps, hp⟩ := m.exists_encodesTarget q hα
    exact ⟨((q.n, E), ps), rfl, he, hp⟩
  choose p hp using each
  refine ⟨(gs, qs.map p), hg, ?_, ?_⟩
  · intro _ h
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp h
    exact ⟨q, hp q⟩
  · intro y
    obtain ⟨q, hq, hy⟩ := hqs y
    exact ⟨_, List.mem_map_of_mem hq, q, hp q, hy⟩

end ModelInput

end OAI.NumberTheory.EffectiveVojta
end

end

/-!
# From affine presentations to solver inputs

The compiler is primitive recursive on codes for graph equations, local section
tuples and contact data. Every valid presentation compiles to an encoding of
the same problem. Such presentations exist for every problem.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

/-- Source format: just like `Input`, with more specific payloads.
`ViaHeight` for each height; one of `ModelInput` and `HomInput`
according to the contact version of the problem. -/
abbrev Source :=
  (Coeff × List (EqPatch × ViaHeight × ViaHeight × (ModelInput ⊕ HomInput))) × (ℕ × RatCode)

namespace Source

-- Large product
set_option synthInstance.maxSize 1000

section Contact

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} {π : X ⟶ Sp K} {D : Set X}

def GoodContact (c : Contact π D) (a : Patch π) (α : K) (v : ModelInput ⊕ HomInput) : Prop :=
  match c, v with
  | .inl m, .inl i => ModelInput.Valid m a α i
  | .inr m, .inr i => HomInput.Valid m a α i
  | _, _ => False

def compileContact (n : ℕ) (v : ModelInput ⊕ HomInput) : ContactCode :=
  Sum.casesOn v (ModelInput.compile n) (HomInput.compile n)

attribute [local irreducible] Primrec
private theorem contact_sound {c : Contact π D} {a : Patch π} {α : K}
    {v : ModelInput ⊕ HomInput} (h : GoodContact c a α v) :
    c.Presented α a (compileContact a.n v) := by
  cases c <;> cases v
  · exact ModelInput.Valid.sound h
  · exact False.elim h
  · exact False.elim h
  · exact HomInput.Valid.sound h

private theorem contact_exists [IsProper π] (c : Contact π D) (a : Patch π)
    {α : K} {q : Coeff} (h : q.Represents α) : ∃ v, GoodContact c a α v := by
  cases c with
  | inl m =>
    obtain ⟨i, hi⟩ := ModelInput.exists_valid m a h
    exact ⟨.inl i, hi⟩
  | inr m =>
    obtain ⟨i, hi⟩ := HomInput.exists_valid m a h
    exact ⟨.inr i, hi⟩

end Contact

abbrev Item := EqPatch × ViaHeight × ViaHeight × (ModelInput ⊕ HomInput)

def Good (P : Problem) (α : P.K) (a : Patch P.π) (i : Item) : Prop :=
  i.1.Encodes α a ∧
  ViaHeight.Valid P.hKD P.f a α i.2.1 ∧
  ViaHeight.Valid P.hA P.f a α i.2.2.1 ∧
  GoodContact P.contact a α i.2.2.2

/-- Meaning that `s` presents this problem instance. -/
def Valid (P : Problem) (α : P.K) (s : Source) : Prop :=
  s.1.1.Represents α ∧ s.2.1 = P.b ∧ s.2.2.val = P.ε ∧
    List.Forall₂ (Good P α) P.patches s.1.2

def compileItem (i : Item) : EqPatch × Packet :=
  (i.1, ViaHeight.compile i.1.1 i.2.1, ViaHeight.compile i.1.1 i.2.2.1,
    compileContact i.1.1 i.2.2.2)

/-- Compile from this format to the more general format. -/
def compile (s : Source) : Input :=
  ((s.1.1, s.1.2.map compileItem), s.2)

variable {P : Problem} {α : P.K} {s : Source}

/-- Thus one applies the solver directly on the compilation,
with output equations in this presentation. -/
theorem Valid.sound (h : Valid P α s) : P.Encoded α (compile s) := by
  obtain ⟨hk, hb, he, h⟩ := h
  have h' : List.Forall₂ (fun a i => a ∈ P.patches ∧ Good P α a i) P.patches s.1.2 :=
    (List.forall₂_and_left _ _).mpr ⟨fun _ ha => ha, h⟩
  refine ⟨hk, hb, he, List.forall₂_map_right_iff.mpr (h'.imp ?_)⟩
  rintro a i ⟨ha, hq, hk, he, hc⟩
  change P.Row α a (compileItem i)
  have iso := P.iso_over _ ha
  rw [compileItem, hq.1]
  exact ⟨hq, hk.realizes iso, he.realizes iso, contact_sound hc⟩

private theorem item_exists {q : Coeff} (h : q.Represents α) (a : Patch P.π) :
    ∃ i, Good P α a i := by
  have := P.proper
  have := P.properY
  obtain ⟨p, hp⟩ := a.exists_encodes h
  obtain ⟨k, hk⟩ := ViaHeight.exists_valid P.hKD P.f a h
  obtain ⟨e, he⟩ := ViaHeight.exists_valid P.hA P.f a h
  obtain ⟨c, hc⟩ := contact_exists P.contact a h
  exact ⟨(p, k, e, c), hp, hk, he, hc⟩

/-- For any primitive-element presentation of the number field. -/
theorem exists_valid {q : Coeff} (h : q.Represents α) : ∃ s, Valid P α s ∧ s.1.1 = q := by
  choose i hi using item_exists h
  obtain ⟨e, he⟩ := OAI.NumberTheory.Transcendence.Effective.surjective_decodeRat P.ε
  exact ⟨((q, P.patches.map i), P.b, e), ⟨h, rfl, he,
    List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr (fun a _ => hi a))⟩, rfl⟩

end Source

theorem Problem.coverage (P : Problem) : ∃ α u, P.Encoded α u := by
  obtain ⟨α, _, h⟩ := Coeff.exists_represents P.K
  obtain ⟨_, hs, _⟩ := Source.exists_valid (P := P) h
  exact ⟨_, _, hs.sound⟩

end OAI.NumberTheory.EffectiveVojta
