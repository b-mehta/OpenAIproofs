module

public import OAI.NumberTheory.Transcendence.Geo.Point.AChart
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.ResidueField
public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
public import OAI.NumberTheory.EffectiveVojta.AffinePatchCover
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda
public import OAI.NumberTheory.EffectiveVojta.AffinePatch
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import OAI.NumberTheory.EffectiveVojta.PolynomialEncoding
public import OAI.NumberTheory.Transcendence.Geo.SectionCoordinates
public import OAI.NumberTheory.EffectiveVojta.IntermediatePatches
public import OAI.NumberTheory.EffectiveVojta.PresentingProjectiveMaps

section
-- merged from OAI.NumberTheory.EffectiveVojta.PatchGraphEquations

section
-- merged from OAI.NumberTheory.EffectiveVojta.Patch.CoordinateRing

/-!
# Coordinate ring of an affine patch

Section pullback gives the scalar map on the coordinate ring. Substitution of the
coordinate sections identifies the relation ideal and expresses the complement
of the exceptional set as the basic open of the returned polynomial.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial
open OAI.NumberTheory.Transcendence.Geo.SectionCoordinates

namespace OAI.NumberTheory.EffectiveVojta.Patch

variable {X : Scheme.{0}} {R : Type} [CommRing R] {π : X ⟶ Sp R} (P : Patch π)

/-- The ordinary sections giving the patch coordinates. -/
@[expose] def sections (i : Fin P.n) : Γ(X, P.U) :=
  (P.reg i).sectionOf

lemma corr_sections (i : Fin P.n) : Corr (P.z i) (P.sections i) :=
  (P.reg i).germOs_sectionOf

/-- The usual map from a polynomial ring, substituting the sections. -/
@[expose] def substitution : MvPolynomial (Fin P.n) R →+* Γ(X, P.U) :=
  eval₂Hom (scalar π P.U) P.sections

lemma substitution_surjective : Function.Surjective P.substitution :=
  (corr_gen π P.corr_sections).mp P.gen

lemma corr_substitution (p : MvPolynomial (Fin P.n) R) :
    Corr (P.eval p) (P.substitution p) :=
  corr_poly π P.corr_sections p

/-- The relation ideal. -/
@[expose] def ideal : Ideal (MvPolynomial (Fin P.n) R) :=
  RingHom.ker P.substitution

variable {F : Type} [CommRing F] [IsLocalRing F] [Algebra R F]

/-- Solutions of the relation ideal are exactly coordinates of points.

The generic-point argument adapts the proof of `solution_iff` from the
exponential periods formalization to the ordinary kernel and a local test ring.
-/
lemma ideal_le_ker_iff (v : Fin P.n → F) :
    P.ideal ≤ RingHom.ker (aeval v) ↔
    ∃ x : X.pt F, π.pt x = Sp.pt (algebraMap R F) ∧ x.support ∈ P.U ∧ P.ev x = v := by
  constructor
  · intro h
    let g := P.substitution.liftOfSurjective P.substitution_surjective
      ⟨(aeval v).toRingHom, h⟩
    let x := P.aff.genericPt.map g
    have e p : eval₂ (π.pt x).toRingHom (P.ev x) p = aeval v p := by
      have reads : P.aff.genericPt.Reads (P.eval p) (P.substitution p) := by
        refine (P.aff.generic_reads _).congr fun y => ?_
        rw [X.rawOf_apply _ (P.aff.generic_mem y), P.corr_substitution]
      exact (P.chart.eval_ev x p).symm.trans <|
        (reads.map g).eval.trans (RingHom.liftOfSurjective_comp_apply ..)
    have base : (π.pt x).toRingHom = algebraMap R F :=
      RingHom.ext fun a => by simpa using e (C a)
    refine ⟨x, ?_, P.aff.generic_mem _, funext fun i => ?_⟩
    · rw [← base, Sp.pt_toRingHom]
    · simpa using e (MvPolynomial.X i)
  · rintro ⟨x, h, hx, rfl⟩ p hp
    have ker : P.substitution p = 0 := hp
    rw [RingHom.mem_ker, ← P.eval_ev h p, Scheme.pt.eval_def,
      ← P.corr_substitution p _ hx, ker, map_zero, map_zero]

end OAI.NumberTheory.EffectiveVojta.Patch
end
end

end

section
-- merged from OAI.NumberTheory.EffectiveVojta.Patch.Overlap

/-! # Pairs of patches

Given a morphism over the base and a point lying in the
source patch and mapping into the target patch, we have coordinates obtained
by concatenation (target first). The overlap where this takes place is
itself affine and these concatenated coordinates present it as a patch, as
long as the target scheme is separated over the base.

One way to see generation here: `AChart.gen_of_descends` reduces it to
descending through injective ring maps when the coordinates descend. Do
this twice, individually into each patch; separatedness ensures the two
descents agree on the target. (Equivalently use that a fibre product of
affines over a separated scheme is closed in the ambient product.)
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta.Patch

variable {X Y : Scheme.{0}} {R : Type} [CommRing R] {π : X ⟶ Sp R} {ρ : Y ⟶ Sp R}
  (P : Patch π) (Q : Patch ρ) (f : Y ⟶ X)

local notation "zz" => Fin.append (fun j => f.rawMap (P.z j)) Q.z

lemma reg_overlap (j : Fin (P.n + Q.n)) : Y.RegOn ((Q.U ⊓ f ⁻¹ᵁ P.U) : Y.Opens) (zz j) := by
  induction j using Fin.addCases with
  | left j =>
    rw [Fin.append_left]
    exact fun _ h => (P.reg j _ h.2).map _ _
  | right j =>
    rw [Fin.append_right]
    exact fun _ h => Q.reg j _ h.1

variable [IsSeparated π] (hf : f ≫ π = ρ)

lemma aff_overlap : IsAffineOpen (Q.U ⊓ f ⁻¹ᵁ P.U) := by
  have : IsAffine Q.U := Q.aff
  have : IsAffineHom (Q.U.ι ≫ f) := IsAffineHom.of_comp _ π
  have a := P.aff.preimage (Q.U.ι ≫ f)
  rw [Scheme.Hom.comp_preimage, ← Q.U.ι.isAffineOpen_iff_of_isOpenImmersion,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι] at a
  exact a

include hf in
lemma overlap_descends : AChart.Descends ρ zz (Q.U ⊓ f ⁻¹ᵁ P.U) := by
  intro A B _ _ i hi r a x hp
  obtain ⟨s, hs, es⟩ := Q.chart.lift i hi r (a ∘ Fin.natAdd P.n) x
    { mem := fun y => (hp.mem y).1
      base := hp.base
      reads := fun j => by
        simpa only [Fin.append_right, Function.comp_apply] using hp.reads (Fin.natAdd P.n j) }
  obtain ⟨t, ht, et⟩ := P.chart.lift i hi r (a ∘ Fin.castAdd Q.n) (f.pt x)
    { mem := fun y => (hp.mem y).2
      base := by rw [← Scheme.pt.pt_comp, hf]; exact hp.base
      reads := fun j => (x.reads_pt_iff ..).mpr (by
        simpa only [Fin.append_left, Function.comp_apply] using hp.reads (Fin.castAdd Q.n j)) }

  have compat : π.pt (f.pt s) = π.pt t := by
    rw [← Scheme.pt.pt_comp, hf]
    exact Sp.ptEquiv.injective (hs.base.trans ht.base.symm)
  have hi' : (f.pt s).map i = t.map i := by
    rw [← Scheme.pt.pt_map, es, et]
  have : IsSchemeTheoreticallyDominant (Sp.map i) := dense_specMap _ hi
  have he : f.pt s = t := Scheme.pt.ext <| ext_of_dense π
    (congrArg Scheme.pt.hom compat) (Sp.map i) (congrArg Scheme.pt.hom hi')
  subst t
  exact ⟨s, fun y => ⟨hs.mem y, ht.mem y⟩, es⟩

/-- The overlap patch. -/
@[expose] def overlap : Patch ρ where
  U := Q.U ⊓ f ⁻¹ᵁ P.U
  aff := aff_overlap P Q f
  n := P.n + Q.n
  z := zz
  reg := reg_overlap P Q f
  gen := AChart.gen_of_descends _ (aff_overlap P Q f) _ (reg_overlap P Q f)
    (overlap_descends P Q f hf)

lemma overlap_coord {F : Type} [CommRing F] [IsLocalRing F] (y : Y.pt F) :
    (P.overlap Q f hf).coord y = P.coord (f.pt y) ++ Q.coord y := by
  have e : (fun j => y.eval (zz j)) = Fin.append (P.ev (f.pt y)) (Q.ev y) := by
    funext j
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left, Fin.append_left]
      exact (y.eval_pt ..).symm
    | right j =>
      rw [Fin.append_right, Fin.append_right]
      rfl
  exact (congrArg List.ofFn e).trans (List.ofFn_fin_append _ _)

end OAI.NumberTheory.EffectiveVojta.Patch
end
end

end

/-! # Affine and graph equation coverage

* `Patch.encodes_of_span`: any defining equations for a patch (relation
  ideal generators in the ordinary sense) can be used directly (any polynomial codes).
* `Patch.exists_encodes`: existence.
* `graphEqs_of_encodes`: likewise for graph equations, using the relation
  ideal on the overlap where the two coordinate systems are concatenated.
  Thus any ordinary defining equations of the graph in those coordinates
  work, by `encodes_of_span`. Only the point-set interpretation of these
  equations is required by `EqPatch.Encodes` and `GraphEqs`.
* `exists_graphEqs`: existence.

Compare the graph/presentation work with a different coding in
`OAI.NumberTheory.Transcendence.MumfordTate.EffAG`.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

variable {X : Scheme.{0}} {K : Type} [Field K] {π : X ⟶ Sp K}

namespace Patch

variable (P : Patch π)

/-- Any defining equations (in any polynomial coding) work. -/
lemma encodes_of_span (α : K) (ps : List Poly)
    (h : Ideal.span {f | f ∈ ps.map (Poly.val · α P.n)} = P.ideal) :
    EqPatch.Encodes (P.n, ps) α P := by
  refine ⟨rfl, fun {F} _ _ xs => ?_⟩
  by_cases hl : xs.length = P.n
  swap
  · refine iff_of_false (fun h => hl h.1) ?_
    rintro ⟨x, -, -, rfl⟩
    exact hl (P.length_coord x)
  obtain ⟨v, rfl⟩ : ∃ v : Fin P.n → F, List.ofFn v = xs := by
    rw [← hl]
    exact ⟨_, List.ofFn_get xs⟩
  simp only [coord, List.ofFn_inj, ← ideal_le_ker_iff]
  rw [← h, Ideal.span_le]
  constructor
  · intro hv f hf
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
    exact RingHom.mem_ker.mpr <| (p.eval_ofFn α v).symm.trans (hv.2 _ hp)
  · intro hs
    refine ⟨hl, fun p hp => (p.eval_ofFn α v).trans (RingHom.mem_ker.mp ?_)⟩
    exact hs (List.mem_map_of_mem hp)

/-- We can always present a patch. -/
lemma exists_encodes [NumberField K] {k : Coeff} {α : K} (hα : k.Represents α) :
    ∃ q : EqPatch, q.Encodes α P := by
  obtain ⟨s, hs⟩ := (isNoetherianRing_iff_ideal_fg _).mp inferInstance P.ideal
  obtain ⟨ps, hps⟩ := (Poly.val_surjective hα P.n).list_map s.toList
  refine ⟨_, encodes_of_span P α ps ?_⟩
  rw [hps, show {f | f ∈ s.toList} = ↑s by ext; simp]
  exact hs

end Patch

variable {Y : Scheme.{0}} {ρ : Y ⟶ Sp K} [IsSeparated π]
  (P : Patch π) (Q : Patch ρ) (f : Y ⟶ X) (hf : f ≫ π = ρ) {α : K}

/-- Equations for the overlap (e.g., relation ideal generators) work. -/
lemma graphEqs_of_encodes {e : EqPatch} (he : e.Encodes α (P.overlap Q f hf)) :
    GraphEqs P Q f α e.2 := by
  intro F _ _ x hπ hx ys hl
  have hlen : (P.coord x ++ ys).length = e.1 := by
    rw [List.length_append, P.length_coord, hl, he.1]
    rfl
  refine (and_iff_right hlen).symm.trans <| (he.2 _).trans ?_
  constructor
  · rintro ⟨y, hρ, hy, hcoord⟩
    rw [P.overlap_coord] at hcoord
    obtain ⟨hp, hq⟩ := List.append_inj hcoord (by rw [P.length_coord, P.length_coord])
    refine ⟨y, hy.1, P.pt_ext ?_ hx ?_ hp, hq⟩
    · rw [Scheme.pt.support_pt]
      exact hy.2
    · rw [← Scheme.pt.pt_comp, hf, hρ, hπ]
  · rintro ⟨y, hy, rfl, rfl⟩
    rw [Scheme.pt.support_pt] at hx
    exact ⟨y, by rwa [← hf, Scheme.pt.pt_comp], ⟨hy, hx⟩, P.overlap_coord Q f hf y⟩

include hf in
/-- Graph equations always exist. -/
lemma exists_graphEqs [NumberField K] {k : Coeff} (hα : k.Represents α) :
    ∃ E, GraphEqs P Q f α E := by
  obtain ⟨_, he⟩ := (P.overlap Q f hf).exists_encodes hα
  exact ⟨_, graphEqs_of_encodes P Q f hf he⟩

end OAI.NumberTheory.EffectiveVojta
end

end

/-!
# Encoding a projective map using graph equations

Graph equations relate a source patch to patches on a modification.
On those patches, local polynomial tuples on principal opens give the
map. The transition can also be specified by local recipes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open PSpace (Rep)

namespace OAI.NumberTheory.EffectiveVojta

variable {X Y : Scheme.{0}} {K : Type} [Field K] {π : X ⟶ Sp K}
variable {ι : Type} {n : ℕ}

theorem Routes.Valid.rep
    {ρ : Y ⟶ Sp K} {f : Y ⟶ X} {a : Patch π} {α : K}
    {j : Y ⟶ PSpace ι} {e : Fin n ≃ ι} {R}
    (h : Routes.Valid f a α (fun b : Patch ρ => LocalLaws b α j e) R)
    (hf : f ≫ π = ρ)
    {F : Type} [Field F] (y : Y.pt F) (hy : (f.pt y).support ∈ a.U) :
    let vs := (Routes.compile a.n R).eval ((π.pt (f.pt y)).toRingHom α) (a.coord (f.pt y))
    vs.Nonempty ∧ vs ⊆
      {v | ∃ u : Fin n → F, Rep (j.pt y) (u ∘ e.symm) ∧ List.ofFn u = v} := by
  refine h.eval_subset y hy fun b s hs hb => ?_
  rw [← Scheme.pt.pt_comp, hf]
  exact hs.eval y hb

/-- Each entry uses a patch: arity, graph equations, local tuples. -/
abbrev Via := List (ℕ × List Poly × Recipe)

namespace Via

/-- Meaning: given on patches covering the preimage of the source patch.
Graph equations and tuple recipes literally as in the supplied presentations. -/
def Valid (ρ : Y ⟶ Sp K) (f : Y ⟶ X) (a : Patch π) (α : K)
    (j : Y ⟶ PSpace ι) (e : Fin n ≃ ι) (v : Via) : Prop :=
  ∃ L : List (Patch ρ × List Poly × Recipe),
    v = L.map (fun p => (p.1.n, p.2)) ∧
    (∀ p ∈ L, GraphEqs a p.1 f α p.2.1 ∧ LocalLaws p.1 α j e p.2.2) ∧
    (∀ y ∈ f ⁻¹ᵁ a.U, ∃ p ∈ L, y ∈ p.1.U)

def routes (m : ℕ) (v : Via) : Routes :=
  v.map fun p => (Recipe.graph m p.1 p.2.1, p.2.2)

def compile (m : ℕ) (v : Via) : Recipe :=
  Routes.compile m (routes m v)

-- Avoid expensive unification; Primcodable on large products
attribute [local irreducible] Primrec
set_option synthInstance.maxSize 512
variable {a : Patch π} {α : K} {e : Fin n ≃ ι} {v : Via}

theorem Valid.routes
    {ρ : Y ⟶ Sp K} {f : Y ⟶ X} {j : Y ⟶ PSpace ι}
    (h : Valid ρ f a α j e v)
    (inj : ∀ {F : Type} [Field F] (y y' : Y.pt F),
      (f.pt y).support ∈ a.U → f.pt y = f.pt y' → y = y') :
    Routes.Valid f a α (fun b : Patch ρ => LocalLaws b α j e) (Via.routes a.n v) := by
  obtain ⟨L, rfl, hL, cov⟩ := h
  rw [Via.routes, List.map_map]
  constructor
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact ⟨p.1, fun y hy ys => (GraphEqs.eval (hL p hp).1 inj y hy ys).mp, (hL p hp).2⟩
  · intro F _ y hy
    obtain ⟨p, hp, hb⟩ := cov y.support (show f y.support ∈ a.U from
      Scheme.pt.support_pt f y ▸ hy)
    exact ⟨_, List.mem_map_of_mem hp, _, (GraphEqs.eval (hL p hp).1 inj y hy _).mpr ⟨hb, rfl⟩⟩

theorem Valid.eval_id {j : X ⟶ PSpace ι} (h : Valid π (𝟙 X) a α j e v)
    {F : Type} [Field F] (x : X.pt F) (hx : x.support ∈ a.U) :
    let vs := (compile a.n v).eval ((π.pt x).toRingHom α) (a.coord x)
    vs.Nonempty ∧ vs ⊆
      {w | ∃ u : Fin n → F, Rep (j.pt x) (u ∘ e.symm) ∧ List.ofFn u = w} := by
  have g := (h.routes (fun y y' _ h => by simpa using h)).rep (Category.id_comp π) x
  rw [Scheme.pt.pt_id] at g
  exact g hx

theorem exists_valid [NumberField K] (ρ : Y ⟶ Sp K) (f : Y ⟶ X) (a : Patch π)
    [IsSeparated π] [LocallyOfFiniteType ρ] [QuasiCompact ρ]
    (hf : f ≫ π = ρ) {q : Coeff} (hα : q.Represents α)
    (j : Y ⟶ PSpace ι) (e : Fin n ≃ ι) :
    ∃ v : Via, Valid ρ f a α j e v := by
  obtain ⟨L, cov⟩ := Patch.exists_cover ρ
  choose E he using fun b => exists_graphEqs a b f hf hα
  choose s hs using fun b : Patch ρ => exists_localLaws b hα j e
  refine ⟨_, L.map (fun b => (b, E b, s b)), rfl, ?_, ?_⟩
  · intro p hp
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hp
    exact ⟨he b, hs b⟩
  · intro y _
    obtain ⟨_, hb, hy⟩ := cov y
    exact ⟨_, List.mem_map_of_mem hb, hy⟩

end Via

end OAI.NumberTheory.EffectiveVojta
