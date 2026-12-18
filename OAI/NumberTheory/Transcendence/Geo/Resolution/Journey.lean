module

public import OAI.NumberTheory.Transcendence.Geo.Resolution.Scene
import OAI.NumberTheory.Transcendence.Geo.Resolution.Algorithm
public import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCDefs
import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed
public import OAI.NumberTheory.Transcendence.Geo.Blowup.Projective
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

section
-- merged from OAI.NumberTheory.Transcendence.Geo.Resolution.Run

/-!
# Principalization and its gentle variant

Existence of a finite sequence of smooth blowups principalizing a
given ideal sheaf compatibly with a border, over any characteristic
zero field. Each step divides the controlled ideal by the exceptional
ideal once; the end condition says that only exceptional factors remain.

In the gentle variant we leave points alone wherever one element of
the ideal would already give a smooth divisor transverse to the border;
at the end this holds everywhere.

The centers have an auxiliary property in either variant. Away
from the border, if the algorithm hits a point where the ideal
already defines a smooth subscheme, the center must agree with
this subscheme there.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

variable {X Y : Scene k} {gentle : Prop} {I : X.X.IdealSheafData}

/-- Point where no more steps are necessary. -/
def Scene.Good (X : Scene k) (gentle : Prop) (I : X.X.IdealSheafData) (x : X.X) : Prop :=
  I.stalk x = ⊤ ∨
    (gentle ∧ ∃ t : (X.place x).A, t ∈ I.stalk x ∧ Meets (X.border x) ∅ (van t) 1)

lemma Scene.good_normal (x : X.X) :
    X.Good False I x ↔ I.stalk x = ⊤ := by simp [Good]

namespace Step

variable (s : Step X Y)

/-- The exceptional ideal. -/
def exceptional : Y.X.IdealSheafData := s.C.comap s.f

/-- Controlled transform with marking one. -/
def transform (I : X.X.IdealSheafData) : Y.X.IdealSheafData :=
  (I.comap s.f).quotBy s.exceptional

lemma exceptional_stalk (y : Y.X) :
    s.exceptional.stalk y = (s.move y).E := stalk_comap ..

lemma exceptional_wall : Y.wall X.n = s.exceptional := by
  rw [s.walls, Scene.newWall, ite_eq_left rfl]
  rfl

lemma transform_stalk (I : X.X.IdealSheafData) (y : Y.X) :
    (s.transform I).stalk y = (s.move y).strict (I.stalk (s.f y)) := by
  rw [transform, stalk_quotBy _ s.exceptional.fg, stalk_comap, exceptional_stalk]
  rfl

structure Suitable (gentle : Prop) (I : X.X.IdealSheafData) : Prop where
  le : I ≤ s.C
  avoids : ∀ x, X.Good gentle I x → s.C.stalk x = ⊤
  shield : ∀ x, s.C.stalk x ≠ ⊤ → (X.border x).Bare →
    Neat (P := X.place x) (I.stalk x) → s.C.stalk x = I.stalk x

end Step

/-- There is a finite run ending in the good condition everywhere. -/
inductive Run (gentle : Prop) : (X : Scene k) → X.X.IdealSheafData → Prop
  | finish {X : Scene k} {I : X.X.IdealSheafData}
      (h : ∀ x, X.Good gentle I x) : Run gentle X I
  | step {X Y : Scene k} {I : X.X.IdealSheafData}
      (s : Step X Y) (h : s.Suitable gentle I)
      (rest : Run gentle Y (s.transform I)) : Run gentle X I

section

private def start (I : X.X.IdealSheafData) : Sys X 1 :=
  fun x => ⟨⊥, I.stalk x, bot_le⟩

private lemma good (x : X.X) :
    X.Good gentle I x ↔ ¬ (start I x).Bad (X.border x) gentle := by
  have fit : Fits (X.border x) ∅ (start I x).H 0 := fits_bot
  constructor
  · rintro (e|⟨g,t,ht,h⟩)
    · exact fun bad => bad.1.proper_I e
    · exact Problem.Contact.not_bad
        ⟨t,ht,by change Meets _ _ (⊥ ⊔ _) _; rw [bot_sup_eq]; exact h⟩ fit g rfl
  · intro hn
    by_cases e : I.stalk x = ⊤
    · exact .inl e
    have hit : (start I x).Hit :=
      ((start I x).accept_one_iff).mpr (le_m e)
    have g : gentle := by_contra fun hg => hn ⟨hit, fun H => (hg H).elim⟩
    obtain ⟨t,ht,h⟩ := Problem.contact_of_not_bad fit hn
    exact .inr ⟨g,t,ht,by rw [← bot_sup_eq (van t)]; exact h⟩

private lemma start_turn (s : Step X Y) (I : X.X.IdealSheafData) (y : Y.X) :
    (start I (s.f y)).turn (s.move y) = start (s.transform I) y := by
  refine Problem.ext (s.move y).strict_bot ?_
  change (s.move y).ctrl ⊥ 1 (I.stalk (s.f y)) = (s.transform I).stalk y
  unfold Move.ctrl
  rw [s.transform_stalk, (s.move y).strict_bot, bot_sup_eq, pow_one]
  rfl

private lemma of_solved {L : Family X 1} (solve : L.Solved gentle)
    (hL : ∀ x, L.has x (start I x)) :
    Run gentle X I := by
  induction solve with
  | finish done => exact .finish (fun x => (good x).mpr (done _ _ (hL x)))
  | step s ok _ ih =>
    refine .step s ⟨?_,?_,?_⟩ (ih (fun y => ⟨_,hL _,start_turn s _ y⟩))
    · exact (le_iff_stalk ..).mpr fun x => (ok _ _ (hL x)).accept.sub
    · exact fun x g => by_contra fun ne =>
        (good x).mp g ((ok _ _ (hL x)).bad ne)
    · exact fun x ne hb hn => (ok _ _ (hL x)).shield hb ne _
        ⟨hn,bot_le,(fil_one bot_le).symm⟩

end

/-- The principalization algorithm (`gentle := False`) and
the variant used for extending horizontal borders (`gentle := True`). -/
theorem Scene.run (X : Scene k) (gentle : Prop) (I : X.X.IdealSheafData) :
    Run gentle X I := by
  let L : Family X 1 := ⟨fun x p => p = start I x⟩
  have v : L.Valid ∅ 0 := by
    refine ⟨Finset.empty_subset _, ?_, ?_, ?_⟩
    · rintro x _ rfl; exact fits_bot
    · rintro x _ _ rfl rfl; rfl
    · intro x
      exact ⟨start I, Filter.Eventually.of_forall (fun _ => rfl),
        Spread.bot, Spread.stalk I⟩
  exact of_solved (v.solved (fun _ => rfl)) (fun _ => rfl)

end OAI.NumberTheory.Transcendence.Resolution
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Geo.Resolution.SceneBorder

/-!
# Bridge from scenes to strict normal crossings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

section

variable {X Y : Scheme.{0}} {f : X ⟶ Sp k} {i : Y ⟶ X} {y : Y} {c d : ℕ}

lemma map_top_iff {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    {φ : R →+* S} [IsLocalHom φ] {I : Ideal R} :
    I.map φ = ⊤ ↔ I = ⊤ := by
  refine ⟨fun e => by_contra fun ne => ?_, fun e => by rw [e, Ideal.map_top]⟩
  apply (IsLocalRing.maximalIdeal.isMaximal S).ne_top
  apply top_unique
  rw [← e, Ideal.map_le_iff_le_comap]
  intro x hx
  exact fun u => IsLocalRing.le_maximalIdeal ne hx ((isUnit_map_iff φ x).mp u)

abbrev CleanAt {x : X} (hx : f.SmoothAt x) (I : Ideal (X.Os x)) (c : ℕ) :=
  Clean (P := site hx) I c

lemma clean_of_open [IsOpenImmersion i] {g : Y ⟶ Sp k} (e : i ≫ f = g)
    {I : Ideal (X.Os (i y))} {hx : f.SmoothAt (i y)} {hy : g.SmoothAt y}
    (h : CleanAt hy (I.map (i.mapOs y)) c) :
    CleanAt hx I c := by
  subst g
  intro ne
  have ne' : I.map (i.mapOs y) ≠ ⊤ := fun e => ne (map_top_iff.mp e)
  obtain ⟨t,ht,eq⟩ := h ne'
  have b := i.bijective_mapOs_flat y
  choose z hz using fun j => b.surjective (t j)
  obtain rfl : i.mapOs y ∘ z = t := funext hz
  have hn : f.Coord (i y) z := (Hom.coord_iff_open i y z).mpr ht
  refine ⟨z,hn,?_⟩
  have e' : (gen z).map (i.mapOs y) = I.map (i.mapOs y) := (map_gen ..).trans eq
  exact (Ideal.comap_map_of_bijective _ b).symm.trans
    ((congrArg (Ideal.comap _) e').trans (Ideal.comap_map_of_bijective _ b))

lemma neat_ker [Smooth f] (i : Y ⟶ X) [IsClosedImmersion i] [Smooth (i ≫ f)] (x : X) :
    Neat (P := site (f.smoothAt x)) (i.ker.stalk x) := by
  have h : f.SmoothIdeal i.ker :=
    Hom.smoothIdeal_ker_iff.mpr ⟨inferInstance,fun _ => f.smoothAt _⟩
  by_cases e : i.ker.stalk x = ⊤
  · rw [e]; exact neat_top
  obtain ⟨_,_,z,hz,eq⟩ := h.coord x ((mem_support_iff_stalk_ne_top _).mpr e)
  rw [eq]
  have h' : (site (f.smoothAt x)).Coord z := hz
  exact h'.clean.neat

lemma clean_closed [IsClosedImmersion i] [LocallyOfFinitePresentation i]
    {hx : f.SmoothAt (i y)} {hy : (i ≫ f).SmoothAt y}
    {I : Ideal (X.Os (i y))} (ne : i.ker.stalk (i y) ≠ ⊤)
    (hc : CleanAt hx (i.ker.stalk (i y)) c)
    (h : CleanAt hx I d)
    (ht : CleanAt hx (i.ker.stalk (i y) ⊔ I) (c+d)) :
    CleanAt hy (I.map (i.mapOs y)) d := by
  by_cases e : I = ⊤
  · rw [e, Ideal.map_top]; exact clean_top
  obtain ⟨z,_,hz⟩ := hc ne
  obtain ⟨w,_,hw⟩ := h e
  have hz' := ht.coord (sup_proper ne e) (z := Sum.elim z w)
    (by rw [gen_elim, hz, hw]; rfl) (by simp)
  have hu : f.Coord (i y) (Sum.elim z w) := hz'
  have hv : (site hy).Coord (i.mapOs y ∘ w) :=
    hu.closed_sum (i.fpAt y) hz.symm
  change gen (R := X.Os (i y)) w = I at hw
  erw [← hw, map_gen]
  exact hv.clean_fin

variable {ι κ : Type} {D : ι → X.IdealSheafData}

lemma clean_snc {x : X} {hx : f.SmoothAt x} [Finite κ]
    (h : f.SNC D) {e : κ → ι} (he : Function.Injective e) :
    CleanAt hx (⨆ i, (D (e i)).stalk x) (Nat.card κ) := by
  rw [← stalk_iSup]
  by_cases eq : (⨆ i, D (e i)).stalk x = ⊤
  · rw [eq]; exact clean_top
  obtain ⟨t,ht,_,eq⟩ := (h.sncAt x).exists_coord_range he
    ((mem_support_iff_stalk_ne_top _).mpr eq)
  rw [eq]
  exact Place.Coord.clean (P := site hx) (z := t) ht

end

lemma gen_eq_iSup_van {R ι : Type} [CommRing R] (z : ι → R) :
    gen z = ⨆ i, van (z i) := by
  apply eq_of_forall_ge_iff
  intro I
  simp_rw [gen_le, iSup_le_iff, van_le]

namespace Scene

variable {X : Scene k} {ι : Type}

lemma cleanAt (X : Scene k) (x : X.X) (T : Finset ℕ) :
    CleanAt (X.π.smoothAt x) (T.sup fun i => (X.wall i).stalk x) T.card :=
  X.clean x T

lemma clean_range (X : Scene k) (x : X.X) [Finite ι]
    {e : ι → ℕ} (he : Function.Injective e) :
    CleanAt (X.π.smoothAt x) (⨆ i, (X.wall (e i)).stalk x) (Nat.card ι) := by
  let := Fintype.ofFinite ι
  have h := X.cleanAt x (Finset.univ.image e)
  rw [Finset.sup_image, Finset.card_image_of_injective _ he] at h
  simpa [Finset.sup_eq_iSup, Nat.card_eq_fintype_card] using h

lemma snc (X : Scene k) [Finite ι] {e : ι → ℕ} (he : Function.Injective e) :
    X.π.SNC (X.wall ∘ e) := by
  refine ⟨inferInstance,inferInstance,fun _ => fg _,fun x => ?_⟩
  let a : Hom.active x (X.wall ∘ e) → ℕ := e ∘ Subtype.val
  have h := X.clean_range x (show Function.Injective a from he.comp Subtype.val_injective)
  have ne : (⨆ i, (X.wall (a i)).stalk x) ≠ ⊤ := by
    apply (le_m_iff (P := X.place x)).mp
    exact iSup_le fun i => le_m ((mem_support_iff_stalk_ne_top _).mp i.property)
  have gen' (i) : ∃ t : X.X.Os x, van t = (X.wall (a i)).stalk x :=
    ((X.border x).clean_wall (a i)).exists_generator
  choose t ht using gen'
  have eq : gen t = (⨆ i, (X.wall (a i)).stalk x) :=
    (gen_eq_iSup_van t).trans (iSup_congr ht)
  exact ⟨t,h.coord ne eq rfl,fun i => (ht i).symm⟩

variable {C : X.X.IdealSheafData}

namespace Center

lemma smooth (h : X.Center ∅ C) : Smooth (C.subschemeι ≫ X.π) :=
  (Hom.smoothIdeal_iff.mp h.smoothIdeal).1

lemma clean (h : X.Center ∅ C) (z : C.subscheme)
    (hz : (C.subschemeι ≫ X.π).SmoothAt z) (T : Finset ℕ) :
    CleanAt hz (T.sup fun i => ((X.wall i).comap C.subschemeι).stalk z) T.card := by
  obtain ⟨c,hc⟩ := h (C.subschemeι z)
  have := C.fg_iff_fp.mp C.fg
  have mem : C.subschemeι z ∈ (C.support : Set X.X) := by
    rw [← C.range_subschemeι]
    exact Set.mem_range_self _
  have hT := X.cleanAt (C.subschemeι z) T
  simp_rw [Finset.sup_eq_iSup, stalk_comap, ← Ideal.map_iSup, ← Finset.sup_eq_iSup]
  apply clean_closed (c := c) (h := hT)
  · rw [C.ker_subschemeι]
    exact (mem_support_iff_stalk_ne_top _).mp mem
  · rw [C.ker_subschemeι]; exact hc.clean
  · rw [C.ker_subschemeι]; exact hc.meets T (by simp)

/-- The induced scene on a transverse center. -/
def scene (h : X.Center ∅ C) : Scene k where
  X := C.subscheme
  π := C.subschemeι ≫ X.π
  smooth := h.smooth
  compact := QuasiCompact.compactSpace_of_compactSpace C.subschemeι
  n := X.n
  wall i := (X.wall i).comap C.subschemeι
  past z i hi := by rw [stalk_comap, X.past _ i hi, Ideal.map_top]
  clean z T := h.clean z _ T

lemma bare_scene (h : X.Center ∅ C) (z : C.subscheme) :
    (h.scene.border z).Bare ↔ (X.border (C.subschemeι z)).Bare := by
  change (∀ i, ((X.wall i).comap C.subschemeι).stalk z = ⊤) ↔ _
  simp only [stalk_comap, map_top_iff]
  rfl

end Center

/-- The condition for adding a new label. -/
def CanAdd (X : Scene k) (K : X.X.IdealSheafData) : Prop :=
  ∀ x, Meets (X.border x) ∅ (K.stalk x) 1

def more (X : Scene k) (K : X.X.IdealSheafData) (i : ℕ) : X.X.IdealSheafData :=
  if i = X.n then K else X.wall i

variable {K : X.X.IdealSheafData}

lemma CanAdd.clean (h : X.CanAdd K) (x : X.X) (T : Finset ℕ) :
    CleanAt (X.π.smoothAt x) (T.sup fun i => (X.more K i).stalk x) T.card := by
  have eq {T : Finset ℕ} (hn : X.n ∉ T) :
      (T.sup fun i => (X.more K i).stalk x) = T.sup fun i => (X.wall i).stalk x :=
    Finset.sup_congr rfl fun i hi => by
      rw [more, ite_eq_right (show i ≠ X.n from fun e => hn (e ▸ hi))]
  by_cases hn : X.n ∈ T
  · rw [← Finset.insert_erase hn, Finset.sup_insert, eq (Finset.notMem_erase _ _),
      Finset.card_insert_of_notMem (Finset.notMem_erase _ _), add_comm _ 1, more, ite_eq_left rfl]
    exact h x _ (by simp)
  · rw [eq hn]; exact X.cleanAt x T

def CanAdd.scene (h : X.CanAdd K) : Scene k where
  X := X.X
  π := X.π
  n := X.n + 1
  wall := X.more K
  past x i hi := by rw [more, ite_eq_right (by omega)]; exact X.past x i (by omega)
  clean x T := h.clean x T

def trivialBorder {B : Scheme.{0}} [CompactSpace B] (f : B ⟶ Sp k) [Smooth f] :
    Scene k where
  X := B
  π := f
  n := 0
  wall _ := ⊤
  past _ _ _ := stalk_top _
  clean x T := by
    change CleanAt (f.smoothAt x)
      (T.sup fun _ => (⊤ : B.IdealSheafData).stalk x) _
    rcases T.eq_empty_or_nonempty with rfl|hne
    · exact clean_bot
    · rw [Finset.sup_const hne, stalk_top]
      exact clean_top

lemma bare_trivialBorder {B : Scheme.{0}} [CompactSpace B] (f : B ⟶ Sp k) [Smooth f] (x : B) :
    ((trivialBorder f).border x).Bare := fun _ => stalk_top _

end Scene

end OAI.NumberTheory.Transcendence.Resolution
end
end

end

/-!
# Keeping track of the interior
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

variable {B U : Scheme.{0}} {f : B ⟶ Sp k} {V : Set B} {g : U ⟶ B}
  {X Y : Scene k}

/-- A projective model in progress over a base `B`, with interior `U` via
the specified map `g`. The interior is the full preimage of `V`. -/
structure Journey (f : B ⟶ Sp k) (V : Set B) (g : U ⟶ B) (X : Scene k) where
  p : X.X ⟶ B
  [proj : IsProjective p]
  over : p ≫ f = X.π
  j : U ⟶ X.X
  [op : IsOpenImmersion j]
  comm : j ≫ p = g
  interior : Set.range j = p ⁻¹' V
  ample : AmpleUnit V → AmpleUnit (Set.range j)

attribute [instance] Journey.proj Journey.op

namespace Step

variable (s : Step X Y) {y : Y.X}

/-- The center avoids the image of `j`. -/
def Avoids (j : U ⟶ X.X) : Prop := ∀ u, s.C.stalk (j u) = ⊤

lemma lift {j : U ⟶ X.X} [IsOpenImmersion j] (h : s.Avoids j) :
    ∃ j' : U ⟶ Y.X, IsOpenImmersion j' ∧ j' ≫ s.f = j ∧
      Set.range j' = s.f ⁻¹' Set.range j := by
  have := s.blow.isIso_restrict j.opensRange (by
    rintro _ ⟨u,rfl⟩ hu
    exact (mem_support_iff_stalk_ne_top _).mp hu (h u))
  let i := j.isoOpensRange.hom ≫ inv (s.f ∣_ j.opensRange)
  let W := s.f ⁻¹ᵁ j.opensRange
  refine ⟨i ≫ W.ι, inferInstance, ?_, ?_⟩
  · unfold i W
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc,
      j.isoOpensRange_hom_ι]
  · change Set.range (W.ι ∘ i) = _
    rw [Set.range_comp, i.surjective.range_eq, Set.image_univ, W.range_ι]
    rfl

lemma wall_off (e : s.C.stalk (s.f y) = ⊤) (i : ℕ) :
    (Y.wall i).stalk y = ((X.wall i).comap s.f).stalk y := by
  rw [stalk_comap]
  exact (s.cross y).map_passive e i

lemma transform_off (e : s.C.stalk (s.f y) = ⊤) (I : X.X.IdealSheafData) :
    (s.transform I).stalk y = (I.comap s.f).stalk y := by
  rw [transform_stalk, stalk_comap]
  exact (s.move y).strict_passive e

end Step

/-- Off all the walls except possibly those in `H`. -/
def Scene.Free (X : Scene k) (H : Set ℕ) (x : X.X) : Prop :=
  ∀ i, i ∉ H → (X.wall i).stalk x = ⊤

lemma Scene.free_empty (X : Scene k) (x : X.X) :
    X.Free ∅ x ↔ (X.border x).Bare :=
  ⟨fun h i => h i (by simp), fun h i _ => h i⟩

lemma Step.free_iff (s : Step X Y) {H : Set ℕ} (h : X.n ∉ H) (y : Y.X) :
    Y.Free H y ↔ X.Free H (s.f y) ∧ s.C.stalk (s.f y) = ⊤ := by
  constructor
  · intro hy
    have e := hy _ h
    rw [s.exceptional_wall, Step.exceptional, stalk_comap, map_top_iff] at e
    refine ⟨fun i hi => ?_,e⟩
    have e' := hy _ hi
    rwa [s.wall_off e, stalk_comap, map_top_iff] at e'
  · rintro ⟨hx,e⟩ i hi
    rw [s.wall_off e, stalk_comap, map_top_iff]
    exact hx _ hi

namespace Journey

variable (T : Journey f V g X) {H : Set ℕ}

include T in
lemma qp [IsQuasiProjective f] : IsQuasiProjective X.π := by
  have := IsProjective.isQuasiProjective T.p
  rw [← T.over]
  infer_instance

lemma base : T.j ≫ X.π = g ≫ f := by rw [← T.over, ← Category.assoc, T.comm]

def Complete (H : Set ℕ) : Prop :=
  ∀ x, X.Free H x ↔ x ∈ Set.range T.j

lemma bare_iff (h : T.Complete ∅) (x : X.X) :
    (X.border x).Bare ↔ x ∈ Set.range T.j := (X.free_empty x).symm.trans (h x)

structure Follows (s : Step X Y) (T' : Journey f V g Y) : Prop where
  avoids : s.Avoids T.j
  comm : T'.j ≫ s.f = T.j
  p : T'.p = s.f ≫ T.p

lemma step [IsQuasiProjective f] (s : Step X Y) (h : s.Avoids T.j) :
    ∃ T', T.Follows s T' := by
  obtain ⟨j,_,e,range⟩ := s.lift h
  have := T.qp
  have := s.blow.isProjective s.C.fg X.π
  let T' : Journey f V g Y := {
    p := s.f ≫ T.p
    over := by rw [Category.assoc, T.over, s.over]
    j := j
    comm := by rw [← Category.assoc, e, T.comm]
    interior := by rw [range, T.interior]; rfl
    ample := fun ha => by
      rw [range]
      exact (T.ample ha).blowup s.blow s.C.fg (by rintro _ ⟨u,rfl⟩; exact h u) }
  exact ⟨T',h,e,rfl⟩

namespace Follows

variable {T} {s : Step X Y} {T' : Journey f V g Y} (q : T.Follows s T')

include q

lemma mem_iff (y : Y.X) :
    y ∈ Set.range T'.j ↔ s.f y ∈ Set.range T.j := by
  rw [T.interior, T'.interior, q.p]; rfl

lemma off {y : Y.X} (hy : y ∈ Set.range T'.j) :
    s.C.stalk (s.f y) = ⊤ := by
  obtain ⟨u,e⟩ := (q.mem_iff y).mp hy
  rw [← e]
  exact q.avoids u

lemma complete (h : T.Complete H) (hn : X.n ∉ H) : T'.Complete H := by
  intro y
  rw [s.free_iff hn, h, ← q.mem_iff]
  exact ⟨And.left,fun hy => ⟨hy,q.off hy⟩⟩

lemma transform (I : X.X.IdealSheafData) :
    (s.transform I).comap T'.j = I.comap T.j := by
  rw [← q.comm, comap_comp]
  refine ext_stalk fun u => ?_
  rw [stalk_comap, stalk_comap, s.transform_off (q.off (Set.mem_range_self u))]

lemma wall (i : ℕ) :
    (Y.wall i).comap T'.j = (X.wall i).comap T.j := by
  rw [← q.comm, comap_comp]
  refine ext_stalk fun u => ?_
  rw [stalk_comap, stalk_comap, s.wall_off (q.off (Set.mem_range_self u))]

end Follows

end Journey

/-- Goal before adding horizontal labels. -/
def Vertical (f : B ⟶ Sp k) (V : Set B) (g : U ⟶ B) : Prop :=
  ∃ (X : Scene k) (T : Journey f V g X), T.Complete ∅

namespace Journey

/-- For producing vertical resolutions when the initial immersion
is an open immersion into a smooth scheme. -/
private lemma from_open [IsQuasiProjective f] (T : Journey f V g X)
    {I : X.X.IdealSheafData} (r : Run False X I)
    (inv : ∀ x, X.Free ∅ x ∧ I.stalk x = ⊤ ↔ x ∈ Set.range T.j) :
    Vertical f V g := by
  induction r with
  | finish h =>
    exact ⟨_, T, fun x =>
      (and_iff_left ((Scene.good_normal x).mp (h x))).symm.trans (inv x)⟩
  | @step X Y I s suit _ ih =>
    obtain ⟨T',q⟩ := T.step s fun u => suit.avoids _ (.inl
      (((inv _).mpr (Set.mem_range_self u)).2))
    apply ih T'
    intro y
    rw [s.free_iff (by simp)]
    by_cases e : s.C.stalk (s.f y) = ⊤
    · rw [and_iff_left e, s.transform_off e, stalk_comap, map_top_iff, inv, q.mem_iff]
    · exact iff_of_false (fun h => e h.1.2) (fun h => e (q.off h))

end Journey

lemma vertical_open (f : B ⟶ Sp k) [IsQuasiProjective f] [Smooth f]
    (a : U ⟶ B) [IsOpenImmersion a] : Vertical f (Set.range a) a := by
  have : QuasiCompact f := IsQuasiProjective.quasiCompact
  have := QuasiCompact.compactSpace_of_compactSpace f
  let T : Journey f (Set.range a) a (Scene.trivialBorder f) := {
    p := 𝟙 B
    proj := inferInstanceAs (IsProjective (𝟙 B))
    op := inferInstanceAs (IsOpenImmersion a)
    over := Category.id_comp f
    j := a
    comm := Category.comp_id a
    interior := rfl
    ample := id }
  let I : B.IdealSheafData :=
    vanishingIdeal ⟨_, a.opensRange.isOpen.isClosed_compl⟩
  apply T.from_open ((Scene.trivialBorder f).run False I)
  intro x
  rw [Scene.free_empty, and_iff_right (Scene.bare_trivialBorder f x)]
  have h : x ∉ Set.range a ↔ I.stalk x ≠ ⊤ := mem_support_iff_stalk_ne_top I
  exact (not_iff_not.mp h).symm

end OAI.NumberTheory.Transcendence.Resolution
