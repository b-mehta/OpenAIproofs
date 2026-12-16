module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.RingTangent
public import OAI.NumberTheory.Transcendence.Geo.Smooth.TangentDefs
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Lift

/-! # Tangent vectors and dual-number points of schemes

Also change of coefficients, compatibility with fiber products,
and finite-dimensionality.
-/

@[expose] public section
noncomputable section

open scoped DualNumber

namespace DualNumber

variable {k : Type*} [CommRing k] [IsLocalRing k]

instance (priority := low) localRing : IsLocalRing k[ε] :=
  RingHom.isLocalRing_of_thickening (red k) red_surjective red_nilpotent

instance : IsLocalHom (red k) := .of_surjective _ red_surjective

end DualNumber

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory Scheme.pt DualNumber

universe u

variable {X S : Scheme.{u}} {k ℓ : Type u} [CommRing k] [CommRing ℓ]
    [IsLocalRing k] [IsLocalRing ℓ]
    {f : X ⟶ S} {x : X.pt k} {y : X.pt ℓ}

namespace Tangent

def dualPt (v : f.Tangent x) : X.pt k[ε] :=
  (X.ptOs x.support).map v.dualHom

variable (v : f.Tangent x)

@[simp]
lemma map_red_dualPt : v.dualPt.map (red k) = x := by
  rw [dualPt, map_map, RingHom.Tangent.red_comp_dualHom, ptOs_map_evalOs]

@[simp]
lemma support_dualPt : v.dualPt.support = x.support := by
  rw [← support_map _ (red k), map_red_dualPt]

lemma pt_dualPt : f.pt v.dualPt = (f.pt x).map (algebraMap k _) := by
  rw [dualPt, pt_map, pt_ptOs, map_map, RingHom.Tangent.dualHom_comp,
    ← map_map, ← map_map, ← pt_ptOs, ← pt_map _ (X.ptOs _), ptOs_map_evalOs]

lemma eval_dualPt (s : X.Raw) :
    v.dualPt.eval s = (⟨x.eval s, v.raw s⟩ : k[ε]) := by
  rw [eval_def' _ _ v.support_dualPt]
  unfold dualPt
  erw [evalOs'_ptOs_map]
  rfl

lemma dualPt_injective : Function.Injective (dualPt : f.Tangent x → _) :=
  fun _ _ h ↦ RingHom.Tangent.dualHom_injective (ptOs_map_injective x.support h)

lemma exists_dualPt (d : X.pt k[ε]) (hd : d.map (red k) = x)
    (hf : f.pt d = (f.pt x).map (algebraMap k _)) :
    ∃ v : f.Tangent x, v.dualPt = d := by
  have hs : d.support = x.support := by rw [← support_map d (red k), hd]
  have h1 : (red k).comp (d.evalOs' _ hs) = x.evalOs := by
    apply ptOs_map_injective
    rw [← map_map, ptOs_map_evalOs', hd, ptOs_map_evalOs]
  have h2 : (d.evalOs' _ hs).comp (f.mapOs x.support) =
      (algebraMap k _).comp (x.evalOs.comp (f.mapOs x.support)) := by
    apply ptOs_map_injective
    rw [← map_map, ← pt_ptOs, ← pt_map, ptOs_map_evalOs', hf,
      ← map_map, ← map_map, ← pt_ptOs, ← pt_map _ (X.ptOs _), ptOs_map_evalOs]
  obtain ⟨v, hv⟩ := RingHom.Tangent.exists_dualHom _ h1 h2
  exact ⟨v, by rw [dualPt, hv, ptOs_map_evalOs']⟩

lemma zero_dualPt : (0 : f.Tangent x).dualPt = x.map (algebraMap k _) := by
  have hd : (0 : f.Tangent x).dualHom = (algebraMap k _).comp x.evalOs := by
    ext <;> simp
  rw [dualPt, hd, ← map_map, ptOs_map_evalOs]

end Tangent

open scoped TensorProduct

section square

variable {Y T : Scheme.{u}} {g : Y ⟶ T} {w : Y.pt k}

lemma dPt_dualPt (a : X ⟶ Y) (b : S ⟶ T) (h : a ≫ g = f ≫ b)
    (e : a.pt x = w) (v : f.Tangent x) :
    (a.dPt b h e v).dualPt = a.pt v.dualPt := by
  subst w
  apply eq_of_eval _ _ (by rw [Tangent.support_dualPt, support_pt, support_pt,
    Tangent.support_dualPt])
  intro s
  rw [Tangent.eval_dualPt, eval_pt, dPt_raw, eval_pt, Tangent.eval_dualPt]

omit [IsLocalRing k] in
private lemma pb_ext {a : X ⟶ Y} {b : S ⟶ T} (sq : IsPullback a f g b)
    {p q : X.pt k} (h : a.pt p = a.pt q) (h' : f.pt p = f.pt q) : p = q :=
  Scheme.pt.ext (sq.hom_ext (congrArg Scheme.pt.hom h) (congrArg Scheme.pt.hom h'))

omit [IsLocalRing k] in
private lemma pb_dual {a : X ⟶ Y} {b : S ⟶ T} (sq : IsPullback a f g b)
    {p : Y.pt k[ε]} {q : S.pt k[ε]} (hp : p.map (red k) = a.pt x)
    (hq : q.map (red k) = f.pt x) (he : g.pt p = b.pt q) :
    ∃ d : X.pt k[ε], d.map (red k) = x ∧ a.pt d = p ∧ f.pt d = q := by
  let d : X.pt k[ε] := ⟨sq.lift _ _ (congrArg Scheme.pt.hom he)⟩
  have ha : a.pt d = p := Scheme.pt.ext (sq.lift_fst ..)
  have hf : f.pt d = q := Scheme.pt.ext (sq.lift_snd ..)
  exact ⟨d, pb_ext sq (by rw [pt_map, ha, hp]) (by rw [pt_map, hf, hq]), ha, hf⟩

/-- Differential with the identity as base map. -/
def relD (a : X ⟶ Y) {f : X ⟶ S} {g : Y ⟶ S} (h : a ≫ g = f)
    (hx : a.pt x = w) : f.Tangent x →ₗ[k] g.Tangent w :=
  a.dPt (𝟙 S) (h.trans (Category.comp_id _).symm) hx

@[simp]
lemma relD_raw (a : X ⟶ Y) {g : Y ⟶ S} (h : a ≫ g = f)
    (hx : a.pt x = w) (v : f.Tangent x) (s : Y.Raw) :
    (a.relD h hx v).raw s = v.raw (a.rawMap s) :=
  dPt_raw ..

lemma relD_dualPt (a : X ⟶ Y) {g : Y ⟶ S} (h : a ≫ g = f)
    (hx : a.pt x = w) (v : f.Tangent x) :
    (a.relD h hx v).dualPt = a.pt v.dualPt :=
  dPt_dualPt ..

lemma bijective_prod_relD {a : X ⟶ Y} {b : X ⟶ T} {g : Y ⟶ S} {q : T ⟶ S}
    (sq : IsPullback a b g q)
    (ha : a ≫ g = f) (hb : b ≫ q = f) {z : T.pt k}
    (hw : a.pt x = w) (hz : b.pt x = z) :
    Function.Bijective ((a.relD ha hw).prod (b.relD hb hz)) := by
  subst w z
  constructor
  · intro u v e
    apply Tangent.dualPt_injective
    simp only [LinearMap.prod_apply, Function.prod, Prod.mk.injEq] at e
    exact pb_ext sq
      (by simpa only [relD_dualPt] using congrArg Tangent.dualPt e.1)
      (by simpa only [relD_dualPt] using congrArg Tangent.dualPt e.2)
  · rintro ⟨u, v⟩
    obtain ⟨d, hd, h1, h2⟩ := pb_dual sq u.map_red_dualPt v.map_red_dualPt
      (by rw [Tangent.pt_dualPt, Tangent.pt_dualPt, ← pt_comp, ← pt_comp, sq.w])
    have hf : f.pt d = (f.pt x).map (algebraMap k _) := by
      rw [← ha, pt_comp, h1, Tangent.pt_dualPt, pt_comp]
    obtain ⟨t, rfl⟩ := Tangent.exists_dualPt d hd hf
    refine ⟨t, ?_⟩
    rw [LinearMap.prod_apply, Function.prod, Prod.mk.injEq]
    exact ⟨Tangent.dualPt_injective (by rw [relD_dualPt, h1]),
      Tangent.dualPt_injective (by rw [relD_dualPt, h2])⟩

lemma SmoothAt.surjective_relD {a : X ⟶ Y} {g : Y ⟶ S} (h : a ≫ g = f)
    (hx : a.pt x = w) (ha : a.SmoothAt x.support) :
    Function.Surjective (a.relD h hx) := by
  subst w
  intro v
  obtain ⟨d, hd, he⟩ := ha.lift (p := red k) red_surjective red_nilpotent
    (a := x) rfl v.map_red_dualPt
  have hf : f.pt d = (f.pt x).map (algebraMap k _) := by
    rw [← h, pt_comp, he, Tangent.pt_dualPt, pt_comp]
  obtain ⟨u, rfl⟩ := Tangent.exists_dualPt d hd hf
  exact ⟨u, Tangent.dualPt_injective (by rw [relD_dualPt, he])⟩

/-- Include vertical tangent vectors. -/
def vertIncl (a : X ⟶ Y) {f : X ⟶ S} (g : Y ⟶ S) (h : a ≫ g = f)
    (x : X.pt k) : a.Tangent x →ₗ[k] f.Tangent x :=
  dPt (𝟙 X) g (by rw [Category.id_comp, h]) (pt_id x)

@[simp] lemma vertIncl_raw (a : X ⟶ Y) (g : Y ⟶ S) (h : a ≫ g = f)
    (v : a.Tangent x) (s : X.Raw) : (a.vertIncl g h x v).raw s = v.raw s := by
  rw [vertIncl, dPt_raw, id_rawMap, RingHom.id_apply]

lemma vertIncl_injective (a : X ⟶ Y) (g : Y ⟶ S) (h : a ≫ g = f)
    (x : X.pt k) : Function.Injective (a.vertIncl g h x) := fun _ _ e ↦
  Tangent.ext_raw fun s ↦ by
    rw [← vertIncl_raw a g h, e, vertIncl_raw]

lemma exact_vertIncl_relD (a : X ⟶ Y) (g : Y ⟶ S) (h : a ≫ g = f)
    (hx : a.pt x = w) :
    Function.Exact (a.vertIncl g h x) (a.relD h hx) := by
  subst w
  intro v
  constructor
  · intro e
    have hd : a.pt v.dualPt = (a.pt x).map (algebraMap k _) := by
      simpa only [relD_dualPt, Tangent.zero_dualPt] using congrArg Tangent.dualPt e
    obtain ⟨t, ht⟩ := Tangent.exists_dualPt v.dualPt v.map_red_dualPt hd
    exact ⟨t, Tangent.dualPt_injective (by rw [vertIncl, dPt_dualPt, pt_id, ht])⟩
  · rintro ⟨t, rfl⟩
    exact Tangent.ext_raw fun s ↦ by simp

end square

end AlgebraicGeometry.Scheme.Hom
