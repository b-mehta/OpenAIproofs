module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Push
public import Mathlib.CategoryTheory.Sites.Equivalence

/-!
# Equivalence with Mathlib site sheaves

* `Site.topology`, `mem_topology_iff`: jointly surjective on our chosen points.
* `Sh.presheaf`: chart sections with their restriction maps. Always a sheaf.
* `Sh.toSheaf h` also allows giving any topology equal to the above.
* `Site.shFunctor`: fully faithful, equivalence when stalk universe ≥ site.
* `Site.unitAssocSh`: natural transformation to germ chart sections, locally
  bijective; this exhibits our concrete associated sheaf as sheafification.

Category typeclass instances under scope `OAI.NumberTheory.Transcendence.ToposInterop`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence

open CategoryTheory Opposite

universe u v

namespace Site

variable (S : Site)

def topology : GrothendieckTopology S.Obj where
  sieves U := {R | ∀ p (x : S.ptOver U p),
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧ R.arrows i}
  top_mem' U _ x := ⟨U,x,𝟙 U,S.map_id ..,trivial⟩
  pullback_stable' {_ _ R} f h p x := by
    obtain ⟨V,y,g,e,hg⟩ := h p (S.map f p x)
    obtain ⟨W,z,i,j,ei,_,sq⟩ := S.refine_square f g x y e.symm
    refine ⟨W,z,i,ei,show R.arrows (i ≫ f) from ?_⟩
    rw [sq]
    exact R.downward_closed hg j
  transitive' _ _ h _ k p x := by
    obtain ⟨V,y,f,rfl,hf⟩ := h p x
    obtain ⟨W,z,g,rfl,hg⟩ := k hf p y
    exact ⟨W,z,g ≫ f,S.map_comp ..,hg⟩

lemma mem_topology_iff {U : S.Obj} (R : Sieve U) :
    R ∈ S.topology U ↔ ∀ p (x : S.ptOver U p),
      ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧ R.arrows i :=
  Iff.rfl

end Site

variable {S : Site.{u}}

namespace Sh

@[implicit_reducible]
def presheaf (A : Sh.{u,v} S) : S.Objᵒᵖ ⥤ Type (max u v) where
  obj U := A.sheets.Sec U.unop
  map f := ↾(fun s => s.res f.unop)
  map_id _ := by ext s p x; exact congrArg (s p) (S.map_id ..)
  map_comp _ _ := by ext s p x; exact congrArg (s p) (S.map_comp ..)

theorem isSheaf (A : Sh S) : Presheaf.IsSheaf S.topology A.presheaf := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro U R h s hs
  rw [S.mem_topology_iff] at h
  have step (p : S.pt) (x : S.ptOver U p) :
      ∃ a : A p, ∀ (V : S.Obj) (y : S.ptOver V p) (f : V ⟶ U) hf,
        S.map f p y = x → a = (s f hf : A.sheets.Sec V).app p y := by
    obtain ⟨V,y,f,rfl,hf⟩ := h p x
    refine ⟨(s f hf : A.sheets.Sec V).app p y, fun W z g hg e => ?_⟩
    obtain ⟨Z,w,i,j,rfl,rfl,sq⟩ := S.refine_square f g y z e.symm
    exact congrArg (fun t : A.sheets.Sec Z => t p w) (hs i j hf hg sq)
  choose a ha using step
  have good : A.sheets.Good a := by
    apply A.sheets.locality
    intro p x
    obtain ⟨V,y,f,e,hf⟩ := h p x
    refine ⟨V,y,f,e,(s f hf : A.sheets.Sec V).good.congr fun q z => ?_⟩
    exact (ha _ _ _ z f hf rfl).symm
  refine ⟨A.sheets.mkSec a good, ?_, fun t ht => ?_⟩
  · intro V f hf
    exact Sheets.Hom.ext (funext fun p => funext fun y => ha p _ _ y f hf rfl)
  · refine Sheets.Hom.ext (funext fun p => funext fun x => ?_)
    obtain ⟨V,y,f,rfl,hf⟩ := h p x
    exact (congrArg (fun z : A.sheets.Sec V => z p y) (ht f hf)).trans
      (ha p _ _ y f hf rfl).symm

variable {A B : Sh.{u,v} S}

def onPresheaf (f : A.Hom B) : A.presheaf ⟶ B.presheaf where
  app _ := ↾(fun s => f.comp s)
  naturality _ _ _ := rfl

theorem bijective_onPresheaf : Function.Bijective (onPresheaf : A.Hom B → _) := by
  constructor
  · intro f g h
    ext p x
    obtain ⟨U,y,s,rfl⟩ := A.sheets.exists_sec x
    exact congrArg (fun k : A.presheaf ⟶ B.presheaf =>
      (k.app (op U) s).app p y) h
  · intro k
    refine ⟨Sheets.ofCharts (fun U => k.app (op U))
      (fun _ _ i s => k.naturality_apply i.op s), ?_⟩
    refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ ?_)
    intro s
    exact Sheets.ofCharts_comp ..

end Sh

end OAI.NumberTheory.Transcendence
