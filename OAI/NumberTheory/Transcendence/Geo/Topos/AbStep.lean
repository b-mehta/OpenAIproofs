module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Push
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Algebra.FiveLemma
public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
public import OAI.NumberTheory.Transcendence.Deep.Comonad.Geom
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbArrow

/-!
# Abelian columns

`A.SectionsOn U` for `U : Sh S`; `A.step n` iterated sky; `A.Cell U n`
sections of step n; coboundary `A.δ`. We inherit step constructions
from complexes using the everywhere-`A`, d=0 complex `A.flatCx`.

Low discontinuous readout: `read0`, `read1`, `read2`, natural
isomorphisms under which the coboundaries become `δ0`, `δ1`.
(Deeper definitional equalities on iterated skies may be
extremely expensive; we derive the index-2 formula from
a recursive evaluation one outer sky layer at a time.)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open Function

variable {S : Site} {T : Site} {R : Site}
variable {K : Type*} {L : Type*} [Ring K] [Ring L] {σ : K →+* L}
variable {U : Sh S} {V : Sh T} {W : Sh R} {U' : Sh S} {U'' : Sh S}
variable {A : AbSh S} {B : AbSh T} {C : AbSh R} {A' : AbSh S} {A'' : AbSh S}

namespace AbSh

abbrev SectionsOn (A : AbSh S) (U : Sh S) := U.sheets.Hom A.sheets

lemma sectionsOn_ext {s t : A.SectionsOn U} (h : ∀ p x, s p x = t p x) : s = t :=
  Sheets.Hom.ext (funext fun p => funext (h p))

namespace Arrow

def onSection (f : A.Arrow B) (k : Sh.Piece f.base U V) :
    A.SectionsOn U →+ B.SectionsOn V where
  toFun s := ⟨fun p x => f.app p (s _ (k.app p x)),
    f.map.comp ((f.base.pull_map s.map).comp k.map)⟩
  map_zero' := sectionsOn_ext fun _ _ => map_zero _
  map_add' _ _ := sectionsOn_ext fun _ _ => map_add ..

end Arrow

def res (A : AbSh S) (k : U'.Hom U) : A.SectionsOn U →+ A.SectionsOn U' :=
  (Arrow.id A).onSection (.ofHom k)

namespace Hom

def onSection (f : A.Hom A') (U : Sh S) :
    A.SectionsOn U →+ A'.SectionsOn U :=
  f.arrow.onSection (.id U)

end Hom
end AbSh

end OAI.NumberTheory.Transcendence
