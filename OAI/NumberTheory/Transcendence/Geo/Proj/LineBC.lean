module

public import OAI.NumberTheory.Transcendence.Geo.Proj.LinePull
public import OAI.NumberTheory.Transcendence.Geo.ModSh.BC

/-!
# Line bundle pullback is base change of modules
-/

public section

namespace OAI.NumberTheory.Transcendence

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : RingSh (TopSite X)} {S : RingSh (TopSite Y)}
variable {f : C(X, Y)} (φ : RingSh.Map (TopSite.map f) S R)

theorem RingSh.Map.isBC_mapLine (L : LineBundle S) :
    (φ.mapLine L).IsBC := φ.isBC_toMod

end OAI.NumberTheory.Transcendence
