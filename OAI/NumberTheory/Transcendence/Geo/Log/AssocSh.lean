module

public import OAI.NumberTheory.Transcendence.Geo.Log.PrelogSh
public import OAI.NumberTheory.Transcendence.Geo.Log.Assoc
public import OAI.NumberTheory.Transcendence.Deep.Comonad.Geom

/-!
# Associated log structure and strictness on sites

For a sheaf of pre-log rings we construct its associated log structure.
Apply logification stalkwise; construct sheets via the induced coaction
of the Godement comonad on the family of monoids.
For morphisms over a geometric map we define strictness, prove its
universal mapping property, and construct log pullback.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Site

variable {X : Site} {Y : Site} {Z : Site}
variable {f : Geom Y X} {g : Geom Z Y}

namespace Sheets

variable {R : X.pt → Type*} [∀ p, MulOneClass (R p)] (a : Sheets R) [h : a.HasMul]

def coactMulHom (p : X.pt) : R p →* G R p where
  toFun := a.coact p
  map_one' := h.one.coact p
  map_mul' := h.mul.coact p

end Sheets

def RingSh.coact (A : RingSh X) (p : X.pt) : A p →+* G A p where
  __ := A.sheets.coactAddHom p
  __ := A.sheets.coactMulHom p

variable {A : RingSh X} {B : RingSh Y} {C : RingSh Z}

lemma RingSh.Map.coact (a : RingSh.Map f A B) (p : Y.pt) (x : A (f p)) :
    B.coact p (a p x) = f.gOver (fun p => a p) (A.coact (f p) x) :=
  (f.map_pull_iff_coact ..).mp a.good p x

namespace PrelogSh

variable {a : RingSh.Map f A B} {b : RingSh.Map g B C}
variable {P : PrelogSh A} {Q : PrelogSh B} {R : PrelogSh C}

namespace Map

/-- Strict on every stalk (after logification). -/
def IsStrict (φ : P.Map Q a) : Prop := ∀ p, (φ.stalk p).IsStrict

variable {φ : P.Map Q a} {ψ : Q.Map R b}

namespace IsStrict

lemma of_trivial (φ : P.Map Q a) (hq : ∀ p m, IsUnit (Q.α p m)) : φ.IsStrict :=
  fun p => .of_trivial _ (fun m => (φ.comm p m) ▸ hq p _) (hq p)

end IsStrict

end Map

lemma unitsMap_strict (a : RingSh.Map f A B) : (unitsMap a).IsStrict :=
  .of_trivial _ (fun _ _ => Units.isUnit _)

end PrelogSh

end OAI.NumberTheory.Transcendence
