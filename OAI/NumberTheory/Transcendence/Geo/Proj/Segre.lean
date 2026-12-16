module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Tautological
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Segre embedding

Prove it is mono from homogeneous coordinates. For finite index types
we conclude it is a closed immersion by properness.
-/

public section
noncomputable section

open CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.PSpace

/-- The Segre embedding. -/
def segre (ι κ : Type) : PSpace ι ⨯ PSpace κ ⟶ PSpace (ι × κ) :=
  ((generates_pull_X prod.fst).mul (generates_pull_X prod.snd)).hom

variable {ι κ : Type} {T : Scheme.{0}}

local notation "p" => (prod.fst : PSpace ι ⨯ PSpace κ ⟶ _)
local notation "q" => (prod.snd : PSpace ι ⨯ PSpace κ ⟶ _)

variable (ι κ)

theorem hasCoords_segre :
    HasCoords (segre ι κ)
      (fun ij => (p).rawMap (X ij.1) * (q).rawMap (X ij.2)) :=
  LineBundle.Generates.hasCoords _

variable {ι κ}

theorem hasCoords_comp_segre (f : T ⟶ PSpace ι ⨯ PSpace κ) :
    HasCoords (f ≫ segre ι κ)
      (fun ij => (f ≫ p).rawMap (X ij.1) * (f ≫ q).rawMap (X ij.2)) := by
  simpa only [map_mul, Scheme.Hom.comp_rawMap, RingHom.comp_apply]
    using (hasCoords_segre ι κ).comp f

private lemma factor_eq {f g : T ⟶ PSpace ι} {b b' : κ → T.Raw}
    {L : T.Line} (hb : L.Generates b) (c : T.Raw)
    (e : ∀ i j, c * (g.rawMap (X i) * b' j) = f.rawMap (X i) * b j) :
    f = g := by
  apply ((hasCoords_pull_X f).eq_iff_cross (hasCoords_pull_X g)).mpr
  intro i i'
  apply hb.cancel
  intro j
  rw [mul_right_comm _ _ (b j), ← e, mul_right_comm (f.rawMap _) _ (b j), ← e]
  ac_rfl

theorem segre_mono (ι κ : Type) : Mono (segre ι κ) := by
  constructor
  intro T f g e
  obtain ⟨u, hu⟩ := ((hasCoords_comp_segre g).eq_iff (hasCoords_comp_segre f)).mp e.symm
  exact prod.hom_ext
    (factor_eq (b' := fun j => (g ≫ prod.snd).rawMap (X j))
      (generates_pull_X (f ≫ prod.snd)) u.val (fun i j => hu (i,j)))
    (factor_eq (b' := fun i => (g ≫ prod.fst).rawMap (X i))
      (generates_pull_X (f ≫ prod.fst)) u.val (fun j i => by
        rw [mul_comm ((g ≫ prod.snd).rawMap _), mul_comm ((f ≫ prod.snd).rawMap _)]
        exact hu (i,j)))

instance [Finite ι] [Finite κ] : IsClosedImmersion (segre ι κ) := by
  rw [IsClosedImmersion.iff_isProper_and_mono]
  refine ⟨?_, segre_mono ι κ⟩
  rw [← IsProper.comp_iff (g := terminal.from _),
    Subsingleton.elim (segre ι κ ≫ _) (p ≫ terminal.from _)]
  infer_instance

end AlgebraicGeometry.PSpace
