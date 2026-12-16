module

public import OAI.NumberTheory.Beal.WindowPrice.Read
public import OAI.NumberTheory.Beal.Band
public import OAI.NumberTheory.Beal.Cone.Environment
public import OAI.NumberTheory.Beal.Cut
public import OAI.NumberTheory.Beal.LocalModel
public import OAI.NumberTheory.Beal.ProbeCalculus.Definitions
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws
public import OAI.NumberTheory.Beal.Profile.Band
public import OAI.NumberTheory.Beal.Profile.Definitions
public import OAI.NumberTheory.Beal.Profile.Shape
public import OAI.NumberTheory.Beal.ScaledModel
public import OAI.NumberTheory.Beal.ScaledModel.ProfileRealization
public import OAI.NumberTheory.Beal.ScaledModel.Series
public import OAI.NumberTheory.Beal.SectorTap.Definitions
public import OAI.NumberTheory.Beal.SectorTap.Exact
public import OAI.NumberTheory.Beal.WindowPrice.Test
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import OAI.NumberTheory.Transcendence.Tensor.Price
public import OAI.NumberTheory.Beal.Profile.Rules

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

namespace WindowPrice
open Filter

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {L} {W : World L.series} {x : W.Val (fun _ => X)}

theorem Tap.sees_read {t : Tap K A} {h : ℝ} :
    W.Sees (t.read L h) x ↔ W.Assigns (fun _ => A) x ∧
      W.HasTapMod t.cut h t.m (fun j ω => t.x (x j ω)) :=
  World.sees_tapMod t.typed

omit [Finite X] [Nonempty X] in
theorem Win.glob_typed (w : Win K A) :
    ∀ᶠ j in L.U, A.Typed w.cut.I (fun y => L.glob j (w.x y)) :=
  Eventually.of_forall fun _ => w.typed.post _

theorem Win.sees_read {w : Win K A} {D : Band} {h s : ℝ} :
    W.Sees (w.read L D h s) x ↔ W.Assigns (fun _ => A) x ∧
      L.RealizesProfile W w.cut (D.lid 0 h s) (fun j ω => w.x (x j ω)) := by
  rw [read, World.sees_read w.glob_typed]
  exact and_congr_right fun hx =>
    ⟨fun hh => ⟨hx.typed (Eventually.of_forall fun _ => w.typed), hx.zero.map _, hh⟩, (·.has)⟩

end WindowPrice
end OAI.NumberTheory.Beal
