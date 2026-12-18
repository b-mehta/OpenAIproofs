module

public import OAI.NumberTheory.Beal.Jets.Tap
public import OAI.NumberTheory.Beal.Jets.PrismLift
public import OAI.NumberTheory.Beal.ScaledModel.Padic
import OAI.NumberTheory.Beal.Jets.WittGerm
public import OAI.NumberTheory.ABC.Witt.Vec
public import OAI.NumberTheory.Beal.JetBounds.Frame
public import OAI.NumberTheory.Beal.JetBounds.Lower
public import OAI.NumberTheory.Beal.Jets.LateGhost
public import OAI.NumberTheory.Beal.Jets.Prism
public import OAI.NumberTheory.Beal.LocalModel
public import OAI.NumberTheory.Beal.Residue
public import OAI.NumberTheory.Beal.ScaledModel
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import OAI.NumberTheory.Transcendence.Arith.Place.FixedEmbedding
public import OAI.NumberTheory.ABC.Witt.Shape
public import OAI.NumberTheory.Beal.Angle
public import OAI.NumberTheory.Beal.Asymptotic
public import OAI.NumberTheory.Beal.Band
public import OAI.NumberTheory.Beal.Cone.Sector
public import OAI.NumberTheory.Beal.JetBounds.Strip
public import OAI.NumberTheory.Beal.ProbeCalculus.Definitions
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws
public import OAI.NumberTheory.Beal.ProbeCalculus.Series
public import OAI.NumberTheory.Beal.Profile.Band
public import OAI.NumberTheory.Beal.Profile.Rules
public import OAI.NumberTheory.Beal.Profile.Shape
public import OAI.NumberTheory.Beal.ScaledModel.Series
public import OAI.NumberTheory.Transcendence.Tensor.Price

section
-- merged from OAI.NumberTheory.Beal.Jets.Place

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets.Build

open OAI.NumberTheory.Transcendence.Arith NumberField Filter OAI.NumberTheory.ABC.Witt

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) (b : Budget v.resPrime) {P : Prism v.resPrime K}

local notation "p" => v.resPrime.val
local notation "u" => Z.U.toFilter
local notation "G" => GermRing u
local notation "mk" => GermRing.mk u

/-- Properties of the placement needed in building the frame. -/
public structure Placed (C : Coeff Z.U P.R (X Z b)) : Prop where
  compatibility (x : 𝓞 K) :
    ∀ᶠ j in Z.U, C.rep (P.of x) j = lit Z b j (modO _ x)
  teich {x} (hx : P.isTeich x) (hne : x ≠ 0) :
    ∃ z : ℂ_[p], ‖z‖ ≤ 1 ∧ z ≠ 0 ∧
      (∀ i, P.w i x = (p:ℝ)^(2*b.n) * (-Real.log ‖z‖)) ∧
      ∀ᶠ j in Z.U, C.rep x j = Over.l (W.teich (Red.mk p (Z.sec z j)))
  eta (s : ℕ) (τ : Gal(K/ℚ)) :
    ∀ᶠ j in Z.U, listen Z b s τ j (C.rep (P.eta (s, emb v τ)) j) = 0

private def sectionHom : OC v.resPrime →+* G Z.R where
  toFun x := mk (Z.sec x)
  map_one' := by
    rw [← map_one mk, GermRing.eq]
    exact Eventually.of_forall Z.sec_one
  map_zero' := by
    rw [GermRing.eq_zero]
    exact Eventually.of_forall Z.sec_zero
  map_add' x y := by
    rw [← map_add, GermRing.eq]
    exact Z.sec_add x.property y.property
  map_mul' x y := by
    rw [← map_mul, GermRing.eq]
    exact Z.sec_mul x.property y.property

private def sectionRed (k : ℕ) :
    OC v.resPrime →+* G (fun j => Red k (Z.R j)) :=
  (GermRing.map (fun _ => Red.mk k)).comp (sectionHom Z)

private lemma sectionRed_def (k : ℕ) (x : OC v.resPrime) :
    sectionRed Z k x = mk (fun j => Red.mk k (Z.sec x j)) :=
  GermRing.map_mk _ _

private structure PlacedGerm (φ : P.R →+* G (X Z b)) : Prop where
  of (x : 𝓞 K) : φ (P.of x) = mk (fun _ => Over.r x)
  teich {x} (hx : P.isTeich x) :
    ∃ z : OC v.resPrime, φ x = mk (fun j => Over.l (W.teich (Red.mk p (Z.sec z j)))) ∧
      ∀ σ, P.ev (0, σ) x = (z : ℂ_[p]) ^ (p ^ (2*b.n))

private theorem exists_germ (h : P.Lifts) : ∃ φ, PlacedGerm (P := P) Z b φ := by
  let o : 𝓞 K →+* G (X Z b) := (mk).comp (RingHom.pi (fun _ => Over.r))
  let f : WittVector p (G (fun j => Red p (Z.R j))) →+* G (X Z b) :=
    (GermRing.map (fun _ => Over.l)).comp GermRing.witt
  obtain ⟨φ,ho,ht⟩ := h.lift (2*b.n) (GermRing.cast_zero (fun _ => Red.cast_self))
    (sectionRed Z p) o f
  refine ⟨φ, ho, fun {x} hx => ?_⟩
  obtain ⟨z,hz,he⟩ := ht x hx
  refine ⟨z,?_,he⟩
  unfold f at hz
  rw [hz, sectionRed_def, RingHom.comp_apply, GermRing.witt_teich, GermRing.map_mk]

private def evalHom (i : Slot v.resPrime K) : P.R →+* G (Q Z b) :=
  (sectionRed Z (p^b.n)).comp ((P.ev i).codRestrict (OC v.resPrime) (P.norm_ev_le_one i))

private lemma evalHom_def (i : Slot v.resPrime K) (x : P.R) :
    evalHom Z b i x = mk (fun j => Red.mk _ (Z.sec (P.ev i x) j)) :=
  sectionRed_def Z _ _

private lemma eval_germ (h : P.Lifts) {φ} (hφ : PlacedGerm (P := P) Z b φ)
    (s : ℕ) (τ : Gal(K/ℚ)) :
    (GermRing.map (listen Z b s τ)).comp φ = evalHom Z b (s, emb v τ) := by
  apply h.hom_ext
  · refine ⟨b.n, ?_⟩
    rw [← Nat.cast_pow]
    exact GermRing.cast_zero (fun _ => Red.cast_self)
  · intro x
    rw [RingHom.comp_apply, hφ.of, GermRing.map_mk, evalHom_def, P.ev_of, GermRing.eq]
    refine Eventually.of_forall fun j => ?_
    rw [listen_r, branch_def, emb_apply, ← Z.sec_embedding]
    rfl
  · intro x hx
    obtain ⟨z,hz,he⟩ := hφ.teich hx
    have he' : P.ev (s, emb v τ) x = (z : ℂ_[p]) ^ (p ^ (2*b.n+s)) := by
      rw [pow_add, pow_mul, ← he (emb v τ)]
      simpa only [zero_add] using P.teich_consistent hx 0 s (emb v τ) (emb v τ)
    rw [RingHom.comp_apply, hz, GermRing.map_mk, evalHom_def, he', GermRing.eq]
    filter_upwards [Z.sec_pow z.property (p^(2*b.n+s))] with j hj
    rw [listen_l, late, W.late_teich, hj]

public theorem place (h : P.Lifts) : ∃ C, Placed (P := P) Z b C := by
  obtain ⟨φ,hφ⟩ := exists_germ Z b h
  choose f hf using fun x => GermRing.surj _ (φ x)
  let C : Coeff Z.U P.R (X Z b) := {
    rep := f
    one := (GermRing.eq (y := 1)).mp (by rw [hf, map_one, map_one])
    add := fun x y => (GermRing.eq (y := f x + f y)).mp (by rw [hf, map_add, map_add, hf, hf])
    mul := fun x y => (GermRing.eq (y := f x * f y)).mp (by rw [hf, map_mul, map_mul, hf, hf])
  }
  refine ⟨C, ⟨?_, ?_, ?_⟩⟩
  · intro x
    simpa only [lit_modO] using GermRing.eq.mp ((hf _).trans (hφ.of x))
  · intro x hx hne
    obtain ⟨z,hz,he⟩ := hφ.teich hx
    refine ⟨z, z.property, ?_, ?_, GermRing.eq.mp ((hf _).trans hz)⟩
    · intro h0
      exact P.teich_ne hx hne (0, emb v 1)
        (by rw [he, h0, zero_pow (pow_ne_zero _ v.resPrime.prop.ne_zero)])
    · intro i
      rw [P.teich_w hx i (0, i.2), Prism.w, he, norm_pow, Real.log_pow]
      simp
  · intro s τ
    have := DFunLike.congr_fun (eval_germ Z b h hφ s τ) (P.eta (s, emb v τ))
    rw [RingHom.comp_apply, ← hf, GermRing.map_mk, evalHom_def,
      P.ev_eta_self, GermRing.eq] at this
    simpa using this

end OAI.NumberTheory.Beal.Jets.Build
end

end

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets.Build

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter OAI.NumberTheory.ABC.Witt

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) [Z.WindowLaws] (hκ : 0 < κ) (b : Budget v.resPrime)
variable {k s : ℕ}

local notation "p" => v.resPrime.val

open Over

private lemma has_focus_sup {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {A Y : ι → Type} [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
    {I J : Sector} (h : J ≤ I)
    {D : Type} (s : Finset D) (P : BProbe L J Y)
    (f : D → ∀ i, A i →+ Y i) {W : World L} {x : W.Val A} :
    W.Has ((s.sup (fun d => P.pull (f d))).raw.focus I 0) x ↔
      W.Has (Probe.tap 0 : Probe L I _) x ∧
      ∀ d ∈ s, W.Has (P.raw.focus I 0) (fun i ω => f d i (x i ω)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Probe.focus_tap _ h]
  | @insert d s _ ih =>
    rw [Finset.sup_insert, BProbe.raw_sup, Probe.focus_sup _ _ _ h, World.has_sup, ih,
      BProbe.raw_pull, ← Probe.pull_focus _ _ _ h, World.has_pull,
      Finset.forall_mem_insert, and_and_and_comm, and_self]

/-- Main profile at the frame. -/
def mainProbe (I : Sector) (g : Strip b) : BProbe Z.series I (X Z b) :=
  Finset.univ.sup (fun i => (base Z hκ b I g).pull (fun _ => proj i))

variable {Z b hκ} {I J : Sector} {Ω : World Z.series} {g : Strip b}
variable {x y : Ω.Val (X Z b)}

local notation "F" => mainProbe Z hκ b
local notation "B" => base Z hκ b
local notation "M" => deep Z hκ b le_rfl

lemma tracks_main : Tracks (F I) :=
  tracks_finset_sup _ (fun _ => ((M).tracks I).pull _)

lemma has_focus_main (h : J ≤ I) :
    Ω.Has ((F J g).raw.focus I 0) x ↔
      Ω.Has (Probe.tap 0 : Probe Z.series I _) x ∧
      ∀ i, Ω.Has ((B J g).raw.focus I 0) (fun j ω => proj i (x j ω)) := by
  rw [mainProbe, has_focus_sup h]
  simp

lemma has_main :
    Ω.Has (F I g).raw x ↔
      Ω.Has (Probe.tap 0 : Probe Z.series I _) x ∧
      ∀ i, Ω.Has (B I g).raw (fun j ω => proj i (x j ω)) := by
  simpa only [Probe.focus_self] using
    has_focus_main (hκ := hκ) (J := I) (x := x) (g := g) le_rfl

lemma cap_main :
    (F I g).cap = b.n * (Module.finrank ℚ K * g.area) := by
  let P := Probe.pi (fun _ : Ix K => (B I g).raw)
  have e : (F I g).raw = P.pull 0 (fun _ => equiv.toAddMonoidHom) := by
    unfold P
    apply le_antisymm <;> refine Probe.le_iff.mpr (fun W z => ?_) <;>
      rw [World.has_pull, World.has_pi, has_main] <;> exact id
  have hp : Probe.tap 0 ≤ P := Probe.le_iff.mpr (fun W z hz =>
    World.has_tap.mpr ⟨hz.typed, World.at_pi.mpr (fun i =>
      (World.has_tap.mp ((World.has_pi.mp hz i).mono (B I g).floor)).2)⟩)
  have c : (F I g).cap = ∑ _i : Ix K, (B I g).cap := by
    apply BProbe.scale_inj Z.U I
    rw [BProbe.scale_cap, e, ← Probe.cap_zero,
      Probe.cap_pull_of_surjective _ _ hp (Eventually.of_forall (fun _ => equiv.surjective)),
      Probe.cap_zero, map_sum]
    simp only [P, Probe.len_pi, BProbe.scale_cap]
  rw [c, Finset.sum_const, base, Project.cap]
  simp [Ix, mul_left_comm]

lemma has_main_mul (hx : Ω.Has (F I g).raw x) (y : ∀ j, X Z b j) :
    Ω.Has (F I g).raw (fun j ω => y j * x j ω) := by
  obtain ⟨ht,hb⟩ := has_main.mp hx
  refine has_main.mpr ⟨BProbe.tap_map ht _, fun i => ?_⟩
  refine (World.has_sum (d := Finset.univ) (fun k _ =>
    (M).has_mul (fun j => proj i (y j * r (basis K k))) (hb k))).congr
    (Eventually.of_forall (fun j => funext fun ω => ?_))
  rw [proj_mul_left, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)

lemma stable_main (z : ∀ j, X Z b j) :
    (F I g).pull (fun j => .mulLeft (z j)) ≤ F I g :=
  BProbe.le_iff.mpr fun _ _ hx =>
    BProbe.has_pull.mpr ⟨hx.mono (F I g).floor, has_main_mul hx z⟩

lemma gate_main (a : Angle) {f g h : Strip b} (he : Strip.Gate a f g h)
    (hx : Ω.Has (F a.left f).raw x) (hy : Ω.Has (F a.right g).raw y) :
    Ω.Has ((F a.mid h).raw.focus a.all 0) (x * y) := by
  refine (has_focus_main a.mid_le).mpr ⟨?_, fun i => ?_⟩
  · obtain ⟨tx,ax⟩ := World.has_tap.mp (has_main.mp hx).1
    obtain ⟨ty,ay⟩ := World.has_tap.mp (has_main.mp hy).1
    exact World.has_tap.mpr ⟨(tx.mono a.left_le).map₂ (ty.mono a.right_le) _, ax.map₂ ay _⟩
  · refine (World.has_sum (d := Finset.univ) (fun k _ =>
      (M).gate a he ((has_main.mp (has_main_mul hx (fun _ => r (basis K k)))).2 i)
        ((has_main.mp hy).2 k))).congr (Eventually.of_forall (fun j => funext fun ω => ?_))
    rw [Pi.mul_apply, Pi.mul_apply, proj_mul_left, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Pi.mul_apply, Pi.mul_apply, mul_comm, mul_comm _ (x j ω)]

lemma saturate_main {D : Band} {t : ℝ} (hD : Period v.resPrime D) (hg : g.Flat D t) :
    (F I g).pull (fun j => (lit Z b j).toAddMonoidHom) = BProbe.tap t := by
  refine le_antisymm ((BProbe.le_tap hg.1).mpr ((tracks_main.ceil hg.ceil).pull hg.1 _))
    (BProbe.le_iff.mpr fun W z hz => ?_)
  obtain ⟨ht,hz'⟩ := BProbe.has_pull.mp hz
  obtain ⟨tz,az⟩ := World.has_tap.mp ht
  rw [BProbe.raw_tap hg.1, World.has_tap]
  let e := ModO.equiv (basis K) (p^b.n)
  have a : W.At (up t) (fun j ω => e (z j ω)) := by
    let c (j : Z.ι) := ZMod.castHom (ringChar.dvd (t_cast Z b.n j)) (T Z b.n j)
    refine World.at_pi.mpr fun i => base_at Z hκ b hD hg c _
      (tz.map (fun _ z => e z i)) (az.map (fun _ z => e z i))
      (((has_main.mp hz').2 i).congr
        (Eventually.of_forall fun j => funext fun ω => by
          obtain ⟨w, hw⟩ := modO_surjective (z j ω)
          change proj i (lit Z b j _) = _
          rw [← hw, lit_modO, ← literal_modO (t_cast Z b.n j)]
          exact literal_proj _ (c j) _ i))
  exact ⟨tz, (a.map (fun _ => e.symm)).congr
    (Eventually.of_forall fun _ => funext fun _ => e.symm_apply_apply _)⟩

lemma teich_main {P : Prism v.resPrime K} {C : Coeff Z.U P.R (X Z b)}
    (hC : Placed Z b C)
    (I : Sector) {c} (s : Slot v.resPrime K) {f g : Strip b}
    (hc : P.isTeich c) (hne : c ≠ 0)
    (hg : ∀ r, 0 < r → g r = max 0 (f r - P.w s c / r)) :
    (F I f).pull (C.act c) = F I g := by
  obtain ⟨z,hz,hn,hw,he⟩ := hC.teich hc hne
  rw [hw s] at hg
  rw [mainProbe, mainProbe, BProbe.pull_finset_sup]
  refine Finset.sup_congr rfl (fun i _ => ?_)
  rw [← base_teich Z hκ b I hz hn hg, BProbe.pull_pull, BProbe.pull_pull]
  refine BProbe.pull_congr _ (he.mono fun j hj x => ?_)
  change proj i (C.rep c j * x) = _
  rw [hj, proj_l_mul]
  rfl

end OAI.NumberTheory.Beal.Jets.Build
