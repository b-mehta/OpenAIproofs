module

public import OAI.NumberTheory.Beal.Residue
public import OAI.NumberTheory.Beal.Jets.LateGhost
public import OAI.NumberTheory.ABC.Witt.Vec
public import OAI.NumberTheory.Beal.JetBounds.Frame
public import OAI.NumberTheory.Beal.LocalModel
public import OAI.NumberTheory.Beal.ScaledModel
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import OAI.NumberTheory.Transcendence.Arith.Place.FixedEmbedding
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import OAI.NumberTheory.Beal.Cone.AtSite
public import OAI.NumberTheory.Beal.Cone.Leg
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Basic
public import OAI.NumberTheory.Beal.JetBounds.Strip
public import OAI.NumberTheory.Beal.Cone.Environment
public import OAI.NumberTheory.Beal.Cone.Sector
public import OAI.NumberTheory.Beal.ProbeCalculus.Definitions
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws
public import OAI.NumberTheory.Beal.ProbeCalculus.Series
public import OAI.NumberTheory.Transcendence.Tensor.Price
public import OAI.NumberTheory.Beal.Profile.Laws
public import OAI.NumberTheory.Beal.Angle
public import OAI.NumberTheory.Beal.Asymptotic
public import OAI.NumberTheory.Beal.Cut
public import OAI.NumberTheory.Beal.Profile.Definitions
public import OAI.NumberTheory.Beal.Profile.Energy
public import OAI.NumberTheory.Beal.Profile.LogHaar
public import OAI.NumberTheory.Beal.Profile.Radial
public import OAI.NumberTheory.Beal.Profile.Rules
public import OAI.NumberTheory.Beal.Profile.Shape
public import OAI.NumberTheory.Beal.ScaledModel.Series
public import OAI.NumberTheory.ABC.Witt.Shape
public import OAI.NumberTheory.Beal.ProbeCalculus.Push
public import OAI.NumberTheory.Beal.Jets.WittScale
public import OAI.NumberTheory.ABC.Witt.Eval
public import OAI.NumberTheory.Beal.ScaledModel.Padic
public import OAI.NumberTheory.Beal.NeutralSubstitution.Denominators
public import OAI.NumberTheory.Beal.Band
public import OAI.NumberTheory.Beal.Cone.PriceModel
public import OAI.NumberTheory.Beal.Profile.Band
public import OAI.NumberTheory.Beal.Profile.Covers

section
-- merged from OAI.NumberTheory.Beal.Jets.Over

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open NumberField
open scoped TensorProduct

variable (K : Type) [Field K] [NumberField K] (A : Type) [CommRing A]

/-- Extension of coefficients by the ring of integers of K. -/
def Over := A ⊗[ℤ] 𝓞 K
deriving CommRing

namespace Over

variable {K A}

def l : A →+* Over K A := algebraMap A (A ⊗[ℤ] 𝓞 K)
def r : 𝓞 K →+* Over K A := Algebra.TensorProduct.includeRight.toRingHom

abbrev Ix (K : Type) [Field K] [NumberField K] := Fin (Module.finrank ℚ K)

def basis (K : Type) [Field K] [NumberField K] : Module.Basis (Ix K) ℤ (𝓞 K) :=
  (Module.finBasis ℤ (𝓞 K)).reindex (finCongr (RingOfIntegers.rank K))

def equiv : Over K A ≃+ (Ix K → A) :=
  ((basis K).baseChange A).equivFun.toAddEquiv

@[expose] def proj (i : Ix K) : Over K A →+ A :=
  (Pi.evalAddMonoidHom (fun _ => A) i).comp equiv.toAddMonoidHom

instance [Finite A] : Finite (Over K A) := Finite.of_equiv _ equiv.symm.toEquiv

lemma proj_r (i : Ix K) (z : 𝓞 K) :
    proj i (r z) = ((basis K).equivFun z i : A) := by
  change ((basis K).baseChange A).repr (1 ⊗ₜ[ℤ] z) i = _
  rw [Module.Basis.baseChange_repr_tmul, zsmul_eq_mul, mul_one]
  rfl

lemma proj_l_mul (i : Ix K) (a : A) (x : Over K A) :
    proj i (l a * x) = a * proj i x := by
  unfold Over at x
  change ((basis K).baseChange A).repr (algebraMap A _ a * x) i = _
  rw [← Algebra.smul_def, map_smul]
  rfl

lemma sum (x : Over K A) :
    ∑ i, l (proj i x) * r (basis K i) = x := by
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) (((basis K).baseChange A).sum_repr x)
  rw [Module.Basis.baseChange_apply]
  exact (Algebra.smul_def (proj i x) ((1 : A) ⊗ₜ[ℤ] basis K i)).symm

lemma proj_mul_left (i : Ix K) (x y : Over K A) :
    proj i (x * y) = ∑ j, proj j y * proj i (x * r (basis K j)) := by
  conv_lhs => rw [← sum y, Finset.mul_sum, map_sum]
  simp_rw [mul_left_comm x, proj_l_mul]

section

omit [NumberField K]
variable {B : Type} [CommRing B] (f : A →+* B) (g : 𝓞 K →+* B)

/-- Lift a pair of ring homomorphisms. -/
def lift : Over K A →+* B :=
  (Algebra.TensorProduct.lift f.toIntAlgHom g.toIntAlgHom (fun _ _ => Commute.all ..)).toRingHom

private lemma lift_tmul (x : A) (z : 𝓞 K) :
    lift f g (x ⊗ₜ[ℤ] z) = f x * g z :=
  Algebra.TensorProduct.lift_tmul ..

lemma lift_l (x : A) : lift f g (l x) = f x := by
  change lift f g (x ⊗ₜ[ℤ] 1) = _
  rw [lift_tmul, map_one, mul_one]

lemma lift_r (x : 𝓞 K) : lift f g (r x) = g x := by
  change lift f g (1 ⊗ₜ[ℤ] x) = _
  rw [lift_tmul, map_one, one_mul]

end

variable {n : ℕ}

def literal (hn : (n : A) = 0) : ModO K n →+* Over K A :=
  ModO.lift r (by rw [← map_natCast l, hn, map_zero])

omit [NumberField K] in
lemma literal_modO (hn : (n : A) = 0) (x : 𝓞 K) :
    literal hn (modO n x) = r x :=
  ModO.lift_modO ..

lemma literal_proj (hn : (n : A) = 0) (f : ZMod n →+* A) (x : ModO K n) (i : Ix K) :
    proj i (literal hn x) = f (ModO.equiv (basis K) n x i) := by
  obtain ⟨x,rfl⟩ := modO_surjective x
  rw [literal_modO, proj_r, ModO.equiv_modO, map_intCast]

end Over
end OAI.NumberTheory.Beal.Jets
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Jets.StageRings

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.Transcendence.Arith NumberField
open OAI.NumberTheory.ABC.Witt

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) (b : Budget v.resPrime)

local notation "p" => v.resPrime.val

abbrev T (n : ℕ) (j : Z.ι) := W p n (Red p (Z.R j))

abbrev X (j : Z.ι) := Over K (T Z b.n j)

abbrev Q (j : Z.ι) := Red (p^b.n) (Z.R j)

lemma t_cast (n : ℕ) (j : Z.ι) : ((p^n : ℕ) : T Z n j) = 0 :=
  W.cast_p_pow Red.cast_self

def lit (j : Z.ι) : ModO K (p^b.n) →+* X Z b j :=
  Over.literal (t_cast Z b.n j)

lemma lit_modO (j : Z.ι) (x : 𝓞 K) : lit Z b j (modO _ x) = Over.r x :=
  Over.literal_modO ..

/-- Scalar ghost map. -/
@[expose] def late (s : ℕ) (j : Z.ι) : T Z b.n j →+* Q Z b j :=
  W.late (show b.n ≤ (2*b.n+s)+1 by omega)

/-- Evaluation on global literals at a given stage. -/
def branch (τ : Gal(K/ℚ)) (j : Z.ι) : 𝓞 K →+* Q Z b j :=
  (Red.mk _).comp ((Z.glob j).comp (MulSemiringAction.toRingHom _ _ τ⁻¹))

lemma branch_def (τ : Gal(K/ℚ)) (j : Z.ι) (x : 𝓞 K) :
    branch Z b τ j x = Red.mk _ (Z.glob j (τ⁻¹ • x)) := by
  rw [branch, RingHom.comp_apply, RingHom.comp_apply]
  simp

/-- Evaluation of frame elements at a ghost: its profile pullback is
the ghost probe. -/
def listen (s : ℕ) (τ : Gal(K/ℚ)) (j : Z.ι) : X Z b j →+* Q Z b j :=
  Over.lift (late Z b s j) (branch Z b τ j)

@[simp] lemma listen_l (s : ℕ) (τ : Gal(K/ℚ)) (j : Z.ι) (x : T Z b.n j) :
    listen Z b s τ j (Over.l x) = late Z b s j x :=
  Over.lift_l ..

@[simp] lemma listen_r (s : ℕ) (τ : Gal(K/ℚ)) (j : Z.ι) (x : 𝓞 K) :
    listen Z b s τ j (Over.r x) = branch Z b τ j x :=
  Over.lift_r ..

lemma listen_sum (s : ℕ) (τ : Gal(K/ℚ)) (j : Z.ι) (x : X Z b j) :
    listen Z b s τ j x =
      ∑ i, late Z b s j (Over.proj i x) * branch Z b τ j (Over.basis K i) := by
  conv_lhs => rw [← Over.sum x, map_sum]
  simp

end OAI.NumberTheory.Beal.Jets.Build
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Jets.BuildProfile

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets.Build

open Cone ProbeCalculus Profile Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {p : Nat.Primes} {b : Budget p}
variable {A X Y : ι → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

structure Tracks (P : Strip b → BProbe L I X) : Prop where
  ceil {t g} : g.Ceil t → (P g).Ceil t
  sup {f g h} : (∀ r, 0 < r → h r = max (f r) (g r)) → P h = P f ⊔ P g
  cool {f g t} : 0 ≤ t → (∀ r, 0 < r → g r = max 0 (f r - t)) → (P f).cool t = P g
  curved : Curved P

lemma read_atom_pull (P : BProbe L I Y) (f : ∀ i, X i →+ Y i) (x : ∀ i, A i → X i) :
    ((P.pull f).raw.read x : Read L (fun i => Env.atom I (A i))) =
      P.raw.read (fun i a => f i (x i a)) := by
  refine Read.ext fun W v hv => ?_
  have ⟨ht,ha⟩ := World.assigns_atom.mp hv
  rw [World.sees_read (Eventually.of_forall fun _ => Env.typed_atom),
      World.sees_read (Eventually.of_forall fun _ => Env.typed_atom),
      BProbe.has_pull, and_iff_right (World.has_tap.mpr ⟨ht.map x,ha.map x⟩)]

variable {P : Strip b → BProbe L I Y}

lemma curved_pull (hp : Curved P) (f : ∀ i, X i →+ Y i) :
    Curved (fun g => (P g).pull f) := by
  intro _ _ _ _ hc _ _ _ x
  simp only [read_atom_pull]
  exact hp hc _

lemma Tracks.pull (hp : Tracks P) (f : ∀ i, X i →+ Y i) :
    Tracks (fun g => (P g).pull f) where
  ceil hc := (hp.ceil hc).pull hc.nonneg f
  sup hs := by rw [hp.sup hs, BProbe.pull_sup]
  cool ht hc := by rw [BProbe.cool_pull, hp.cool ht hc]
  curved := curved_pull hp.curved f

lemma curved_of_pull {f : ∀ i, X i →+ Y i} (hf : ∀ i, Function.Surjective (f i))
    (hp : Curved (fun g => (P g).pull f)) : Curved P := by
  intro _ _ _ _ hc _ _ _ x
  simpa only [read_atom_pull, Function.surjInv_eq]
    using hp hc (fun i a => Function.surjInv (hf i) (x i a))

lemma tracks_of_pull {f : ∀ i, X i →+ Y i} (hf : ∀ i, Function.Surjective (f i))
    (hp : Tracks (fun g => (P g).pull f)) : Tracks P where
  ceil {t g} hc := Probe.le_iff.mpr fun W _ hy => by
    simpa only [Function.surjInv_eq] using (BProbe.has_pull.mp
      ((BProbe.tap_map hy (fun i => Function.surjInv (hf i))).mono (hp.ceil hc))).2
  sup hs := (BProbe.pull_inj f (Eventually.of_forall hf)).mp (by
    rw [BProbe.pull_sup]
    exact hp.sup hs)
  cool ht hc := (BProbe.pull_inj f (Eventually.of_forall hf)).mp (by
    rw [← BProbe.cool_pull]
    exact hp.cool ht hc)
  curved := curved_of_pull hf hp.curved

variable {Q : Strip b → BProbe L I Y}

lemma curved_sup (hp : Curved P) (hq : Curved Q) :
    Curved (fun g => P g ⊔ Q g) := by
  intro _ _ _ _ hc _ _ _ x
  simp only [BProbe.raw_sup, Probe.read_sup (Eventually.of_forall fun _ => Env.typed_atom)]
  exact (hp hc x).sup (hq hc x)

lemma Tracks.join (hp : Tracks P) (hq : Tracks Q) :
    Tracks (fun g => P g ⊔ Q g) where
  ceil hc := (hp.ceil hc).sup (hq.ceil hc)
  sup hs := by rw [hp.sup hs, hq.sup hs, sup_sup_sup_comm]
  cool ht hc := by rw [BProbe.cool_sup, hp.cool ht hc, hq.cool ht hc]
  curved := curved_sup hp.curved hq.curved

lemma tracks_bot : Tracks (fun _ : Strip b => (⊥ : BProbe L I X)) where
  ceil hc := BProbe.ceil_bot hc.nonneg
  sup _ := (sup_idem _).symm
  cool _ _ := BProbe.cool_bot _
  curved := by intro _ _ _ _ _ _ _ _ _; exact Read.interp_refl ..

lemma tracks_finset_sup {D : Type*} (s : Finset D) {F : D → Strip b → BProbe L I X}
    (h : ∀ d, Tracks (F d)) : Tracks (fun g => s.sup (fun d => F d g)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty] using tracks_bot
  | @insert d s _ ih => simpa only [Finset.sup_insert] using (h d).join ih

end OAI.NumberTheory.Beal.Jets.Build
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Jets.Project

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets.Build

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ a : ℝ} {Z : ScaledModel v κ} {b : Budget v.resPrime}

/-- Stage writable as quotient of a shape, supporting all strips. -/
structure Project (Z : ScaledModel v κ) (b : Budget v.resPrime) (a : ℝ) (S : Shape)
    {Y : Z.ι → Type} [∀ j, CommRing (Y j)]
    (q : ∀ j, S.X (Z.R j) →+ Y j) : Prop where
  pos : 0 < a
  surj (j) : Function.Surjective (q j)
  mul : ∃ β : Shape.Bilin S S S, ∀ j x y, q j (β.f x y) = q j x * q j y
  kills (I : Sector) (g : Strip b) (W : World Z.series) (x : W.Val (fun j => S.X (Z.R j))) :
    W.Has (Probe.tap 0 : Probe Z.series I _) x → (∀ j ω, q j (x j ω) = 0) →
    W.Has (Z.win I S 0 (fun r => g (r/a))) x

lemma radial_strip (ha : 0 < a) (g : Strip b) : Radial 0 (fun r => g (r/a)) := by
  simpa only [div_eq_inv_mul] using g.win.toRadial.dilate (inv_pos.mpr ha)

lemma energy_strip (ha : 0 < a) {g : Strip b} {E E' : ℝ}
    (hg : g.Low E) (h : a * E ≤ E') (r : ℝ) (hr : 0 < r) :
    r * (g (r/a) - 0) ≤ E' := by
  rw [sub_zero]
  refine le_trans ?_ h
  simpa only [← mul_assoc, mul_div_cancel₀ _ ha.ne'] using
    mul_le_mul_of_nonneg_left (hg _ (div_pos hr ha)) ha.le

namespace Project

variable [Z.WindowLaws]
variable {I : Sector} {S : Shape}
variable {Y : Z.ι → Type} [∀ j, CommRing (Y j)] [∀ j, Finite (Y j)]
variable {q : ∀ j, S.X (Z.R j) →+ Y j} (P : Project Z b a S q)

private lemma tracks_win (ha : 0 < a)
    {F : Strip b → BProbe Z.series I (fun j => S.X (Z.R j))}
    (h : ∀ g, (F g).raw = Z.win I S 0 (fun r => g (r/a))) : Tracks F where
  ceil {t g} hc := by
    rw [BProbe.Ceil, h]
    exact Z.win_le_tap (radial_strip ha g) (fun _ hr => hc _ (div_pos hr ha))
  sup {f g k} hs := by
    apply BProbe.raw_injective
    rw [BProbe.raw_sup, h, h, h, Z.win_sup (radial_strip ha f) (radial_strip ha g),
      show k = f ⊔ g from Strip.ext_pos hs]
    rfl
  cool {f g t} ht hc := by
    apply BProbe.raw_injective
    have ht' : 0 + -t ≤ 0 := by simpa
    have hf := radial_strip ha f
    rw [BProbe.raw_cool _ ht, h, h, ← up_neg, Z.win_shift hf,
      ← up_zero, Z.win_raise (hf.shift _) ht']
    exact Z.win_congr ((hf.shift _).raise ht') (radial_strip ha g)
      (fun _ hr => (hc _ (div_pos hr ha)).symm)
  curved := by
    intro t f g k hc _ _ _ x
    rw [h, h, h]
    exact Z.interp_win (radial_strip ha f) (radial_strip ha g) (radial_strip ha k)
      hc.1 (fun _ hr => (hc.2 _ (div_pos hr ha)).le)
      (Eventually.of_forall fun _ => Env.typed_atom)

include P in
private lemma pull_push (I : Sector) (g : Strip b) :
    ((Z.win I S 0 (fun r => g (r/a))).push q).pull 0 q =
      Z.win I S 0 (fun r => g (r/a)) := by
  have hf := Z.tap_le_win_zero (S := S) (I := I) (radial_strip P.pos g)
  refine le_antisymm (Probe.pull_push_le P.surj hf) (Probe.le_iff.mpr fun W x hx => ?_)
  obtain ⟨ht,hy⟩ := World.has_pull.mp hx
  obtain ⟨y,hy,he⟩ := (World.has_push P.surj).mp hy
  have hd := P.kills I g W (x-y) (ht.sub (hy.mono hf)) (fun j ω => by
    rw [Pi.sub_apply, Pi.sub_apply, map_sub, sub_eq_zero]
    exact congrFun (congrFun he.symm j) ω)
  simpa only [sub_add_cancel] using hd.add hy

include P in
private lemma len_push (I : Sector) (g : Strip b) :
    ((Z.win I S 0 (fun r => g (r/a))).push q).len =
      BProbe.scale Z.U I (Nat.card S.D * g.area) := by
  have hf := Z.tap_le_win_zero (S := S) (I := I) (radial_strip P.pos g)
  rw [← Probe.cap_zero, ← Probe.cap_pull_of_surjective q _
    (Probe.tap_le_push P.surj hf) (Eventually.of_forall P.surj), P.pull_push]
  simp only [div_eq_inv_mul]
  have h := inv_pos.mpr P.pos
  rw [Z.win_cap_zero (g.win.dilate h), logHaar_integral_mul h,
    mul_comm _ I.mass, mul_assoc, BProbe.scale_apply, Strip.area]

/-- The descended height probe. -/
def heights (I : Sector) (g : Strip b) : BProbe Z.series I Y where
  raw := (Z.win I S 0 (fun r => g (r/a))).push q
  floor := Probe.tap_le_push P.surj (Z.tap_le_win_zero (radial_strip P.pos g))
  bd := ⟨_, (P.len_push I g).le⟩

lemma cap (I : Sector) (g : Strip b) :
    (P.heights I g).cap = Nat.card S.D * g.area := by
  apply BProbe.scale_inj Z.U I
  rw [BProbe.scale_cap]
  exact P.len_push I g

lemma pull (I : Sector) (g : Strip b) :
    ((P.heights I g).pull q).raw = Z.win I S 0 (fun r => g (r/a)) :=
  P.pull_push I g

lemma tracks (I : Sector) : Tracks (P.heights I) :=
  tracks_of_pull P.surj (tracks_win P.pos (P.pull I))

variable {W : World Z.series} {g : Strip b}

lemma has {x : W.Val Y} :
    W.Has (P.heights I g).raw x ↔
    ∃ x', W.Has (Z.win I S 0 (fun r => g (r/a))) x' ∧ (fun j ω => q j (x' j ω)) = x :=
  World.has_push P.surj

lemma has_focus (c : Cut) (g : Strip b)
    (x : W.Val (fun j => S.X (Z.R j))) :
    W.Has (Z.view c S 0 (fun r => g (r/a))) x ↔
      W.Has (Probe.tap 0 : Probe Z.series c.I _) x ∧
      W.Has ((P.heights c.J g).raw.focus c.I 0) (fun j ω => q j (x j ω)) := by
  rw [ScaledModel.view, up_zero, ← P.pull, BProbe.raw_pull, ← Probe.pull_focus _ _ _ c.le,
    World.has_pull]

lemma has_mul (z : ∀ j, Y j) {x : W.Val Y} (hx : W.Has (P.heights I g).raw x) :
    W.Has (P.heights I g).raw (fun j ω => z j * x j ω) := by
  obtain ⟨β,hβ⟩ := P.mul
  choose t ht using fun j => P.surj j (z j)
  obtain ⟨x,hx',rfl⟩ := P.has.mp hx
  obtain ⟨_,hy⟩ := World.has_pull.mp (hx'.mono (Z.win_pull_bilin_le (radial_strip P.pos g) β t))
  exact P.has.mpr ⟨_,hy,funext fun j => funext fun _ => by rw [hβ, ht]⟩

lemma gate (d : Angle) {f g h : Strip b} (he : Strip.Gate d f g h)
    {x y : W.Val Y} (hx : W.Has (P.heights d.left f).raw x)
    (hy : W.Has (P.heights d.right g).raw y) :
    W.Has ((P.heights d.mid h).raw.focus d.all 0) (x * y) := by
  have he' : EnergyLe d.left d.right d.mid f g h := by
    intro s hs t ht u hu _ _ _ _ _ hr ha hv
    obtain ⟨h₁,h₂⟩ := d.radii hs ht hu hr.le ha hv
    exact he hr ha h₁ h₂
  obtain ⟨β,hβ⟩ := P.mul
  obtain ⟨x',hx',rfl⟩ := P.has.mp hx
  obtain ⟨y',hy',rfl⟩ := P.has.mp hy
  have hz := Z.has_view_bilin (c := ⟨d.all,d.mid,d.mid_le⟩)
    (radial_strip P.pos f) (radial_strip P.pos g) (radial_strip P.pos h)
    d.left_le d.right_le
    (by simpa only [div_eq_inv_mul] using he'.dilate (inv_pos.mpr P.pos))
    β hx' hy'
  exact ((P.has_focus _ _ _).mp hz).2.congr
    (Eventually.of_forall fun _ => funext fun _ => hβ ..)

end Project
end OAI.NumberTheory.Beal.Jets.Build
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Jets.WittView

public section

noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter MeasureTheory
open OAI.NumberTheory.ABC.Witt

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} [WindowLaws Z] {Ω : World Z.series}
variable {c : Cut} {a : ℝ} {f : ℝ → ℝ}
variable {p : ℕ} [Fact p.Prime] {m n : ℕ}

lemma view_cap_of_integrable {S} (hf : Radial a f) (hi : Integrable (fun r => f r - a) logHaar) :
    (Z.view c S a f).cap (up a) =
      Asymptotic.const Z.U (Nat.card S.D * c.J.mass * ∫ r, f r - a ∂logHaar) := by
  rw [Probe.cap, ← view_const]
  exact view_len_sub hf (.const _) hi

lemma view_pull_final (hf : Radial a f) :
    (Z.view c (W.shape p (n+1)) a f).pull (up a) (fun _ => W.final) =
      Z.view c .id a (fun r => f (((p : ℝ)^n)⁻¹ * r)) := by
  have hp : 0 < p := (Fact.out (p := p.Prime)).pos
  simpa only [Nat.cast_one, Nat.cast_pow, one_div] using
    (Z.view_pull_unary (c := c) hf (W.final_op p n) (by positivity) one_pos
      (W.reflects_final p n))

lemma view_pull_trunc_le (hf : Radial a f) (h : m ≤ n) :
    (Z.view c (W.shape p m) a f).pull (up a) (fun _ => (W.trunc h).toAddMonoidHom) ≤
      Z.view c (W.shape p n) a f := by
  simpa only [Nat.cast_one, div_one, one_mul] using
    (Z.view_pull_unary_le (c := c) hf (W.trunc_op p h) one_pos one_pos)

lemma view_push_trunc_succ (hf : Radial a f) (hi : Integrable (fun r => f r - a) logHaar) :
    (Z.view c (W.shape p (n+1)) a f).push (fun _ => (W.trunc n.le_succ).toAddMonoidHom) =
      Z.view c (W.shape p n) a f := by
  apply Probe.push_eq_of_exact (fun _ => W.final)
    (fun _ => W.trunc_surjective _) (fun _ => W.exact_final)
    (tap_le_view hf) (view_pull_trunc_le hf _)
  have hp : 0 < p := (Fact.out (p := p.Prime)).pos
  have ht : 0 < ((p : ℝ)^n)⁻¹ := by positivity
  rw [view_pull_final hf, view_cap_of_integrable hf hi, view_cap_of_integrable hf hi,
    view_cap_of_integrable (hf.dilate ht) ((logHaar_integrable_mul ht _).mpr hi),
    logHaar_integral_mul ht (fun r => f r - a), ← map_add]
  simp [add_mul]

lemma has_trunc_lift (hf : Radial a f) (hi : Integrable (fun r => f r - a) logHaar)
    {x} (hx : Ω.Has (Z.view c (W.shape p m) a f) x) (h : m ≤ n) :
    ∃ y, Ω.Has (Z.view c (W.shape p n) a f) y ∧ (fun j ω => W.trunc h (y j ω)) = x := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨x,hx,rfl⟩
  | succ n h ih =>
    obtain ⟨z,hz,rfl⟩ := ih
    rw [← view_push_trunc_succ hf hi,
      World.has_push (fun _ => W.trunc_surjective _)] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    exact ⟨y,hy,rfl⟩

lemma has_view_ghost (hf : Radial a f)
    {x} (hx : Ω.Has (Z.view c (W.shape p (n+1)) a (fun r => f (((p^n : ℕ) : ℝ) * r))) x) :
    Ω.Has (Z.view c .id a f) (fun j ω => W.ghost (x j ω)) := by
  have hp : 0 < p := (Fact.out (p := p.Prime)).pos
  have h := Z.view_pull_unary_le (c := c) hf (W.ghost_op p n) one_pos (by positivity)
  simp only [Nat.cast_one, div_one] at h
  exact (World.has_pull.mp (hx.mono h)).2

end OAI.NumberTheory.Beal.ScaledModel
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Jets.Base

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

private lemma enough (hs : s ≤ b.shifts) :
    (p:ℝ)^s * b.energy ≤ b.n * Real.log p := by
  obtain ⟨d,hd,h,_⟩ := b.enough
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (NeutralSubstitution.prime_one_lt _).le hs) b.pos.le).trans (h.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (NeutralSubstitution.prime_log_pos _).le))

include hκ

/-- The ghost stage looks at higher frequencies than the main stage. -/
lemma high (hs : s ≤ b.shifts) :
    Project Z b (κ * p^s) .id (Y := Q Z b) (fun _ => (Red.mk (p^b.n)).toAddMonoidHom) := by
  have ha : 0 < κ * p^s := mul_pos hκ (pow_pos (one_pos.trans (NeutralSubstitution.prime_one_lt _)) _)
  refine ⟨ha, fun _ => Red.surj _, ⟨Shape.mul, fun _ _ _ => map_mul (Red.mk _) ..⟩, ?_⟩
  intro I g W x hx hk
  rw [← Z.view_full]
  exact Z.has_view_scalar_kernel (radial_strip ha g)
    (energy_strip ha (fun _ => g.low)
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (enough b hs) hκ.le))
    (by rwa [up_zero]) hk

private lemma low_enough (hk : k ≤ b.n) :
    κ / p^(2*b.n) * b.energy ≤ κ * (Real.log p / p^k) := by
  have he : b.energy ≤ b.n * Real.log p := by simpa using enough b (Nat.zero_le _)
  have hn : (b.n:ℝ) ≤ (p:ℝ)^b.n := by
    exact_mod_cast (Nat.lt_pow_self v.resPrime.prop.one_lt).le
  have hp := NeutralSubstitution.prime_one_lt v.resPrime
  have hp' := one_pos.trans hp
  rw [div_mul_eq_mul_div, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hκ.le
  rw [div_le_div_iff₀ (by positivity) (by positivity), two_mul, pow_add]
  calc
    _ ≤ ((p:ℝ)^b.n * Real.log p) * p^b.n := by
      have hp1 := hp.le
      have := NeutralSubstitution.prime_log_pos v.resPrime
      gcongr
      exact he.trans (by gcongr)
    _ = _ := by ring

/-- Before coefficient extension: main frame at an intermediate precision k. -/
lemma deep (hk : k ≤ b.n) :
    Project Z b (κ / p^(2*b.n)) (W.shape p k) (Y := T Z k)
      (fun _ => (W.map (Red.mk p)).toAddMonoidHom) := by
  have ha : 0 < κ / p^(2*b.n) := div_pos hκ (pow_pos (one_pos.trans (NeutralSubstitution.prime_one_lt _)) _)
  refine ⟨ha, fun _ => W.map_surj _ (Red.surj _),
    ⟨W.mul_op p k, fun _ _ _ => map_mul (W.map _) ..⟩, ?_⟩
  intro I g Ω x hx hz
  rw [← Z.view_full]
  exact Z.has_view_witt_kernel (radial_strip ha g)
    (energy_strip ha (fun _ => g.low) (low_enough hκ b hk))
    (by rwa [up_zero]) hz

/-- The base probe. -/
abbrev base (I : Sector) (g : Strip b) : BProbe Z.series I (T Z b.n) :=
  (deep Z hκ b le_rfl).heights I g

variable {I : Sector} {Ω : World Z.series}

/-- A main reading supplies a ghost reading. Lift to raw Witt vectors with
enough slots, then apply the homogeneous ghost map. -/
lemma has_late (hs : s ≤ b.shifts) (g : Strip b)
    {x} (hx : Ω.Has (base Z hκ b I g).raw x) :
    Ω.Has ((high Z hκ b hs).heights I g).raw (fun j ω => late Z b s j (x j ω)) := by
  obtain ⟨y,hy,rfl⟩ := (deep Z hκ b le_rfl).has.mp hx
  have hw : Window 0 (fun r => g (r / (κ / p^(2*b.n)))) := by
    simpa only [div_eq_inv_mul] using
      g.win.dilate (inv_pos.mpr (deep Z hκ b le_rfl).pos)
  rw [← Z.view_full] at hy
  obtain ⟨z,hz,rfl⟩ := Z.has_trunc_lift hw.toRadial hw.logIntegrable hy
    (show b.n ≤ 2*b.n+s+1 by omega)
  refine (high Z hκ b hs).has.mpr
    ⟨fun j ω => W.ghost (z j ω), ?_, funext fun _ => funext fun _ => (W.late_trunc ..).symm⟩
  rw [← Z.view_full]
  apply Z.has_view_ghost (radial_strip (high Z hκ b hs).pos g)
  have hp := one_pos.trans (NeutralSubstitution.prime_one_lt v.resPrime)
  have e (r : ℝ) : (p:ℝ)^(2*b.n+s) * r / (κ * p^s) = r / (κ / p^(2*b.n)) := by
    rw [pow_add]
    field_simp
  simpa only [Nat.cast_pow, e]

lemma base_teich (I : Sector) {z : ℂ_[p]} (hz : ‖z‖ ≤ 1) (hne : z ≠ 0)
    {f g : Strip b}
    (hg : ∀ r, 0 < r → g r = max 0 (f r - p^(2*b.n) * (-Real.log ‖z‖) / r)) :
    (base Z hκ b I f).pull (fun j => .mulLeft (W.teich (Red.mk p (Z.sec z j)))) =
      base Z hκ b I g := by
  let M := deep Z hκ b le_rfl
  apply (BProbe.pull_inj _ (Eventually.of_forall M.surj)).mp
  rw [BProbe.pull_pull]
  have e := BProbe.pull_pull (base Z hκ b I f)
    (fun _ => (W.map (Red.mk p)).toAddMonoidHom)
    (fun j => .mulLeft (W.teich (Z.sec z j)))
  refine ((BProbe.pull_congr _ ?_).trans e.symm).trans ?_
  · exact Eventually.of_forall fun j x => by simp
  apply BProbe.raw_injective
  rw [BProbe.raw_pull, M.pull, M.pull, ← Z.view_full]
  have hf := radial_strip M.pos f
  rw [← up_zero]
  refine (Z.view_pull_witt_sec hf hz hne).trans ?_
  rw [Z.view_full]
  apply Z.win_congr
    (hf.tilt (mul_nonneg hκ.le (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) hz))))
    (radial_strip M.pos g)
  intro r hr
  rw [hg _ (div_pos hr M.pos)]
  congr 2
  have hp := one_pos.trans (NeutralSubstitution.prime_one_lt v.resPrime)
  field_simp

end OAI.NumberTheory.Beal.Jets.Build
end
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

variable {I : Sector} {Ω : World Z.series}
variable {D : Band} {t : ℝ}

omit [Z.WindowLaws] in
private lemma small_int (i : Z.I) (z : ℤ) :
    (Z.lab i).av z < 1 ↔ (z : ZMod p) = 0 := by
  rw [← map_intCast Z.emb, Z.av_emb, ← v.norm_embedding, map_intCast,
    ← map_intCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap',
    ← Real.one_rpow (Z.t i), Real.rpow_lt_rpow_iff (norm_nonneg _) zero_le_one (Z.t_pos i),
    Padic.norm_intCast_lt_one_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Reading a period taps a literal digit. -/
private lemma digit (hD : Period v.resPrime D) {g : Strip b} (hg : g.Flat D t)
    {a : ℝ} (ha : 0 < a)
    (x : Ω.Val (fun _ => ZMod p))
    (hx : Ω.Has (Z.win I .id 0 (fun r => g (r/a))) (fun j ω => (x j ω).val)) :
    Ω.At (up t) x := by
  have hi := D.isBand.dilate (inv_pos.mpr ha)
  refine Z.at_of_win hi ⟨1, one_pos, (pow_one _).symm⟩
    ((D.covers (NeutralSubstitution.prime_one_lt _) hD.ge).dilate (inv_pos.mpr ha))
    (fun _ c => c.val) (Eventually.of_forall fun i => ⟨?_,?_,?_⟩) (I := I) ?_
  · exact fun _ => natCast_mem _ _
  · intro c
    simpa [ZMod.pow_card] using small_int Z i ((c.val:ℤ)^p - c.val)
  · intro c d hne
    refine le_antisymm ((Z.lab i).av_le_one
      (sub_mem (natCast_mem _ _) (natCast_mem _ _))) (not_lt.mp ?_)
    simpa [hne, sub_eq_zero] using small_int Z i ((c.val:ℤ) - d.val)
  · rw [← Z.win_congr (radial_strip ha g) (hi.window_rise 0 t).toRadial
      (fun r hr => by rw [hg.2 _ (div_pos hr ha), div_eq_inv_mul]; rfl)]
    simpa only [ScaledModel.red, LocalModel.red_natCast]

private lemma cast_mod {R : Type} [CommRing R] {n : ℕ} (h : (n:R) = 0) (x : ℕ) :
    ((x % n : ℕ) : R) = x := by
  simpa [h] using congrArg (Nat.cast (R := R)) (Nat.mod_add_div x n)

omit [Z.WindowLaws] in
private lemma final_eq (k : ℕ) (j : Z.ι) (x : ℕ) :
    W.map (Red.mk p) (W.final (x : Z.R j)) =
      (p : T Z (k+1) j)^k * (x : T Z (k+1) j) := by
  rw [W.map_final, map_natCast, W.p_pow_final Red.cast_self, mul_comm]
  simpa using map_nsmul (W.final («p» := p) (n := k)) x (1 : Red p (Z.R j))

include hκ

private lemma deep_trunc (hk : k+1 ≤ b.n) (g : Strip b)
    (x : Ω.Val (fun _ => ℕ))
    (hx : Ω.Has ((deep Z hκ b hk).heights I g).raw (fun j ω => (x j ω : T Z (k+1) j))) :
    Ω.Has ((deep Z hκ b (show k ≤ b.n by omega)).heights I g).raw
      (fun j ω => (x j ω : T Z k j)) := by
  obtain ⟨y,hy,he⟩ := Project.has _ |>.mp hx
  rw [← Z.view_full] at hy
  have hz := hy.mono
    (Z.view_pull_trunc_le («p» := p) (c := .full I) (radial_strip (deep Z hκ b hk).pos g) k.le_succ)
  have hz := (World.has_pull.mp hz).2
  rw [Z.view_full] at hz
  refine (Project.has _).mpr ⟨_,hz,funext fun j => funext fun ω => ?_⟩
  exact (congrArg (W.trunc k.le_succ) (congrFun (congrFun he j) ω)).trans (map_natCast ..)

private lemma deep_digit (hk : k+1 ≤ b.n)
    (hD : Period v.resPrime D) {g : Strip b} (hg : g.Flat D t)
    {x : Ω.Val (fun _ => ZMod p)} (ht : Ω.Typed I x) (ha : Ω.At 0 x)
    (hx : Ω.Has ((deep Z hκ b hk).heights I g).raw
      (fun j ω => (p:T Z (k+1) j)^k * (x j ω).val)) :
    Ω.At (up t) x := by
  let M := deep Z hκ b hk
  let a : ℝ := κ / p^(2*b.n)
  have hp := one_pos.trans (NeutralSubstitution.prime_one_lt v.resPrime)
  have hr := radial_strip M.pos g
  let y : Ω.Val Z.R := fun j ω => (x j ω).val
  have hy : Ω.Has (Probe.tap 0 : Probe Z.series I _) y :=
    World.has_tap.mpr ⟨ht.map (fun j z => (z.val : Z.R j)), ha.map (fun j z => (z.val : Z.R j))⟩
  refine digit Z b hD hg (a := p^k*a) (mul_pos (pow_pos hp _) M.pos) (I := I) x ?_
  have e := Z.view_pull_final («p» := p) (c := .full I) (n := k) hr
  simp only [← div_eq_inv_mul, div_div, Z.view_full, up_zero] at e
  rw [← e, ← M.pull]
  exact World.has_pull.mpr ⟨hy,BProbe.has_pull.mpr
    ⟨BProbe.tap_map hy _, hx.congr
      (Eventually.of_forall fun j => funext fun ω => (final_eq Z k j _).symm)⟩⟩

private lemma deep_at (hD : Period v.resPrime D) {g : Strip b} (hg : g.Flat D t)
    (x : Ω.Val (fun _ => ℕ)) (ht : Ω.Typed I x) (ha : Ω.At 0 x) (hk : k ≤ b.n)
    (hx : Ω.Has ((deep Z hκ b hk).heights I g).raw (fun j ω => (x j ω : T Z k j))) :
    Ω.At (up t) (fun j ω => x j ω % p^k) := by
  induction k with
  | zero => simpa [Nat.mod_one] using Ω.at_const (up t) (fun _ => (0:ℕ))
  | succ k ih =>
    have hy := ih (by omega) (deep_trunc Z hκ b hk g x hx)
    let d (m : ℕ) : ZMod p := ((m / p^k : ℕ) : ZMod p)
    have he (m : ℕ) : m % p^(k+1) = m % p^k + p^k * (d m).val := by
      rw [pow_succ, Nat.mod_mul]
      simp [d, ZMod.val_natCast]
    simp_rw [he]
    apply hy.map₂ _ (fun _ m z => m + p^k * (z : ZMod p).val)
    refine deep_digit Z hκ b hk hD hg (ht.map (fun _ => d)) (ha.map (fun _ => d)) ?_
    refine (hx.sub ((World.has_tap.mpr
      ⟨(ht.map (fun _ m => m % p^k)).map _, hy.map (fun j m => (m:T Z (k+1) j))⟩).mono
      (((deep Z hκ b hk).tracks I).ceil hg.ceil))).congr ?_
    refine Eventually.of_forall fun j => funext fun ω => ?_
    have := cast_mod (t_cast Z (k+1) j) (x j ω)
    rw [he, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at this
    exact (sub_eq_iff_eq_add'.mpr this.symm)

lemma base_at (hD : Period v.resPrime D) {g : Strip b} (hg : g.Flat D t)
    (f : ∀ j, ZMod (p^b.n) →+* T Z b.n j) (x : Ω.Val (fun _ => ZMod (p^b.n)))
    (ht : Ω.Typed I x) (ha : Ω.At 0 x)
    (hx : Ω.Has (base Z hκ b I g).raw (fun j ω => f j (x j ω))) :
    Ω.At (up t) x := by
  have hm (j) (z : ZMod (p^b.n)) : f j z = z.val := by
    simpa using map_natCast (f j) z.val
  simp only [hm] at hx
  have h := deep_at Z hκ b hD hg _ (ht.map (fun _ => ZMod.val)) (ha.map _) le_rfl hx
  exact (h.map (fun _ m => (m : ZMod (p^b.n)))).congr (Eventually.of_forall fun _ =>
    funext fun _ => by rw [Nat.mod_eq_of_lt (ZMod.val_lt _), ZMod.natCast_zmod_val])

omit hκ in
private lemma cap_le_of_input {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {A B : ι → Type}
    [∀ i, Finite (A i)] [∀ i, AddCommGroup (A i)]
    [∀ i, Finite (B i)] [∀ i, AddCommGroup (B i)]
    {P : BProbe L I A} {F : BProbe L I B} (f : ∀ i, A i → B i)
    (h : ∀ (W : World L) (x : W.Val A), W.Typed I x → W.At 0 x →
      W.Has F.raw (fun i ω => f i (x i ω)) → W.Has P.raw x) :
    P.cap ≤ F.cap := by
  have ht : ∀ᶠ i in u, (Env.atom I (A i)).Typed I (f i) :=
    Eventually.of_forall fun _ => Env.typed_atom
  have hm : (P.raw.read (fun _ => id) : Read L (fun i => Env.atom I (A i))) ≤
      F.raw.read f := by
    refine Read.le_iff.mpr fun W x => ?_
    rw [World.sees_read ht, World.sees_read (Eventually.of_forall fun _ => Env.typed_atom)]
    exact fun ⟨hx,hf⟩ => ⟨hx,h W x (World.assigns_atom.mp hx).1 (World.assigns_atom.mp hx).2 hf⟩
  have hc := (Read.cost_mono hm).trans (F.raw.read_ub_bot ht).cost
  rw [Probe.cost_read_id, Probe.defect_of_ge P.floor, Probe.defect_of_ge F.floor,
    Probe.len_tap_zero, sub_zero, Probe.len_tap_zero, sub_zero, Read.cost_bot, zero_add] at hc
  rwa [← BProbe.scale_le u I, BProbe.scale_cap, BProbe.scale_cap]

/-- Ghost reading costs at least the normalized area, by comparison on
input of a literal digit. -/
lemma le_cap_high (hs : s ≤ b.shifts) (I : Sector)
    (hD : Period v.resPrime D) {g : Strip b} (hg : g.Flat D t)
    (f : ∀ j, X Z b j →+* Q Z b j) :
    g.area ≤ (((high Z hκ b hs).heights I g).pull (fun j => (f j).toAddMonoidHom)).cap := by
  have he : (BProbe.tap t : BProbe Z.series I (fun _ => ZMod p)).cap = g.area := by
    rw [BProbe.cap_tap hg.1, hg.area, hD.len, Nat.card_eq_fintype_card, ZMod.card, mul_comm]
  rw [← he]
  refine cap_le_of_input (fun j z => (z.val : X Z b j)) (fun W x ht ha hx => ?_)
  let H := high Z hκ b hs
  rw [BProbe.raw_tap hg.1, World.has_tap]
  refine ⟨ht, digit Z b hD hg H.pos (I := I) x ?_⟩
  rw [← H.pull, BProbe.has_pull]
  refine ⟨World.has_tap.mpr ⟨ht.map (fun j z => (z.val : Z.R j)),
    ha.map (fun j z => (z.val : Z.R j))⟩, ?_⟩
  exact (BProbe.has_pull.mp hx).2.congr (Eventually.of_forall fun j => funext fun ω =>
    (map_natCast (f j) _).trans (map_natCast (Red.mk _) _).symm)

end OAI.NumberTheory.Beal.Jets.Build
