module

public import OAI.NumberTheory.Beal.ProbeCalculus.ProbeTap
public import OAI.NumberTheory.Beal.Asymptotic
public import OAI.NumberTheory.Beal.Cone.Costs
public import OAI.NumberTheory.Beal.Cone.Environment
public import OAI.NumberTheory.Beal.Cone.Sector
public import OAI.NumberTheory.Beal.ProbeCalculus.Attachment
public import OAI.NumberTheory.Beal.ProbeCalculus.SaturationSupplies
public import OAI.NumberTheory.Beal.ProbeCalculus.ProbeBasic
public import OAI.NumberTheory.Beal.ProbeCalculus.ProbeElementary
public import OAI.NumberTheory.Beal.ProbeCalculus.ProbePort
public import OAI.NumberTheory.Beal.ProbeCalculus.RawProbes
public import OAI.NumberTheory.Beal.ProbeCalculus.SaturationAssignments
public import OAI.NumberTheory.Beal.ProbeCalculus.Series
public import OAI.NumberTheory.Transcendence.Tensor.Price
public import OAI.NumberTheory.Beal.Cone.AtSite
public import OAI.NumberTheory.Beal.Cone.Price
public import OAI.NumberTheory.Beal.Cone.PriceModel

section
-- merged from OAI.NumberTheory.Beal.ProbeCalculus.ProbeDefect

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

variable [Costs]
variable {P Q R : Probe L I X}
namespace Probe

theorem defect_nonneg (P Q : Probe L I X) : 0 ≤ P.defect Q :=
  sub_nonneg.mpr (len_mono le_sup_right)

@[simp] theorem defect_eq_zero : P.defect Q = 0 ↔ P ≤ Q := by
  rw [defect, sub_eq_zero, ← sup_eq_right]
  exact ⟨fun h => (eq_of_len le_sup_right h.symm).symm, congrArg len⟩

@[simp] theorem defect_le_zero : P.defect Q ≤ 0 ↔ P ≤ Q := by
  rw [← defect_eq_zero]
  exact ⟨fun h => le_antisymm h (defect_nonneg ..), Eq.le⟩

@[simp] theorem defect_self (P : Probe L I X) : P.defect P = 0 := by simp

theorem defect_of_ge (h : Q ≤ P) : P.defect Q = P.len - Q.len := by
  rw [defect, sup_eq_left.mpr h]

theorem defect_eq_sub_inf (P Q : Probe L I X) :
    P.defect Q = P.len - (P ⊓ Q).len := by
  rw [defect, sub_eq_sub_iff_add_eq_add, len_sup_add_len_inf]

theorem len_sub_le_defect (P Q : Probe L I X) : P.len - Q.len ≤ P.defect Q :=
  sub_le_sub_right (len_mono le_sup_left) _

theorem defect_mono {P' Q' : Probe L I X} (hp : P ≤ P') (hq : Q' ≤ Q) :
    P.defect Q ≤ P'.defect Q' := by
  calc
    _ ≤ P'.defect Q := sub_le_sub_right (len_mono (sup_le_sup_right hp _)) _
    _ ≤ P'.defect Q' := by
      rw [defect_eq_sub_inf, defect_eq_sub_inf]
      exact sub_le_sub_left (len_mono (inf_le_inf_left _ hq)) _

theorem defect_sup_right (P Q R : Probe L I X) :
    (P ⊔ R).defect (Q ⊔ R) ≤ P.defect Q := by
  convert defect_mono (P := P) le_rfl (show Q ≤ Q ⊔ R from le_sup_left) using 1
  rw [defect, defect, sup_assoc, sup_eq_right.mpr le_sup_right]

theorem defect_tap_right (h : tap a ≤ P) : P.defect (tap a) = P.cap a :=
  defect_of_ge h

theorem defect_triangle (P Q R : Probe L I X) :
    P.defect R ≤ P.defect Q + Q.defect R := by
  apply le_of_sub_nonpos
  rw [sub_add_eq_sub_sub_swap, sub_nonpos, defect, defect,
    sub_sub_sub_cancel_right]
  exact (len_sub_le_defect ..).trans (defect_sup_right ..)

end Probe

namespace World

/-- Supply of probes is closed under approximation in defect. -/
theorem has_of_approx (hx : W.Typed I x)
    (h : ∀ ε : ℝ, 0 < ε → ∃ Q : Probe L I X, W.Has Q x ∧ P.defect Q ≤ Asymptotic.const u ε) :
    W.Has P x := by
  rw [has_iff]
  refine ⟨hx, hx.1, ?_⟩
  filter_upwards [W.eventually_root_le, hx.1, hx.2] with c hc r ht
  intro D _ _ Δ f he
  refine le_antisymm (Asymptotic.le_of_forall_le_add_const fun ε hε => ?_) (Δ.inc_nonneg ..)
  obtain ⟨Q,hq,hd⟩ := h ε hε
  have hs := ((has_iff.mp hq).2.eval hc r).ext he
  refine (Ctx.inc_le_defect (ht.ext he) hs).trans ?_
  rwa [Probe.mk_rep, Probe.mk_rep, zero_add]

end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end

end

section
-- merged from OAI.NumberTheory.Beal.ProbeCalculus.ProbeShift

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

variable [Costs]
variable {P Q R : Probe L I X}
namespace Probe

open World

/-- Compare against a shifted probe in the shifted world. -/
theorem eq_shiftSeq (h : ∀ (W : World L) (x : W.Val X),
    (W.shiftSeq s).Has P x ↔ W.Has Q x) :
    P = Q.shiftSeq s := by
  refine ext fun W x => ?_
  obtain ⟨W,rfl⟩ := World.shiftSeq_surjective s W
  rw [has_shiftSeq,h]

section
variable {a b : ι → Plane}

@[simp] theorem shiftSeq_zero (P : Probe L I X) : P.shiftSeq 0 = P := by
  obtain ⟨P,rfl⟩ := mk_surjective P
  rw [← mk_shift, Raw.shift_zero]

theorem shiftSeq_shiftSeq (P : Probe L I X) (a b : ι → Plane) :
    (P.shiftSeq a).shiftSeq b = P.shiftSeq (a+b) := by
  obtain ⟨P,rfl⟩ := mk_surjective P
  rw [← mk_shift, ← mk_shift, Raw.shift_shift, mk_shift]

theorem shiftSeq_tapSeq (a b : ι → Plane) :
    (tapSeq a : Probe L I X).shiftSeq b = tapSeq (a+b) := by
  refine (eq_shiftSeq ?_).symm
  intro W x
  rw [has_tapSeq, has_tapSeq, World.shiftSeq_typed, World.shiftSeq_atSeq, add_sub_cancel_right]

@[simp] theorem defect_shiftSeq (P Q : Probe L I X) (a : ι → Plane) :
    (P.shiftSeq a).defect (Q.shiftSeq a) = P.defect Q := by
  obtain ⟨P,rfl⟩ := mk_surjective P
  obtain ⟨Q,rfl⟩ := mk_surjective Q
  rw [← mk_shift, ← mk_shift, defect_mk, defect_mk]
  exact (Q.port I).inc_shift ..

@[simp] theorem shiftSeq_le_shiftSeq_iff : P.shiftSeq a ≤ Q.shiftSeq a ↔ P ≤ Q := by
  rw [← defect_eq_zero, defect_shiftSeq, defect_eq_zero]

theorem shiftSeq_sup (P Q : Probe L I X) (a : ι → Plane) :
    (P ⊔ Q).shiftSeq a = P.shiftSeq a ⊔ Q.shiftSeq a := by
  refine (eq_shiftSeq ?_).symm
  intro W x
  simp only [has_sup, has_shiftSeq]

theorem shiftSeq_inf (P Q : Probe L I X) (a : ι → Plane) :
    (P ⊓ Q).shiftSeq a = P.shiftSeq a ⊓ Q.shiftSeq a := by
  refine (eq_shiftSeq ?_).symm
  intro W x
  simp only [has_inf, has_shiftSeq]

theorem defect_sub_defect (P Q : Probe L I X) :
    P.defect Q - Q.defect P = P.len - Q.len := by
  rw [defect,defect,sup_comm]
  abel

theorem len_shiftSeq (P : Probe L I X) (a : ι → Plane) :
    (P.shiftSeq a).len = P.len + (tapSeq a : Probe L I X).len := by
  rw [← zero_add a, ← shiftSeq_tapSeq, zero_add]
  rw [← sub_eq_iff_eq_add, ← defect_sub_defect,
    defect_shiftSeq, defect_shiftSeq, defect_sub_defect]
  exact sub_eq_self.mpr len_tap_zero

end

@[simp] theorem shift_zero (P : Probe L I X) : P.shift 0 = P :=
  shiftSeq_zero P

theorem shift_shift (P : Probe L I X) (a b : Plane) :
    (P.shift a).shift b = P.shift (a+b) :=
  shiftSeq_shiftSeq _ _ _

theorem shift_tap (a b : Plane) :
    (tap a : Probe L I X).shift b = tap (a+b) :=
  shiftSeq_tapSeq _ _

theorem len_shift (P : Probe L I X) (a : Plane) :
    (P.shift a).len = P.len + (tap a : Probe L I X).len :=
  len_shiftSeq _ _

@[simp] theorem defect_shift (P Q : Probe L I X) (a : Plane) :
    (P.shift a).defect (Q.shift a) = P.defect Q :=
  defect_shiftSeq _ _ _

@[simp] theorem shift_le_shift_iff : P.shift a ≤ Q.shift a ↔ P ≤ Q :=
  shiftSeq_le_shiftSeq_iff

theorem shift_sup (P Q : Probe L I X) (a : Plane) :
    (P ⊔ Q).shift a = P.shift a ⊔ Q.shift a :=
  shiftSeq_sup _ _ _

theorem shift_inf (P Q : Probe L I X) (a : Plane) :
    (P ⊓ Q).shift a = P.shift a ⊓ Q.shift a :=
  shiftSeq_inf _ _ _

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end

end

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

namespace Raw

/-- Data at one index. -/
structure Entry (K : PriceModel) (X : Type) where
  Y : Type
  [fin : Finite Y]
  [grp : AddCommGroup Y]
  B : Env Y
  b : Body K (X × Y)

attribute [instance] Entry.fin Entry.grp

def entry (P : Raw L X) (i : ι) : Entry (L.lab i) (X i) :=
  ⟨_, P.B i, P.b i⟩

def Entry.defect {K : PriceModel} {X : Type} [Finite X] [AddCommGroup X]
    (I : Sector) (P Q : Entry K X) : ℝ :=
  let A := (Env.atom I X).prod Q.B
  (Q.b.comap Prod.fst + P.b.comap (fun z : (X × Q.Y) × P.Y => (z.1.1,z.2))).cost (A.prod P.B) -
    Q.b.cost A - (P.b.comap (fun y => (0,y))).cost P.B

/-- Pointwise representative of defect. -/
def defectAt (I : Sector) (P Q : Raw L X) (i : ι) : ℝ :=
  (P.entry i).defect I (Q.entry i)

end Raw
variable [Costs]
variable {P Q R : Probe L I X}
namespace Probe

theorem defect_eq_mk (I : Sector) (P Q : Raw L X) :
    (mk I P).defect (mk I Q) = Asymptotic.mk u (Raw.defectAt I P Q) := by
  rw [defect_mk, Ctx.inc, Ctx.price, Ctx.price, Ctx.price,
    ← Asymptotic.mk_sub, ← Asymptotic.mk_sub]
  rfl

theorem defect_shift_double (P : Probe L I X) (v : ι → Plane) :
    (P.shiftSeq v).defect P + (P.shiftSeq v).defect P ≤
      (P.shiftSeq (v+v)).defect P := by
  nth_rw 1 [← zero_add ((P.shiftSeq (v+v)).defect P), ← defect_self P]
  obtain ⟨P,rfl⟩ := mk_surjective P
  simp only [← mk_shift, defect_mk, Ctx.inc, Raw.seed_shift, sub_add_sub_comm]
  refine sub_le_sub (sub_le_sub ?_ le_rfl) (Ctx.price_shift_double _ _).ge
  refine Ctx.price_mid _ _ _ rfl rfl (.of_forall fun i => ?_)
  exact (Body.Slide.refl _).add ((slide_mid_shift _ _).comap _)

theorem displacement_le (P Q : Probe L I X) (s : ι → Plane) :
    (P.shiftSeq s).defect P ≤ (Q.shiftSeq s).defect Q := by
  let v (t : ι → ℝ) := fun i => t i • s i
  let F t := (P.shiftSeq (v t)).defect P - (Q.shiftSeq (v t)).defect Q
  have h₀ : F 0 = 0 := by simp [F, v, ← Pi.zero_def]
  suffices F 1 ≤ F 0 by simpa [h₀, F, v, ← Pi.zero_def, sub_nonpos] using this
  refine ray_bound ?_ ?_ ?_ zero_le_one
  · unfold F
    obtain ⟨P,rfl⟩ := mk_surjective P
    obtain ⟨Q,rfl⟩ := mk_surjective Q
    refine ⟨fun i r => Raw.defectAt I (P.shift (v (fun _ => r))) P i -
                       Raw.defectAt I (Q.shift (v (fun _ => r))) Q i, fun t => ?_⟩
    rw [← mk_shift, ← mk_shift, defect_eq_mk, defect_eq_mk, ← Asymptotic.mk_sub]
    apply congrArg (Asymptotic.mk u)
    funext i
    dsimp only [Raw.defectAt, Raw.entry, Raw.shift]
  · intro t _
    rw [h₀, zero_add]
    have hv : v (t+t) = v t + v t := funext fun _ => add_smul ..
    unfold F
    rw [sub_add_sub_comm,hv]
    refine sub_le_sub (defect_shift_double ..)
      ((defect_triangle _ (Q.shiftSeq (v t)) _).trans ?_)
    rw [← shiftSeq_shiftSeq, defect_shiftSeq]
  · refine ⟨P.defect Q + Q.defect P, .of_forall fun t => ?_⟩
    unfold F
    rw [sub_le_iff_le_add, add_right_comm, add_assoc]
    refine (defect_triangle _ (Q.shiftSeq (v t)) _).trans
      (add_le_add (defect_shiftSeq ..).le (defect_triangle ..))

theorem defect_shiftSeq_eq (P : Probe L I X) (a b : ι → Plane) :
    (P.shiftSeq a).defect (P.shiftSeq b) =
      (tapSeq a : Probe L I X).defect (tapSeq b) := by
  let Q := P.shiftSeq b
  have h : (Q.shiftSeq (a-b)).defect Q =
      ((tapSeq b).shiftSeq (a-b) : Probe L I X).defect (tapSeq b) :=
    le_antisymm (displacement_le ..) (displacement_le ..)
  unfold Q at h
  rwa [shiftSeq_shiftSeq, shiftSeq_tapSeq, add_sub_cancel] at h

section
variable {a b : ι → Plane}

theorem shiftSeq_mono (P : Probe L I X) (h : ∀ᶠ i in u, ∀ r ∈ I, temp r (a i) ≤ temp r (b i)) :
    P.shiftSeq a ≤ P.shiftSeq b := by
  rw [← defect_eq_zero, defect_shiftSeq_eq, defect_eq_zero]
  exact tapSeq_mono h

end

theorem shift_mono (P : Probe L I X) (h : ∀ r ∈ I, temp r a ≤ temp r b) :
    P.shift a ≤ P.shift b :=
  P.shiftSeq_mono (.of_forall fun _ => h)

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
