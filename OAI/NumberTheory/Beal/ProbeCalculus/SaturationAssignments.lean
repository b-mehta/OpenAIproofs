module
public import OAI.NumberTheory.Beal.ProbeCalculus.SaturationTransport
public import OAI.NumberTheory.Beal.Cone.Costs
public import OAI.NumberTheory.Beal.Cone.Environment
public import OAI.NumberTheory.Beal.Cone.Sector
public import OAI.NumberTheory.Beal.ProbeCalculus.Context
public import OAI.NumberTheory.Beal.ProbeCalculus.FreeProbes
public import OAI.NumberTheory.Beal.ProbeCalculus.RawProbes
public import OAI.NumberTheory.Beal.ProbeCalculus.SaturationChart
public import OAI.NumberTheory.Beal.ProbeCalculus.SaturationDiamond
public import OAI.NumberTheory.Beal.ProbeCalculus.SaturationSamples
public import OAI.NumberTheory.Beal.ProbeCalculus.SaturationTyping
public import OAI.NumberTheory.Beal.ProbeCalculus.SaturationWorld
public import OAI.NumberTheory.Beal.ProbeCalculus.Series
public import OAI.NumberTheory.Transcendence.Tensor.Price

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector}
variable {W : World L} {a b : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
open Saturation

namespace World

theorem shiftSeq_ctx (W : World L) (s : ι → Plane) (c : Chart L) :
    (W.shiftSeq s).ctx c = (W.ctx c).shift s :=
  (Ctx.shift_shift ..).symm

theorem assigns_iff : W.Assigns A x ↔ W.Local A x ∧ W.At 0 x := by
  unfold Assigns Local At AtSeq Ctx.Assigns
  rw [eventually_and]
  rw [and_and_and_comm, and_self]; rfl

theorem atSeq_const (W : World L) (s : ι → Plane) (f : ∀ i, X i) :
    W.AtSeq s (fun i _ => f i) :=
  ⟨adm_const .., .of_forall fun _ => Ctx.at_const ..⟩

theorem at_const (W : World L) (a : Plane) (f : ∀ i, X i) :
    W.At a (fun i _ => f i) :=
  atSeq_const ..

theorem Assigns.zero (hx : W.Assigns A x) : W.At 0 x :=
  (assigns_iff.mp hx).2

theorem Assigns.loc (hx : W.Assigns A x) : W.Local A x := (assigns_iff.mp hx).1

theorem Assigns.typed (hx : W.Assigns A x) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i)) :
    W.Typed I (fun i w => f i (x i w)) :=
  hx.loc.typed hf

theorem assigns_atom :
    W.Assigns (fun i => Env.atom I (X i)) x ↔ W.Typed I x ∧ W.At 0 x := by
  rw [assigns_iff, local_atom]

variable [Costs]

theorem AtSeq.cool (hx : W.AtSeq s x)
    (h : ∀ᶠ i in u, ∀ r, temp r (t i) ≤ temp r (s i)) :
    W.AtSeq t x :=
  ⟨hx.1, hx.2.mono fun _ hc => hc.cool h⟩

theorem At.cool (hx : W.At a x) (h : ∀ r, temp r b ≤ temp r a) :
    W.At b x :=
  AtSeq.cool hx (.of_forall fun _ => h)

theorem AtSeq.cool_on (hx : W.AtSeq s x) (hi : W.Typed I x)
    (h : ∀ᶠ i in u, ∀ r ∈ I, temp r (t i) ≤ temp r (s i)) :
    W.AtSeq t x :=
  ⟨hx.1, (hx.2.and hi.2).mono fun _ hc => hc.1.cool_on hc.2 h⟩

theorem At.cool_on (hx : W.At a x) (hi : W.Typed I x)
    (h : ∀ r ∈ I, temp r b ≤ temp r a) :
    W.At b x :=
  AtSeq.cool_on hx hi (.of_forall fun _ => h)

theorem AtSeq.of_factors (hx : W.AtSeq s x)
    (h : ∀ᶠ i in u, ∀ w v, x i w = x i v → y i w = y i v) :
    W.AtSeq s y :=
  ⟨hx.1.of_factors h, hx.2.mono fun _ hc =>
    hc.of_factors (h.mono fun _ hi _ _ => hi _ _)⟩

theorem AtSeq.congr (hx : W.AtSeq s x) (h : ∀ᶠ i in u, x i = x' i) :
    W.AtSeq s x' :=
  hx.of_factors (h.mono fun i hi => by rw [hi]; simp)

theorem AtSeq.map (hx : W.AtSeq s x) (f : ∀ i, X i → Y i) :
    W.AtSeq s (fun i w => f i (x i w)) :=
  hx.of_factors (.of_forall fun i _ _ => congrArg (f i))

theorem AtSeq.pair (hx : W.AtSeq s x) (hy : W.AtSeq s y) :
    W.AtSeq s (fun i w => (x i w, y i w)) :=
  ⟨hx.1.pair hy.1, (hx.2.and hy.2).mono fun _ hc => hc.1.pair hc.2⟩

theorem AtSeq.map₂ (hx : W.AtSeq s x) (hy : W.AtSeq s y)
    (f : ∀ i, X i → Y i → Z i) :
    W.AtSeq s (fun i w => f i (x i w) (y i w)) :=
  (hx.pair hy).map fun i z => f i z.1 z.2

theorem atSeq_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    {x : W.Val (fun i => ∀ j, X j i)} :
    W.AtSeq s x ↔ ∀ j, W.AtSeq s (fun i w => x i w j) := by
  refine ⟨fun h j => h.map fun _ x => x j, ?_⟩
  intro h
  exact ⟨adm_pi.mpr fun j => (h j).1,
    (eventually_all.mpr fun j => (h j).2).mono fun _ hc => Ctx.at_pi.mpr hc⟩

theorem At.of_factors (hx : W.At a x)
    (h : ∀ᶠ i in u, ∀ w v, x i w = x i v → y i w = y i v) :
    W.At a y :=
  AtSeq.of_factors hx h

theorem At.congr (hx : W.At a x) (h : ∀ᶠ i in u, x i = x' i) :
    W.At a x' :=
  AtSeq.congr hx h

theorem At.map (hx : W.At a x) (f : ∀ i, X i → Y i) :
    W.At a (fun i w => f i (x i w)) :=
  AtSeq.map hx f

theorem At.pair (hx : W.At a x) (hy : W.At a y) :
    W.At a (fun i w => (x i w, y i w)) :=
  AtSeq.pair hx hy

theorem At.map₂ (hx : W.At a x) (hy : W.At a y)
    (f : ∀ i, X i → Y i → Z i) :
    W.At a (fun i w => f i (x i w) (y i w)) :=
  AtSeq.map₂ hx hy f

theorem at_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    {x : W.Val (fun i => ∀ j, X j i)} :
    W.At a x ↔ ∀ j, W.At a (fun i w => x i w j) :=
  atSeq_pi

theorem Assigns.map (hx : W.Assigns A x) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Local (B i) (f i)) :
    W.Assigns B (fun i w => f i (x i w)) :=
  assigns_iff.mpr ⟨hx.loc.map hf,hx.zero.map _⟩

theorem assigns_prod {z : W.Val (fun i => X i × Y i)} :
    W.Assigns (fun i => (A i).prod (B i)) z ↔
      W.Assigns A (fun i w => (z i w).1) ∧ W.Assigns B (fun i w => (z i w).2) := by
  constructor
  · exact fun h => ⟨h.map (.of_forall fun _ => Env.local_fst),
                     h.map (.of_forall fun _ => Env.local_snd)⟩
  · rintro ⟨hx,hy⟩
    exact assigns_iff.mpr ⟨local_prod.mpr ⟨hx.loc, hy.loc⟩, hx.zero.pair hy.zero⟩

theorem assigns_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    {A : ∀ j i, Env (X j i)} {x : W.Val (fun i => ∀ j, X j i)} :
    W.Assigns (fun i => Env.pi (fun j => A j i)) x ↔
      ∀ j, W.Assigns (A j) (fun i w => x i w j) := by
  simp_rw [assigns_iff]
  rw [local_pi, at_pi, forall_and]

theorem shiftSeq_atSeq : (W.shiftSeq t).AtSeq s x ↔ W.AtSeq (s-t) x := by
  unfold AtSeq
  simp_rw [shiftSeq_ctx, Ctx.at_shift]
  rfl

theorem shift_at : (W.shift b).At a x ↔ W.At (a-b) x :=
  shiftSeq_atSeq

theorem assigns_shift :
    (W.shiftSeq s).Assigns A x ↔ W.Local A x ∧ W.AtSeq (-s) x := by
  rw [assigns_iff, shiftSeq_local]
  change (_ ∧ (W.shiftSeq s).AtSeq 0 x) ↔ _
  rw [shiftSeq_atSeq, zero_sub]

omit [Costs] in
theorem Typed.finite (h : W.Typed I x) : ∀ᶠ i in u, (Set.range (x i)).Finite := by
  obtain ⟨c,hc⟩ := h.1.exists
  refine hc.mono fun i hi => (Set.finite_range (c.eval x i)).subset ?_
  rintro _ ⟨ω,rfl⟩
  exact ⟨_,hi ω⟩

theorem Adm.exists_at (h : W.Adm x) : ∃ t : ι → ℝ, W.AtSeq (fun i => up (t i)) x := by
  obtain ⟨c,hc,r⟩ := (W.eventually_root_le.and h).exists
  obtain ⟨t,ht⟩ := (W.ctx c).exists_at
  exact ⟨t, (lift_at hc (ht.map (c.eval x))).congr (r.mono fun _ hi => funext hi)⟩

end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
