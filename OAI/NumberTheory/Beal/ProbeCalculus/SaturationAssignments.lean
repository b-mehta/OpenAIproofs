module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Basic.Countable.Defs
public import OAI.NumberTheory.Beal.ProbeCalculus.RawProbes
public import OAI.NumberTheory.Beal.Cone.Environment
public import OAI.NumberTheory.Beal.Cone.Sector
public import OAI.NumberTheory.Beal.ProbeCalculus.Series
public import OAI.NumberTheory.Beal.Cone.AtSite
public import OAI.NumberTheory.Transcendence.Tensor.Price
public import OAI.NumberTheory.Beal.ProbeCalculus.Attachment
public import OAI.NumberTheory.Beal.Cone.Costs

section
-- merged from OAI.NumberTheory.Beal.ProbeCalculus.SaturationSamples

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal.Saturation
open scoped Classical

variable {ι : Type} {Tag : Type 1}

inductive Address (Args : Tag → ι → Type)
  | root
  | fresh (r : ℕ) (tag : Tag) (n : ℕ) (f : ∀ i, (Fin n → ℕ) → Args tag i)
      (children : Fin n → Address Args)

abbrev Sample (Args : Tag → ι → Type) := Address Args → ℕ

variable {Args : Tag → ι → Type}

def Address.nonce : Address Args → ℕ
  | .root => 0
  | .fresh r _ _ _ _ => r

def Address.request : Address Args → Option (Σ tag, ∀ i, Sample Args → Args tag i)
  | .root => none
  | .fresh _ tag _ f children => some ⟨tag, fun i ω => f i (ω ∘ children)⟩

/-- Projection of the sample space onto one chart. -/
structure Projection (Args : Tag → ι → Type) (C : ι → Type) where
  map : ∀ i, Sample Args → C i
  surj : ∀ i, Function.Surjective (map i)
  supp : Finset (Address Args)
  dep : ∀ i ⦃ω ω'⦄, Set.EqOn ω ω' supp → map i ω = map i ω'

variable {C : ι → Type} (p : Projection Args C)

/-- Coordinates request `(tag,x)` at some fresh address. -/
theorem Projection.exists_address (tag : Tag) (x : ∀ i, C i → Args tag i) :
    ∃ a ∉ p.supp, a.request = some ⟨tag, fun i ω => x i (p.map i ω)⟩ := by
  obtain ⟨r,hr⟩ := Infinite.exists_notMem_finset (p.supp.image Address.nonce)
  let n := Fintype.card p.supp
  let e : Fin n ≃ p.supp := (Fintype.equivFin p.supp).symm
  let c := Subtype.val ∘ e
  have hc := Subtype.val_injective.comp e.injective
  refine ⟨Address.fresh r tag n (fun i y => x i (p.map i (Function.extend c y 0))) c,
    fun h => hr (Finset.mem_image_of_mem _ h), ?_⟩
  rw [Address.request]
  congr 2
  funext i ω
  apply congrArg (x i)
  apply p.dep
  intro a ha
  obtain ⟨k,rfl⟩ : ∃ k, c k = a := ⟨e.symm ⟨a,ha⟩, by simp [c]⟩
  exact hc.extend_apply _ _ _

variable (Y : ι → Type) [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]

/-- Use an address as a variable (via a surjection from ℕ). -/
def letter (a : Address Args) (i : ι) (ω : Sample Args) : Y i :=
  (exists_surjective_nat (Y i)).choose (ω a)

/-- The root projection. -/
def Projection.root : Projection Args Y where
  map := letter Y .root
  surj i y := by
    obtain ⟨r,hr⟩ := (exists_surjective_nat (Y i)).choose_spec y
    exact ⟨fun _ => r, hr⟩
  supp := {.root}
  dep i _ _ e := congrArg (exists_surjective_nat (Y i)).choose (e <| Finset.mem_singleton_self _)

/-- Add a fresh variable to the chart projection. -/
def Projection.fresh (a : Address Args) (ha : a ∉ p.supp) :
    Projection Args (fun i => C i × Y i) where
  map i ω := (p.map i ω, letter Y a i ω)
  surj i z := by
    obtain ⟨ω,hω⟩ := p.surj i z.1
    obtain ⟨r,hr⟩ := (exists_surjective_nat (Y i)).choose_spec z.2
    refine ⟨Function.update ω a r, Prod.ext ((p.dep i ?_).trans hω) ?_⟩
    · exact fun _ hk => Function.update_of_ne (by rintro rfl; contradiction) _ _
    · simpa only [letter, Function.update_self] using hr
  supp := insert a p.supp
  dep i _ _ e := Prod.ext (p.dep i (fun _ h => e (Finset.mem_insert_of_mem h)))
    (congrArg (exists_surjective_nat (Y i)).choose (e <| Finset.mem_insert_self ..))

end OAI.NumberTheory.Beal.ProbeCalculus.Internal.Saturation
end
end

end

section
-- merged from OAI.NumberTheory.Beal.ProbeCalculus.SaturationChart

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

namespace Saturation

/-- Tag of a witness request: a raw probe. -/
structure Tag (L : Series u) where
  X : ι → Type
  [fin : ∀ i, Finite (X i)]
  [grp : ∀ i, AddCommGroup (X i)]
  probe : Raw L X

attribute [instance] Tag.fin Tag.grp

abbrev Args (L : Series u) : Tag L → ι → Type := Tag.X

end Saturation

abbrev Samples (L : Series u) := Saturation.Sample (Saturation.Args L)

namespace Saturation

/-- Chart: context plus projection of the samples. -/
structure Chart (L : Series u) where
  C : ι → Type
  [fin : ∀ i, Finite (C i)]
  [ne : ∀ i, Nonempty (C i)]
  ctx : Ctx L C
  proj : Projection (Args L) C

attribute [instance] Chart.fin Chart.ne

def Chart.root (Γ : Ctx L C) : Chart L where
  C := C
  ctx := Γ
  proj := Projection.root C

structure Edge (c : Chart L) where
  tag : Tag L
  x : ∀ i, c.C i → tag.X i
  supplies : c.ctx.Supplies tag.probe x
  addr : Address (Args L)
  fresh : addr ∉ c.proj.supp
  request : addr.request = some ⟨tag, fun i ω => x i (c.proj.map i ω)⟩

variable {c d e : Chart L}

theorem Edge.addr_injective : Function.Injective (Edge.addr (c := c)) := by
  rintro ⟨t,x,_,a,_,hx⟩ ⟨t',x',_,a',_,hx'⟩ h
  obtain rfl : a = a' := h
  obtain rfl : t = t' := congrArg Sigma.fst (Option.some.inj (hx.symm.trans hx'))
  have hmap := eq_of_heq (Sigma.mk.inj (Option.some.inj (hx.symm.trans hx'))).2
  obtain rfl : x = x' := by
    funext i b
    obtain ⟨ω,rfl⟩ := c.proj.surj i b
    exact congrFun (congrFun hmap i) ω
  rfl

def Edge.target (f : Edge c) : Chart L where
  C i := c.C i × f.tag.probe.Y i
  ctx := c.ctx.att f.tag.probe f.x
  proj := c.proj.fresh f.tag.probe.Y f.addr f.fresh

structure Iso (c d : Chart L) where
  e : ∀ i, d.C i ≃ c.C i
  ctx : c.ctx.Iso d.ctx e
  map : ∀ i ω, e i (d.proj.map i ω) = c.proj.map i ω
  supp : c.proj.supp = d.proj.supp

inductive Step (c : Chart L) : Chart L → Prop where
  | iso {d : Chart L} : Iso c d → Step c d
  | edge (f : Edge c) : Step c f.target

instance : Preorder (Chart L) where
  le := Relation.ReflTransGen Step
  le_refl _ := .refl
  le_trans _ _ _ := Relation.ReflTransGen.trans

theorem Step.le (h : Step c d) : c ≤ d :=
  Relation.ReflTransGen.single h

/-- Attach a supplied probe using a fresh address in the sample space. -/
theorem exists_att [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (P : Raw L X) (x : ∀ i, c.C i → X i)
    (h : c.ctx.Supplies P x) :
    ∃ p : Projection (Args L) (fun i => c.C i × P.Y i),
      c ≤ (⟨_, c.ctx.att P x, p⟩ : Chart L) ∧
      ∀ i ω, (p.map i ω).1 = c.proj.map i ω := by
  let t : Tag L := ⟨_, P⟩
  obtain ⟨a,ha,hr⟩ := c.proj.exists_address t x
  exact ⟨_, (Step.edge ⟨t,x,h,a,ha,hr⟩).le, fun _ _ => rfl⟩

end Saturation
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end

end

section
-- merged from OAI.NumberTheory.Beal.ProbeCalculus.SaturationWorld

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
open Saturation

namespace Saturation.Chart

def sectionMap (c : Chart L) (i : ι) (t : c.C i) : Samples L :=
  (c.proj.surj i t).choose

@[simp] theorem map_sectionMap (c : Chart L) (i : ι) (t : c.C i) :
    c.proj.map i (c.sectionMap i t) = t :=
  (c.proj.surj i t).choose_spec

/-- Evaluate a world value in chart coordinates. -/
def eval (c : Chart L) (x : ∀ i, Samples L → X i) (i : ι) (t : c.C i) : X i :=
  x i (c.sectionMap i t)

/-- Evaluation specializes back to the original value (eventually). -/
def Recovers (c : Chart L) (x : ∀ i, Samples L → X i) : Prop :=
  ∀ᶠ i in u, ∀ ω, c.eval x i (c.proj.map i ω) = x i ω

/-- Lift a chart value to the sample space. -/
def lift (c : Chart L) (x : ∀ i, c.C i → X i) (i : ι) (ω : Samples L) : X i :=
  x i (c.proj.map i ω)

end Saturation.Chart

/-- A chart determines a saturated world. -/
structure World (L : Series u) where
  root : Chart L
  offset : ι → Plane

namespace World

def ofCtx (Γ : Ctx L C) : World L :=
  ⟨Chart.root Γ, 0⟩

def shiftSeq (W : World L) (s : ι → Plane) : World L :=
  ⟨W.root, W.offset + s⟩

def shift (W : World L) (a : Plane) : World L :=
  W.shiftSeq (fun _ => a)

abbrev Ω (_W : World L) := Samples L

abbrev Val (W : World L) (X : ι → Type) := ∀ i, W.Ω → X i

def generic (Γ : Ctx L C) : (ofCtx Γ).Val C :=
  (ofCtx Γ).root.proj.map

/-- Filter of sufficiently large charts. -/
def charts (W : World L) : Filter (Chart L) :=
  map (Subtype.val : Set.Ici W.root → _) atTop

def ctx (W : World L) (c : Chart L) : Ctx L c.C :=
  c.ctx.shift W.offset

def Adm (W : World L) (x : W.Val X) : Prop :=
  ∀ᶠ c in W.charts, c.Recovers x

def Typed (W : World L) (I : Sector) (x : W.Val X) : Prop :=
  W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).Typed I (c.eval x)

def Local (W : World L) (A : ∀ i, Env (X i)) (x : W.Val X) : Prop :=
  W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).Local A (c.eval x)

def AtSeq (W : World L) (s : ι → Plane) (x : W.Val X) : Prop :=
  W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).At s (c.eval x)

def At (W : World L) (a : Plane) (x : W.Val X) : Prop :=
  W.AtSeq (fun _ => a) x

def Assigns (W : World L) (A : ∀ i, Env (X i)) (x : W.Val X) : Prop :=
  W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).Assigns A (c.eval x)

def Supplies [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (W : World L) (P : Raw L X) (x : W.Val X) : Prop :=
  W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).Supplies P (c.eval x)

/-- A body is free on a given value (occurrence). -/
def Free (W : World L) (b : ∀ i, Body (L.lab i) (X i)) (x : W.Val X) : Prop :=
  W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).Free (fun i => (b i).comap (c.eval x i))

end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end

end

section
-- merged from OAI.NumberTheory.Beal.ProbeCalculus.SaturationDiamond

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

namespace Saturation

variable {c d e : Chart L}

def Iso.symm (h : Iso c d) : Iso d c where
  e i := (h.e i).symm
  ctx := h.ctx.symm
  map i ω := (h.e i).symm_apply_eq.mpr (h.map i ω).symm
  supp := h.supp.symm

/-- Edge following an isomorphism. -/
def Edge.transport (f : Edge c) (h : Iso c d) : Edge d where
  tag := f.tag
  x i t := f.x i (h.e i t)
  supplies := f.supplies.ext h.ctx.ext
  addr := f.addr
  fresh := h.supp ▸ f.fresh
  request := by simpa only [h.map] using f.request

def Edge.iso_transport (f : Edge c) (h : Iso c d) :
    Iso f.target (f.transport h).target where
  e i := (h.e i).prodCongr (Equiv.refl _)
  ctx := h.ctx.att _ _
  map i ω := Prod.ext (h.map i ω) rfl
  supp := congrArg (insert f.addr) h.supp

/-- Edge following a distinct edge. -/
def Edge.after (f g : Edge c) (h : f.addr ≠ g.addr) : Edge g.target where
  tag := f.tag
  x i p := f.x i p.1
  supplies := f.supplies.ext (c.ctx.att_ext ..)
  addr := f.addr
  fresh := fun m => f.fresh ((Finset.mem_insert.mp m).resolve_left h)
  request := f.request

def Edge.swap (f g : Edge c) (h : f.addr ≠ g.addr) :
    Iso (g.after f (Ne.symm h)).target (f.after g h).target where
  e _ := swap3 ..
  ctx := c.ctx.att_swap ..
  map _ _ := rfl
  supp := Finset.insert_comm ..

/-- Amalgamation: the free-attachment preorder is confluent. -/
theorem diamond (hd : c ≤ d) (he : c ≤ e) : ∃ k, d ≤ k ∧ e ≤ k := by
  refine Relation.church_rosser (r := Step) ?_ hd he
  rintro c d e hd (h | g)
  · exact ⟨d, .refl, .tail (.single (.iso h.symm)) hd⟩
  rcases hd with h | f
  · exact ⟨_, .single (.edge (g.transport h)), .single (.iso (g.iso_transport h))⟩
  by_cases h : f.addr = g.addr
  · obtain rfl := Edge.addr_injective h
    exact ⟨_, .refl, .refl⟩
  · exact ⟨_, .single (.edge (g.after f (Ne.symm h))),
        .tail (.single (.edge (f.after g h))) (.iso (g.swap f (Ne.symm h)))⟩

instance (c : Chart L) : IsDirectedOrder (Set.Ici c) := by
  constructor
  rintro ⟨_,hd⟩ ⟨_,he⟩
  obtain ⟨k,hdk,hek⟩ := diamond hd he
  exact ⟨⟨k,le_trans hd hdk⟩, hdk, hek⟩

end Saturation

namespace World

instance (W : World L) : W.charts.NeBot := by unfold charts; infer_instance

theorem eventually_ge {c : Chart L} (hc : W.root ≤ c) : ∀ᶠ d in W.charts, c ≤ d :=
  eventually_ge_atTop (⟨c,hc⟩ : Set.Ici W.root)

theorem eventually_root_le (W : World L) : ∀ᶠ c in W.charts, W.root ≤ c :=
  eventually_ge le_rfl

end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end

end

section
-- merged from OAI.NumberTheory.Beal.ProbeCalculus.SaturationTyping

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

theorem adm_const (W : World L) (f : ∀ i, X i) :
    W.Adm (fun i _ => f i) :=
  .of_forall fun _ => .of_forall fun _ _ => rfl

theorem Adm.of_factors (hx : W.Adm x)
    (h : ∀ᶠ i in u, ∀ w v, x i w = x i v → y i w = y i v) :
    W.Adm y :=
  hx.mono fun _ hc => (hc.and h).mono fun _ h ω => h.2 _ _ (h.1 ω)

theorem Adm.congr (hx : W.Adm x) (h : ∀ᶠ i in u, x i = x' i) : W.Adm x' :=
  hx.of_factors (h.mono fun i hi => by rw [hi]; simp)

theorem Adm.map (hx : W.Adm x) (f : ∀ i, X i → Y i) :
    W.Adm (fun i w => f i (x i w)) :=
  hx.of_factors (.of_forall fun i _ _ => congrArg (f i))

theorem Adm.pair (hx : W.Adm x) (hy : W.Adm y) :
    W.Adm (fun i w => (x i w, y i w)) :=
  (hx.and hy).mono fun _ hc => (hc.1.and hc.2).mono fun _ h ω => Prod.ext (h.1 ω) (h.2 ω)

theorem adm_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    {x : W.Val (fun i => ∀ j, X j i)} :
    W.Adm x ↔ ∀ j, W.Adm (fun i w => x i w j) :=
  ⟨fun h j => h.map fun _ x => x j,
   fun h => (eventually_all.mpr h).mono fun _ hc =>
    (eventually_all.mpr hc).mono fun _ h ω => funext fun j => h j ω⟩

theorem local_const (W : World L) (A : ∀ i, Env (X i)) (f : ∀ i, X i) :
    W.Local A (fun i _ => f i) :=
  ⟨adm_const .., .of_forall fun _ => .of_forall fun _ _ _ _ _ => Env.rel_refl⟩

theorem Local.congr (hx : W.Local A x) (h : ∀ᶠ i in u, x i = x' i) : W.Local A x' :=
  ⟨hx.1.congr h, hx.2.mono fun _ hc => (hc.and h).mono fun i hi => by
    show Env.Local _ _ (fun _ => x' i _)
    rw [← hi.2]
    exact hi.1⟩

theorem Local.map (hx : W.Local A x) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Local (B i) (f i)) :
    W.Local B (fun i w => f i (x i w)) :=
  ⟨hx.1.map _, hx.2.mono fun _ hc => (hc.and hf).mono fun _ hi => hi.2.comp hi.1⟩

theorem local_prod {z : W.Val (fun i => X i × Y i)} :
    W.Local (fun i => (A i).prod (B i)) z ↔
      W.Local A (fun i w => (z i w).1) ∧ W.Local B (fun i w => (z i w).2) := by
  constructor
  · exact fun h => ⟨h.map (.of_forall fun _ => Env.local_fst),
                     h.map (.of_forall fun _ => Env.local_snd)⟩
  · rintro ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩
    exact ⟨hx.pair hy, (hx'.and hy').mono fun _ hc =>
      (hc.1.and hc.2).mono fun _ h _ _ _ r => ⟨h.1 r,h.2 r⟩⟩

theorem local_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    {A : ∀ j i, Env (X j i)} {x : W.Val (fun i => ∀ j, X j i)} :
    W.Local (fun i => Env.pi (fun j => A j i)) x ↔
      ∀ j, W.Local (A j) (fun i w => x i w j) := by
  refine ⟨fun h j => h.map (.of_forall fun _ _ _ _ r => r j), ?_⟩
  intro h
  exact ⟨adm_pi.mpr fun j => (h j).1,
    (eventually_all.mpr fun j => (h j).2).mono fun _ hc =>
      (eventually_all.mpr hc).mono fun _ hi _ _ _ r j => hi j r⟩

theorem local_atom :
    W.Local (fun i => Env.atom I (X i)) x ↔ W.Typed I x := by
  simp [Local, Typed, Ctx.Local, Ctx.Typed]

theorem Local.typed (hx : W.Local A x) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i)) :
    W.Typed I (fun i w => f i (x i w)) :=
  local_atom.mp (hx.map (hf.mono fun _ => Env.local_atom.mpr))

theorem Typed.mono (hx : W.Typed I x) (h : I ≤ J) : W.Typed J x :=
  ⟨hx.1, hx.2.mono fun _ hc => hc.mono fun _ hi => hi.mono h⟩

theorem typed_const (W : World L) (I : Sector) (f : ∀ i, X i) :
    W.Typed I (fun i _ => f i) :=
  local_atom.mp (local_const ..)

theorem Typed.of_factors (hx : W.Typed I x)
    (h : ∀ᶠ i in u, ∀ w v, x i w = x i v → y i w = y i v) :
    W.Typed I y :=
  ⟨hx.1.of_factors h, hx.2.mono fun _ hc =>
    (hc.and h).mono fun _ hi _ _ r => hi.2 _ _ (hi.1 r)⟩

theorem Typed.congr (hx : W.Typed I x) (h : ∀ᶠ i in u, x i = x' i) :
    W.Typed I x' :=
  local_atom.mp ((local_atom.mpr hx).congr h)

theorem Typed.map (hx : W.Typed I x) (f : ∀ i, X i → Y i) :
    W.Typed I (fun i w => f i (x i w)) :=
  (local_atom.mpr hx).typed (.of_forall fun _ => Env.typed_atom)

theorem Typed.pair (hx : W.Typed I x) (hy : W.Typed I y) :
    W.Typed I (fun i w => (x i w, y i w)) :=
  ⟨hx.1.pair hy.1, (hx.2.and hy.2).mono fun _ hc =>
    (hc.1.and hc.2).mono fun _ h _ _ r => Prod.ext (h.1 r) (h.2 r)⟩

theorem Typed.map₂ (hx : W.Typed I x) (hy : W.Typed I y)
    (f : ∀ i, X i → Y i → Z i) :
    W.Typed I (fun i w => f i (x i w) (y i w)) :=
  (hx.pair hy).map fun i z => f i z.1 z.2

theorem typed_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    {x : W.Val (fun i => ∀ j, X j i)} :
    W.Typed I x ↔ ∀ j, W.Typed I (fun i w => x i w j) := by
  refine ⟨fun h j => h.map fun _ x => x j, ?_⟩
  intro h
  exact ⟨adm_pi.mpr fun j => (h j).1,
    (eventually_all.mpr fun j => (h j).2).mono fun _ hc =>
      (eventually_all.mpr hc).mono fun _ hi _ _ r => funext fun j => hi j r⟩

theorem Typed.neg [∀ i, Neg (X i)] (hx : W.Typed I x) : W.Typed I (-x) :=
  hx.map fun _ a => -a

theorem Typed.add [∀ i, Add (X i)] (hx : W.Typed I x) (hx' : W.Typed I x') :
    W.Typed I (x + x') :=
  hx.map₂ hx' fun _ a b => a + b

theorem Typed.sub [∀ i, Sub (X i)] (hx : W.Typed I x) (hx' : W.Typed I x') :
    W.Typed I (x - x') :=
  hx.map₂ hx' fun _ a b => a - b

theorem shiftSeq_local :
    (W.shiftSeq s).Local A x ↔ W.Local A x := Iff.rfl

@[simp] theorem shiftSeq_zero (W : World L) : W.shiftSeq 0 = W := by simp [shiftSeq]
theorem shiftSeq_shiftSeq (W : World L) (s t : ι → Plane) :
    (W.shiftSeq s).shiftSeq t = W.shiftSeq (s+t) := by simp [shiftSeq, add_assoc]

theorem shift_shift (W : World L) (a b : Plane) :
    (W.shift a).shift b = W.shift (a+b) := shiftSeq_shiftSeq _ _ _

@[simp] theorem shiftSeq_typed : (W.shiftSeq s).Typed I x ↔ W.Typed I x := Iff.rfl
@[simp] theorem shift_typed : (W.shift a).Typed I x ↔ W.Typed I x := Iff.rfl

end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end

end

section
-- merged from OAI.NumberTheory.Beal.ProbeCalculus.SaturationTransport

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

variable {c d : Chart L}

/-- For comparable charts, a supply-reflecting context map. -/
structure Transition (c d : Chart L) where
  f : ∀ i, d.C i → c.C i
  map : ∀ i ω, f i (d.proj.map i ω) = c.proj.map i ω
  ext : c.ctx.Ext d.ctx f
  supplies {X : ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (P : Raw L X) (x : ∀ i, c.C i → X i) :
    d.ctx.Supplies P (fun i t => x i (f i t)) ↔ c.ctx.Supplies P x

theorem transition [Costs] (h : c ≤ d) : Nonempty (Transition c d) := by
  change Relation.ReflTransGen Step c d at h
  induction h with
  | refl => exact ⟨fun _ => id, fun _ _ => rfl, Ctx.ext_refl _, fun _ _ => Iff.rfl⟩
  | @tail d e _ h ih =>
    obtain ⟨g⟩ := ih
    have : Nonempty (Transition d e) := by
      rcases h with h | f
      · exact ⟨_, h.map, h.ctx.ext, fun _ _ => h.ctx.supplies⟩
      · exact ⟨fun _ => Prod.fst, fun _ _ => rfl, Ctx.att_ext .., fun _ _ => f.supplies.att⟩
    obtain ⟨k⟩ := this
    refine ⟨fun i t => g.f i (k.f i t), fun i ω => ?_, g.ext.trans k.ext, ?_⟩
    · rw [k.map, g.map]
    · intro _ _ _ P x
      exact (k.supplies P (fun i t => x i (g.f i t))).trans (g.supplies P x)

theorem Transition.eval_lift (g : Transition c d) (x : ∀ i, c.C i → X i) :
    d.eval (c.lift x) = fun i t => x i (g.f i t) := by
  funext i t
  unfold Chart.eval Chart.lift
  rw [← g.map, Chart.map_sectionMap]

theorem Transition.ext_ctx (g : Transition c d) (W : World L) :
    (W.ctx c).Ext (W.ctx d) g.f :=
  g.ext.shift _

variable [Costs]

theorem lift_adm (hc : W.root ≤ c) (x : ∀ i, c.C i → X i) :
    W.Adm (c.lift x) := by
  refine (eventually_ge hc).mono fun d hd => ?_
  obtain ⟨g⟩ := transition hd
  unfold Chart.Recovers
  rw [g.eval_lift]
  exact .of_forall fun i ω => congrArg _ (g.map i ω)

variable {x : ∀ i, c.C i → X i}

theorem lift_typed (hc : W.root ≤ c) (h : (W.ctx c).Typed I x) :
    W.Typed I (c.lift x) := by
  refine ⟨lift_adm hc _, (eventually_ge hc).mono fun d hd => ?_⟩
  obtain ⟨g⟩ := transition hd
  rw [g.eval_lift]
  exact h.ext (g.ext_ctx _)

theorem lift_local (hc : W.root ≤ c) (h : (W.ctx c).Local A x) :
    W.Local A (c.lift x) := by
  refine ⟨lift_adm hc _, (eventually_ge hc).mono fun d hd => ?_⟩
  obtain ⟨g⟩ := transition hd
  rw [g.eval_lift]
  exact h.ext (g.ext_ctx _)

theorem lift_at (hc : W.root ≤ c) (h : (W.ctx c).At s x) :
    W.AtSeq s (c.lift x) := by
  refine ⟨lift_adm hc _, (eventually_ge hc).mono fun d hd => ?_⟩
  obtain ⟨g⟩ := transition hd
  rw [g.eval_lift]
  exact h.ext (g.ext_ctx _)

theorem lift_assigns (hc : W.root ≤ c) (h : (W.ctx c).Assigns A x) :
    W.Assigns A (c.lift x) := by
  refine ⟨lift_adm hc _, (eventually_ge hc).mono fun d hd => ?_⟩
  obtain ⟨g⟩ := transition hd
  rw [g.eval_lift]
  exact h.ext (g.ext_ctx _)

theorem lift_free {b : ∀ i, Body (L.lab i) (X i)}
    (hc : W.root ≤ c) (h : (W.ctx c).Free (fun i => (b i).comap (x i))) :
    W.Free b (c.lift x) := by
  refine ⟨lift_adm hc _, (eventually_ge hc).mono fun d hd => ?_⟩
  obtain ⟨g⟩ := transition hd
  rw [g.eval_lift]
  simpa [Function.comp_def] using h.ext (g.ext_ctx W)

section
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] {P : Raw L X}

theorem ctx_supplies :
    (W.ctx c).Supplies P x ↔ c.ctx.Supplies (P.shift (-W.offset)) x := by
  rw [← Ctx.supplies_shift (s := -W.offset), ctx, Ctx.shift_shift, add_neg_cancel,
    Ctx.shift_zero]

theorem lift_supplies (hc : W.root ≤ c) :
    W.Supplies P (c.lift x) ↔ (W.ctx c).Supplies P x := by
  unfold Supplies
  rw [and_iff_right (lift_adm hc x)]
  refine Iff.trans ?_ (eventually_const (f := W.charts))
  apply eventually_congr
  refine (eventually_ge hc).mono fun d hd => ?_
  obtain ⟨g⟩ := transition hd
  rw [g.eval_lift, ctx_supplies, ctx_supplies, g.supplies]

end

omit [Costs] in
theorem ctx_ofCtx (Γ : Ctx L C) :
    (ofCtx Γ).ctx (ofCtx Γ).root = Γ :=
  Γ.shift_zero

variable {Γ : Ctx L C} {x : ∀ i, C i → X i}

theorem generic_typed (h : Γ.Typed I x) :
    (ofCtx Γ).Typed I (fun i ω => x i (generic Γ i ω)) :=
  lift_typed (W := ofCtx Γ) (x := x) le_rfl (by rw [ctx_ofCtx]; exact h)

theorem generic_assigns (h : Γ.Assigns A x) :
    (ofCtx Γ).Assigns A (fun i ω => x i (generic Γ i ω)) :=
  lift_assigns (W := ofCtx Γ) (x := x) le_rfl (by rw [ctx_ofCtx]; exact h)

theorem generic_supplies [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] {P : Raw L X} :
    (ofCtx Γ).Supplies P (fun i ω => x i (generic Γ i ω)) ↔ Γ.Supplies P x := by
  exact (lift_supplies (W := ofCtx Γ) (x := x) le_rfl).trans (by rw [ctx_ofCtx])

theorem supplies_iff_ctx
    [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]
    {P : Raw L Y} {Q : Raw L Z}
    {f : ∀ i, X i → Y i} {g : ∀ i, X i → Z i} :
    (∀ (W : World L) (x : W.Val X), W.Assigns A x →
      W.Supplies P (fun i w => f i (x i w)) → W.Supplies Q (fun i w => g i (x i w))) ↔
    (∀ (C : ι → Type) [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
      (Γ : Ctx L C) (x : ∀ i, C i → X i), Γ.Assigns A x →
      Γ.Supplies P (fun i c => f i (x i c)) → Γ.Supplies Q (fun i c => g i (x i c))) := by
  constructor
  · intro h C _ _ Γ x hx hp
    exact generic_supplies.mp (h _ _ (generic_assigns hx)
      (generic_supplies (x := fun i c => f i (x i c)) |>.mpr hp))
  · intro h W x hx hp
    refine ⟨hx.1.map _, (hx.2.and hp.2).mono fun c hc => ?_⟩
    exact h _ _ _ hc.1 hc.2

end World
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
