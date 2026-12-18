module

public import OAI.NumberTheory.Beal.ProbeCalculus.ReadTap
public import OAI.NumberTheory.Beal.Asymptotic
public import OAI.NumberTheory.Beal.Cone.AtSite
public import OAI.NumberTheory.Beal.Cone.Costs
public import OAI.NumberTheory.Beal.Cone.Environment
public import OAI.NumberTheory.Beal.Cone.Sector
public import OAI.NumberTheory.Beal.Cone.Price
public import OAI.NumberTheory.Beal.ProbeCalculus.Attachment
public import OAI.NumberTheory.Beal.ProbeCalculus.RawProbes
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadComap
public import OAI.NumberTheory.Beal.ProbeCalculus.SaturationAssignments
public import OAI.NumberTheory.Beal.ProbeCalculus.Series
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Defs
public import OAI.NumberTheory.Transcendence.Tensor.Price
public import OAI.NumberTheory.Beal.ProbeCalculus.SaturationSupplies

section
-- merged from OAI.NumberTheory.Beal.ProbeCalculus.ReadModel

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

structure Rig (L : Series u) (X : ι → Type)
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    {Y : ι → Type} [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    (B : ∀ i, Env (Y i)) where
  b : ∀ i, Body (L.lab i) (X i × Y i)
  fee : Asymptotic u
  enc : ∀ᶠ i in u, (b i).Encodes Prod.snd

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
variable [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)]
variable {R S : Read L A} {x : ∀ i, D i → X i}

@[simps]
def Ctx.run (Γ : Ctx L D) (r : Rig L X B) (x : ∀ i, D i → X i) :
    Ctx L (fun i => D i × Y i) where
  A i := (Γ.A i).prod (B i)
  b i := (Γ.b i).comap Prod.fst + (r.b i).comap (fun p => (x i p.1,p.2))
  sep := by
    filter_upwards [Γ.sep, r.enc] with i hs he
    exact ((hs.encodes_comap _).add_right _).pair
      ((he.comap (fun p : D i × Y i => (x i p.1,p.2))).add_left _)

theorem Ctx.run_ext (Γ : Ctx L D) (r : Rig L X B) (x : ∀ i, D i → X i) :
    Γ.Ext (Γ.run r x) (fun _ => Prod.fst) :=
  ⟨.of_forall fun _ => Env.local_fst, .of_forall fun _ => ⟨_,rfl⟩⟩

def Read.Models (R : Read L A) (r : Rig L X B) : Prop :=
  ∀ ⦃D : ι → Type⦄ [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    ⦃Γ : Ctx L D⦄ ⦃x : ∀ i, D i → X i⦄, Γ.Assigns A x →
    Γ.eval R x = (Γ.run r x).price - Γ.price - r.fee

namespace Rig

@[simps]
def basic (b : ∀ i, Body (L.lab i) (X i)) :
    Rig L X (fun _ => Env.atom default Unit) where
  b i := (b i).comap Prod.fst
  fee := 0
  enc := .of_forall fun _ => ⟨⊥, by simp, fun _ _ _ => rfl⟩

@[simps]
def ticket (p : ProbeRequest L X) : Rig L X p.P.B where
  b i := (p.P.b i).comap (fun z => (p.f i z.1,z.2))
  fee := p.P.seed.price
  enc := p.P.sep.mono fun _ hs => (hs.encodes_comap _).mono (fun _ _ e => (Prod.mk.inj e).2)

@[simps]
def join (r : Rig L X B) (s : Rig L X C) : Rig L X (fun i => (B i).prod (C i)) where
  b i := (r.b i).comap (fun p => (p.1,p.2.1)) + (s.b i).comap (fun p => (p.1,p.2.2))
  fee := r.fee + s.fee
  enc := by
    filter_upwards [r.enc,s.enc] with i hr hs
    exact ((hr.comap (fun p : X i × Y i × Z i => (p.1,p.2.1))).add_right _).pair
      ((hs.comap (fun p : X i × Y i × Z i => (p.1,p.2.2))).add_left _)

end Rig

namespace Ctx

theorem run_ticket (Γ : Ctx L D) (p : ProbeRequest L X) (x : ∀ i, D i → X i) :
    Γ.run (.ticket p) x = Γ.request p x :=
  Ctx.ext (by funext; simp [request]) (by funext; simp [request, Function.comp_def])

theorem run_swap (Γ : Ctx L D) (r : Rig L X B) (p : ProbeRequest L X) (x : ∀ i, D i → X i) :
    ((Γ.run r x).request p (fun i z => x i z.1)).Iso
      ((Γ.request p x).run r (fun i z => x i z.1)) (fun _ => swap3 ..) where
  env := .of_forall fun _ _ _ _ => and_right_comm
  body := .of_forall fun _ => by
    simp only [run_b, request, att_b, Body.comap_add, Body.comap_comap]
    exact add_right_comm ..

theorem run_join (Γ : Ctx L D) (r : Rig L X B) (s : Rig L X C) (x : ∀ i, D i → X i) :
    (Γ.run (r.join s) x).Iso ((Γ.run r x).run s (fun i z => x i z.1))
      (fun _ => Equiv.prodAssoc ..) where
  env := .of_forall fun _ _ _ _ => and_assoc
  body := .of_forall fun _ => by
    simp only [run_b, Rig.join_b, Body.comap_add, Body.comap_comap]
    exact add_assoc ..

theorem Free.run {b : ∀ i, Body (L.lab i) (D i)} (h : Γ.Free b)
    (r : Rig L X B) (x : ∀ i, D i → X i) :
    ((Γ.more b).run r x).price = (Γ.run r x).price := by
  have e : (Γ.more b).run r x = (Γ.run r x).more (fun i => (b i).comap Prod.fst) := by
    refine Ctx.ext (by funext; simp) ?_
    funext i
    simp only [run_b, more_b, Body.comap_add]
    exact add_right_comm ..
  rw [e]
  exact h (Γ.run_ext r x)

end Ctx

namespace Read
open Ctx

variable [Costs] {r : Rig L X B}

theorem models_basic {b : ∀ i, Body (L.lab i) (X i)} :
    R.Models (.basic b) ↔ R.Realizes b := by
  unfold Models Realizes
  refine forall_congr' fun D => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun Γ => forall_congr' fun x => imp_congr_right fun hx => ?_
  have e : (Γ.more (fun i => (b i).comap (x i))).Iso (Γ.run (.basic b) x)
      (fun _ => Equiv.prodPUnit _) :=
    ⟨.of_forall fun _ _ _ _ => ⟨And.left, fun h => ⟨h, Env.rel_refl⟩⟩,
      .of_forall fun _ => by
        simp only [run_b, Rig.basic_b, more_b, Body.comap_add, Body.comap_comap]
        rfl⟩
  rw [e.price, Rig.basic_fee, sub_zero]

theorem models_ticket (p : ProbeRequest L X) : (mk A p).Models (.ticket p) := by
  intro D _ _ Γ x hx
  rw [eval_mk hx, run_ticket]
  rfl

/-- Telescope with a rig. -/
theorem Models.eval_sup (h : R.Models r) (hx : Γ.Assigns A x) (S : Read L A) :
    Γ.eval (R ⊔ S) x =
      Γ.eval R x + (Γ.run r x).eval S (fun i z => x i z.1) := by
  rw [sup_comm, Ctx.eval_sup hx, h hx, h (hx.ext (Γ.request_ext S.rep x))]
  rw [(Γ.run_swap r S.rep x).price]
  change ((Γ.request S.rep x).price - Γ.price - S.rep.P.seed.price) + _ =
    _ + (((Γ.run r x).request S.rep (fun i z => x i z.1)).price -
      (Γ.run r x).price - S.rep.P.seed.price)
  abel

theorem Models.sup {s : Rig L X C} (h : R.Models r) (k : S.Models s) :
    (R ⊔ S).Models (r.join s) := by
  intro D _ _ Γ x hx
  rw [h.eval_sup hx, h hx, k (hx.ext (Γ.run_ext r x)), (Γ.run_join r s x).price,
    Rig.join_fee]
  abel

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end

end

section
-- merged from OAI.NumberTheory.Beal.ProbeCalculus.ReadRaise

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

abbrev ProbeRequest.shift [Costs] (p : ProbeRequest L X) (s : ι → Plane) : ProbeRequest L X :=
  ⟨_, p.P.shift s, p.f⟩

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}
variable {x : ∀ i, D i → X i}
variable [Costs]

/-- Raise the ticket and at the same time raise the letter. -/
def Read.raise (R : Read L A) (t : ℝ) : Read L A :=
  tap (up t) (fun _ => id) ⊔ mk A (R.rep.shift (fun _ => up t))

namespace World
open Read

variable {x : W.Val X}

theorem sees_tap_sup_shift {t : ℝ} (ht : 0 ≤ t) (p : ProbeRequest L X) :
    W.Sees (tap (up t) (fun _ => id) ⊔ Read.mk A (p.shift (fun _ => up t))) x ↔
      (W.shift (-up t)).Sees (Read.mk A p) x := by
  let s : ι → Plane := fun _ => up t
  have e : (W.shift (-up t)).Assigns A x ↔ W.Assigns A x ∧ W.At (up t) x := by
    change (W.shiftSeq (-s)).Assigns A x ↔ _
    rw [assigns_shift, neg_neg, assigns_iff, and_assoc]
    exact and_congr_right (fun _ => ⟨fun h => ⟨At.cool h (fun _ => by simpa), h⟩, And.right⟩)
  rw [sees_sup, sees_tap, sees_mk, sees_mk, e, and_and_and_comm, and_self, ← and_assoc]
  refine and_congr Iff.rfl ?_
  change _ ↔ (W.shiftSeq (-s)).Supplies _ _
  rw [← supplies_shift (W := W.shiftSeq _) (s := s),
    shiftSeq_shiftSeq, neg_add_cancel, shiftSeq_zero]

theorem sees_raise {t : ℝ} (ht : 0 ≤ t) :
    W.Sees (R.raise t) x ↔ (W.shift (-up t)).Sees R x := by
  rw [raise, sees_tap_sup_shift ht, mk_rep]

end World

namespace Read
open Ctx World

theorem cost_raise (R : Read L A) {t : ℝ} (ht : 0 ≤ t) :
    (R.raise t).cost = R.cost + (tap (up t) (fun _ => id) : Read L A).cost := by
  let Γ := base L A
  let s : ι → Plane := fun _ => up t
  have hx := assigns_base L A
  let b i := Body.tap (L.lab i) (up t) (id : X i → X i)
  have he : Γ.more b = (Γ.shift s).more Γ.b :=
    Ctx.ext (by funext; simp) (by funext; simp [b,Γ,s,add_comm])
  have hf : (Γ.shift s).Free Γ.b := by
    change (Γ.shift s).At 0 (fun _ => id)
    rw [at_shift]
    exact hx.2.cool (.of_forall fun _ _ => by simpa [s])
  have hy : (Γ.more b).Assigns A (fun _ => id) := hx.ext (Γ.more_ext b)
  rw [raise, cost, (realizes_tap ..).eval_sup hx, add_comm]
  simp only [Body.comap_id]
  refine congrArg₂ _ ?_ rfl
  rw [eval_mk hy, he, hf.charge]
  exact Γ.inc_shift R.rep.P R.rep.f s

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end

end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

theorem Ctx.price_slide [Costs] {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    {Γ₀ Γ₁ Γm : Ctx L D} (e₀ : Γ₀.A = Γm.A) (e₁ : Γ₁.A = Γm.A)
    (h : ∀ᶠ i in u, Body.Slide t (Γ₀.b i) (Γ₁.b i) (Γm.b i)) :
    Γm.price ≤ (1 - t) • Γ₀.price + t • Γ₁.price := by
  simp only [price, e₀, e₁, ← Asymptotic.mk_const_mul, ← Asymptotic.mk_add]
  exact Asymptotic.mk_mono (by
    filter_upwards [h, Γ₀.sep, Γ₁.sep, Γm.sep] with i hi h₀ h₁ hm
    exact Costs.cost_slide _ hi ht h₀ h₁ hm)

private theorem mix_eq (t : ℝ) (x : Asymptotic u) :
    (1 - t) • x + t • x = x := by rw [← add_smul, sub_add_cancel, one_smul]

theorem Ctx.price_shift_mix [Costs] (Γ : Ctx L D)
    {t : ℝ} (h : c = (1-t) • a + t • b) :
    (Γ.shift (fun _ => c)).price =
      (1-t) • (Γ.shift (fun _ => a)).price + t • (Γ.shift (fun _ => b)).price := by
  simp only [price_shift, h, Costs.drift_mix, Asymptotic.mk_add, Asymptotic.mk_const_mul, smul_add]
  rw [add_add_add_comm ((1-t) • Γ.price), mix_eq]

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R₀ R₁ Rm S₀ S₁ Sm : Read L A} {t : ℝ}

structure Blend (t : ℝ) (R₀ R₁ Rm : Read L A) where
  Y : ι → Type
  [fin : ∀ i, Finite (Y i)]
  [ne : ∀ i, Nonempty (Y i)]
  B : ∀ i, Env (Y i)
  r₀ : Rig L X B
  r₁ : Rig L X B
  rm : Rig L X B
  h₀ : R₀.Models r₀
  h₁ : R₁.Models r₁
  hm : Rm.Models rm
  slide : ∀ᶠ i in u, Body.Slide t (r₀.b i) (r₁.b i) (rm.b i)
  fee : rm.fee = (1 - t) • r₀.fee + t • r₁.fee

attribute [instance] Blend.fin Blend.ne

def Interp (t : ℝ) (R₀ R₁ Rm : Read L A) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ S₀ S₁ Sm : Read L A, Nonempty (Blend t S₀ S₁ Sm) ∧
      S₀.UB R₀ (Asymptotic.const u ε) ∧ S₁.UB R₁ (Asymptotic.const u ε) ∧
      Rm.UB Sm (Asymptotic.const u ε)

variable [Costs] {x : ∀ i, D i → X i}

theorem Blend.eval (h : Blend t R₀ R₁ Rm) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hx : Γ.Assigns A x) :
    Γ.eval Rm x ≤ (1 - t) • Γ.eval R₀ x + t • Γ.eval R₁ x := by
  simp only [h.hm hx, h.h₀ hx, h.h₁ hx, smul_sub, sub_add_sub_comm, mix_eq, h.fee]
  refine sub_le_sub (sub_le_sub ?_ le_rfl) le_rfl
  refine Ctx.price_slide ht (by funext; simp) (by funext; simp) ?_
  exact h.slide.mono fun _ hi => (Body.Slide.refl _).add (hi.comap _)

theorem Interp.eval (h : Interp t R₀ R₁ Rm) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hx : Γ.Assigns A x) :
    Γ.eval Rm x ≤ (1 - t) • Γ.eval R₀ x + t • Γ.eval R₁ x := by
  apply Asymptotic.le_of_forall_le_add_const
  intro ε hε
  obtain ⟨S₀,S₁,Sm,⟨k⟩,h₀,h₁,hm⟩ := h _ (half_pos hε)
  refine (hm hx).trans ?_
  have hk := (k.eval ht hx).trans (add_le_add
    (smul_le_smul_of_nonneg_left (h₀ hx) (sub_nonneg.mpr ht.2))
    (smul_le_smul_of_nonneg_left (h₁ hx) ht.1))
  rw [smul_add, smul_add, add_add_add_comm, mix_eq] at hk
  exact (add_le_add hk le_rfl).trans (by rw [add_assoc, ← map_add, add_halves])

theorem Blend.interp (h : Blend t R₀ R₁ Rm) :
    Interp t R₀ R₁ Rm := by
  intro ε hε
  have k : 0 ≤ Asymptotic.const u ε := Asymptotic.const_nonneg.mpr hε.le
  exact ⟨_,_,_,⟨h⟩,(ub_refl _).weaken k,(ub_refl _).weaken k,(ub_refl _).weaken k⟩

theorem blend_refl (t : ℝ) (R : Read L A) :
    Nonempty (Blend t R R R) := by
  cases R
  exact ⟨⟨_, _, _, _, _, models_ticket _, models_ticket _, models_ticket _,
    .of_forall fun _ => .refl _, (mix_eq ..).symm⟩⟩

theorem Blend.sup (h : Blend t R₀ R₁ Rm) (k : Blend t S₀ S₁ Sm) :
    Nonempty (Blend t (R₀ ⊔ S₀) (R₁ ⊔ S₁) (Rm ⊔ Sm)) := by
  refine ⟨⟨_, _, _, _, _, h.h₀.sup k.h₀, h.h₁.sup k.h₁, h.hm.sup k.hm, ?_, ?_⟩⟩
  · filter_upwards [h.slide, k.slide] with i hi ki
    exact (hi.comap _).add (ki.comap _)
  · rw [Rig.join_fee, Rig.join_fee, Rig.join_fee, smul_add, smul_add, h.fee, k.fee]
    exact add_add_add_comm ..

theorem Interp.cost (h : Interp t R₀ R₁ Rm) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Rm.cost ≤ (1 - t) • R₀.cost + t • R₁.cost :=
  h.eval ht (Ctx.assigns_base ..)

theorem Interp.mono (h : Interp t R₀ R₁ Rm)
    (h₀ : R₀ ≤ S₀) (h₁ : R₁ ≤ S₁) (hm : Sm ≤ Rm) :
    Interp t S₀ S₁ Sm := by
  intro ε hε
  obtain ⟨_,_,_,k,k₀,k₁,km⟩ := h ε hε
  exact ⟨_,_,_, k, k₀.mono le_rfl h₀, k₁.mono le_rfl h₁, km.mono hm le_rfl⟩

theorem Interp.le_sup (h : Interp t R₀ R₁ Rm) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Rm ≤ R₀ ⊔ R₁ := by
  apply le_of_eval
  intro D _ _ Γ x hx he
  have h₀ := (Ctx.eval_mono hx le_sup_left).trans he.le
  have h₁ := (Ctx.eval_mono hx le_sup_right).trans he.le
  exact (h.eval ht hx).trans (add_nonpos
    (smul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) h₀)
    (smul_nonpos_of_nonneg_of_nonpos ht.1 h₁))

theorem interp_refl (t : ℝ) (R : Read L A) : Interp t R R R :=
  (blend_refl t R).some.interp

theorem Interp.sup (h : Interp t R₀ R₁ Rm) (k : Interp t S₀ S₁ Sm) :
    Interp t (R₀ ⊔ S₀) (R₁ ⊔ S₁) (Rm ⊔ Sm) := by
  intro ε hε
  obtain ⟨_,_,_,⟨bh⟩,h₀,h₁,hm⟩ := h _ (half_pos hε)
  obtain ⟨_,_,_,⟨bk⟩,k₀,k₁,km⟩ := k _ (half_pos hε)
  rw [← add_halves ε, map_add]
  exact ⟨_,_,_, bh.sup bk, h₀.sup k₀, h₁.sup k₁, hm.sup km⟩

theorem interp_finset_sup {κ : Type*} {d : Finset κ} {R₀ R₁ Rm : κ → Read L A}
    (h : ∀ j ∈ d, Interp t (R₀ j) (R₁ j) (Rm j)) :
    Interp t (d.sup R₀) (d.sup R₁) (d.sup Rm) := by
  classical
  induction d using Finset.induction with
  | empty => simpa using interp_refl t (⊥ : Read L A)
  | @insert j d hj ih =>
    simp only [Finset.sup_insert]
    exact (h j (by simp)).sup (ih fun k hk => h k (by simp [hk]))

omit [Costs] in
theorem interp_of_approx (h : ∀ ε : ℝ, 0 < ε →
    ∃ S₀ S₁ Sm : Read L A, Interp t S₀ S₁ Sm ∧
      S₀.UB R₀ (Asymptotic.const u ε) ∧ S₁.UB R₁ (Asymptotic.const u ε) ∧
      Rm.UB Sm (Asymptotic.const u ε)) :
    Interp t R₀ R₁ Rm := by
  intro ε hε
  obtain ⟨_,_,_,k,h₀,h₁,hm⟩ := h _ (half_pos hε)
  obtain ⟨_,_,_,bk,k₀,k₁,km⟩ := k _ (half_pos hε)
  rw [← add_halves ε, map_add]
  exact ⟨_,_,_, bk, k₀.trans h₀, k₁.trans h₁, hm.trans km⟩

section
variable {R S : Read L A} {b c bm : ∀ i, Body (L.lab i) (X i)}

theorem interp_of_slide
    (h : R.Realizes b) (k : S.Realizes c) (hm : Rm.Realizes bm)
    (he : ∀ᶠ i in u, Body.Slide t (b i) (c i) (bm i)) :
    Interp t R S Rm := by
  exact Blend.interp ⟨_, _, _, _, _, models_basic.mpr h, models_basic.mpr k,
    models_basic.mpr hm, he.mono (fun _ hi => hi.comap _), by simp⟩

end

theorem interp_tap (f : ∀ i, X i → Y i) (h : c = (1 - t) • a + t • b) :
    Interp t (tap a f : Read L A) (tap b f) (tap c f) := by
  subst c
  exact interp_of_slide (realizes_tap ..) (realizes_tap ..) (realizes_tap ..)
    (.of_forall fun _ => Body.slide_tap ..)

theorem interp_ticket_shift (p : ProbeRequest L X) (h : c = (1 - t) • a + t • b) :
    Interp t (mk A (p.shift (fun _ => a))) (mk A (p.shift (fun _ => b)))
      (mk A (p.shift (fun _ => c))) := by
  refine Blend.interp ⟨_, _, _, _, _, models_ticket _, models_ticket _, models_ticket _, ?_, ?_⟩
  · subst c
    exact .of_forall fun i => ((Body.Slide.refl (p.P.b i)).shift a b).comap _
  · simp only [Rig.ticket_fee, ProbeRequest.shift, Raw.seed_shift]
    exact Ctx.price_shift_mix _ h

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
