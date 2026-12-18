module

public import OAI.NumberTheory.Transcendence.Curves.Paths.GalExists
public import OAI.NumberTheory.Transcendence.Deep.Lisse.EtGalois
public import OAI.NumberTheory.Transcendence.Curves.Paths.Sheets
import OAI.NumberTheory.Transcendence.Curves.RCost.SplitDiagonal
import OAI.NumberTheory.Transcendence.Curves.RCost.SplitMap
public import OAI.NumberTheory.Transcendence.Curves.Paths.ArithmeticBridge

section
-- merged from OAI.NumberTheory.Transcendence.Curves.Paths.FiniteLabels

/-!
# Arithmetic covers attached to finite path labels

Realize two fiber systems via arithmetic monodromy, extending labels
to all points and embeddings. This part does not require degree estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.FiniteLabels

open Set Function Topology Matrix
open ArithmeticBridge Series

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
    {ι ι' ι'' : k →+* ℂ}

structure Arrow (x : Sol ι A) (y : Sol ι' A) where
  σ : Gal(ℂ/ℚ)
  mid : Sol ι' A
  conj : Sol.Conj σ x mid
  p : ProPath mid y

variable {x : Sol ι A} {y : Sol ι' A} {z : Sol ι'' A}

def Arrow.act (f : Arrow x y) (B : FinEt k A) : B.Fiber x ≃ B.Fiber y :=
  (Sol.conj f.σ f.conj).trans (B.tr f.p)

variable {α : Type} [Finite α] [DecidableEq α]

abbrev GroupMat (α : Type) [Finite α] [DecidableEq α] (n m : ℕ) :=
  GL (Word α n) (ZMod m)

variable (a : Sol (RingHom.id k) A) (n m : ℕ) [NeZero m]
    (b : PathBasis (Sol ι A) α) (b' : PathBasis (Sol ι' A) α)
    (b'' : PathBasis (Sol ι'' A) α)

def mat (f : Arrow x y) : GroupMat α n m :=
  labelGL (b'.proLabel (ZMod m) n f.p) *
    GeneralLinearGroup.map (ZHat.mod m)
      (b.galMatrix n b' (a.extend ι) x (a.extend ι') f.mid f.σ)

variable [SmoothCurve k A] [ProGalois]

def thenArrow (f : Arrow x y) (g : Arrow y z)
    (w : Sol ι'' A) (hw : Sol.Conj g.σ f.mid w) : Arrow x z :=
  ⟨_, w, f.conj.trans hw, (ProPath.gal g.σ hw g.conj f.p).trans g.p⟩

lemma act_thenArrow (f : Arrow x y) (g : Arrow y z)
    (w : Sol ι'' A) (hw : Sol.Conj g.σ f.mid w) (B) (u : B.Fiber x) :
    (thenArrow f g w hw).act B u = g.act B (f.act B u) := by
  change B.tr ((ProPath.gal g.σ hw g.conj f.p).trans g.p)
      (Sol.conj g.σ hw (Sol.conj f.σ f.conj u)) = _
  rw [B.tr_trans, (ProPath.galRel ..).tr_conj]
  rfl

lemma mat_thenArrow (f : Arrow x y) (g : Arrow y z)
    (w : Sol ι'' A) (hw : Sol.Conj g.σ f.mid w) :
    mat a n m b b'' (thenArrow f g w hw) = mat a n m b' b'' g * mat a n m b b' f := by
  have e := a.conj_extend g.conj.base
  have tr := b'.mod_galMatrix_transport n b'' m e (ProPath.galRel g.σ hw g.conj f.p)
  simp only [mat, thenArrow, PathBasis.proLabel_trans]
  rw [b.galMatrix_mul n b' b'' (a.conj_extend f.conj.base) f.conj e hw,
    map_mul, map_mul, mul_assoc, ← mul_assoc _ _ (GeneralLinearGroup.map _ (b.galMatrix ..)), ← tr]
  simp only [mul_assoc]

variable [NumberField k]

omit [ProGalois] in
lemma conjugate (ι ι' : k →+* ℂ) : ∃ σ : Gal(ℂ/ℚ), ∀ t, σ (ι t) = ι' t := by
  let i : k →ₐ[ℚ] ℂ := ⟨ι, by simp⟩
  let j : k →ₐ[ℚ] ℂ := ⟨ι', by simp⟩
  let e : k ≃ₐ[ℚ] i.fieldRange := AlgEquiv.ofInjectiveField i
  obtain ⟨σ, h⟩ := Fields.exists_extend (j.comp e.symm.toAlgHom)
    (.inl (by erw [← e.trdeg_eq, trdeg_eq_zero]; exact Cardinal.aleph0_pos))
  exact ⟨σ, fun t => (h (e t)).trans (congrArg j (e.symm_apply_apply _))⟩

omit [ProGalois] [Finite α] [DecidableEq α] [SmoothCurve k A] in
include b' in
lemma arrow_nonempty : Nonempty (Arrow x y) := by
  obtain ⟨σ, h⟩ := conjugate ι ι'
  exact ⟨σ, Sol.conj σ h x, Sol.Conj.conj σ h x, .of (b'.refPath _ _)⟩

def loop (g : Pair x) : Arrow x x := ⟨g.σ, x, g.fix, g.p⟩

variable [ConnectedSpace (PrimeSpectrum A)] [CurveComponents]

lemma etRep :
    ∃ r : Γ (a.extend ι) →* GroupMat α n m, IsLocallyConstant r ∧
      ∀ g γ, Match g γ → mat a n m b b (loop g) = r γ := by
  apply descend_pair
  · unfold mat loop
    have hx := a.algebraic_extend ι
    have gp := b.continuous_galMatrix n b hx hx (fun g => g.fix) (fun g => g.fix) Pair.continuous_σ
    intro s
    apply IsOpen.preimage _ (isOpen_discrete s)
    apply Continuous.mul
    · exact continuous_of_discreteTopology.comp (b.continuous_proLabel.comp Pair.continuous_p)
    · apply PathBasis.embedding_units.continuous_iff.mpr
      exact (Units.continuous_val.comp gp).matrix_map (ZHat.continuous_mod m)
  · intro g h
    exact mat_thenArrow a n m b b b (loop h) (loop g) _ g.fix
  · intro g h e hp
    have hx := a.algebraic_extend ι
    simp only [mat, loop, b.galMatrix_ext n b hx hx g.fix g.fix e, hp]

variable {X J : Type}

omit [NumberField k] [SmoothCurve k A] [CurveComponents] [ProGalois]
  [ConnectedSpace (PrimeSpectrum A)] in
lemma restrict_perm [Finite J] (i : J ↪ X) (p : Equiv.Perm X)
    (h : ∀ j, p (i j) ∈ range i) :
    ∃ e : Equiv.Perm J, ∀ j, i (e j) = p (i j) := by
  choose f hf using h
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp (by
    intro a b he; apply i.injective; apply p.injective; rw [← hf, ← hf, he])), hf⟩

omit [NumberField k] [SmoothCurve k A] [CurveComponents] [ProGalois] in
lemma realize_sub [Finite J] (i : J ↪ X) (r : Γ x →* Equiv.Perm X)
    (hc : IsLocallyConstant r) (h : ∀ γ j, r γ (i j) ∈ range i) :
    ∃ (B : FinEt k A) (e : B.Fiber x ≃ J),
      ∀ γ u, i (e (perm x B γ u)) = r γ (i (e u)) := by
  choose p hp using fun γ => restrict_perm i (r γ) (h γ)
  let d : Γ x →* Equiv.Perm J := MonoidHom.mk' p (by
    intro γ δ
    exact Equiv.ext fun j => i.injective (by rw [hp, Equiv.Perm.mul_apply, hp, hp, map_mul]; rfl))
  have lc : IsLocallyConstant p := by
    rw [IsLocallyConstant.iff_eventually_eq] at *
    intro γ
    filter_upwards [hc γ] with δ h
    exact Equiv.ext fun j => i.injective (by rw [hp, hp, h])
  obtain ⟨B, e, m⟩ := realize x d lc
  exact ⟨B, e, fun γ u => by rw [m]; exact hp γ _⟩

def Stable (i : J ↪ X) (r : GroupMat α n m →* Equiv.Perm X) : Prop :=
  ∀ {ι ι'} (b : PathBasis (Sol ι A) α) (b' : PathBasis (Sol ι' A) α)
    {x : Sol ι A} {y : Sol ι' A} (f : Arrow x y) (j : J),
    r (mat a n m b b' f) (i j) ∈ range i

lemma label_base [Finite J] (i : J ↪ X) (r : GroupMat α n m →* Equiv.Perm X)
    (h : Stable a n m i r) :
    ∃ (B : FinEt k A) (e : B.Fiber (a.extend ι) ≃ J),
      ∀ f : Arrow (a.extend ι) (a.extend ι), ∀ u,
        i (e (f.act B u)) = r (mat a n m b b f) (i (e u)) := by
  obtain ⟨d, lc, hd⟩ := etRep a n m b
  obtain ⟨B, e, g⟩ := realize_sub i (r.comp d) (lc.comp r) (by
    intro γ j
    obtain ⟨p, hp⟩ := exists_match a γ
    rw [MonoidHom.comp_apply, ← hd p γ hp]
    exact h b b _ j)
  refine ⟨B, e, ?_⟩
  rintro ⟨σ, w, t, p⟩ u
  have e' : w = a.extend ι := Sol.ext (fun z => (t z).symm.trans (a.conj_extend t.base z))
  subst w
  let q : Pair (a.extend ι) := ⟨σ, t, p⟩
  obtain ⟨γ, hm⟩ := Pair.exists_match (a.algebraic_extend ι) q
  change i (e (q.move B u)) = r (mat a n m b b (loop q)) _
  rw [hd q γ hm, hm B]
  exact g _ _

lemma labels [Finite J] (i : J ↪ X) (r : GroupMat α n m →* Equiv.Perm X)
    (h : Stable a n m i r)
    (b₀ : PathBasis (Sol ι A) α) :
    ∃ (B : FinEt k A) (e : ∀ {s} (_ : PathBasis (Sol s A) α) (x : Sol s A), B.Fiber x ≃ J),
      ∀ {s t} (b : PathBasis (Sol s A) α) (b' : PathBasis (Sol t A) α)
        {x : Sol s A} {y : Sol t A} (f : Arrow x y) (u),
        i (e b' y (f.act B u)) = r (mat a n m b b' f) (i (e b x u)) := by
  obtain ⟨B, d, hd⟩ := label_base a n m b₀ i r h
  have step {s} (b : PathBasis (Sol s A) α) (x : Sol s A) :
      ∃ e : B.Fiber x ≃ J, ∀ f : Arrow (a.extend ι) x, ∀ u,
        i (e (f.act B u)) = r (mat a n m b₀ b f) (i (d u)) := by
    obtain ⟨g⟩ : Nonempty (Arrow x (a.extend ι)) := arrow_nonempty b₀
    obtain ⟨p, hp⟩ := restrict_perm i _ (h b b₀ g)
    refine ⟨(g.act B).trans (d.trans p.symm), fun f u => ?_⟩
    apply (r (mat a n m b b₀ g)).injective
    have k := hd (thenArrow f g _ (Sol.Conj.conj _ g.conj.base _)) u
    rw [mat_thenArrow a n m b₀ b b₀, act_thenArrow, map_mul] at k
    rwa [← hp, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  choose e he using fun {s} => @step s
  refine ⟨B, e, ?_⟩
  intro s t b b' x y f u
  obtain ⟨g⟩ : Nonempty (Arrow (a.extend ι) x) := arrow_nonempty b
  obtain ⟨u, rfl⟩ := (g.act B).surjective u
  have k := he b' y (thenArrow g f _ (Sol.Conj.conj _ f.conj.base _)) u
  rw [act_thenArrow, mat_thenArrow a n m b₀ b b', map_mul] at k
  rw [he b x]
  exact k

structure FrameTag (a : Sol (RingHom.id k) A)
    (α : Type) [Finite α] [DecidableEq α] (n m : ℕ) [NeZero m] (B : FinEt k A) where
  label {s} (c : PathBasis (Sol s A) α) (x : Sol s A) : B.Fiber x ≃ GroupMat α n m
  rule {s t} (b : PathBasis (Sol s A) α) (b' : PathBasis (Sol t A) α)
      {x : Sol s A} {y : Sol t A} (f : Arrow x y) (u) :
    label b' y (f.act B u) = mat a n m b b' f * label b x u

include b in
lemma exists_frameTag : ∃ B, Nonempty (FrameTag a α n m B) := by
  let r := MulAction.toPermHom (GroupMat α n m) (GroupMat α n m)
  obtain ⟨B, e, h⟩ := labels a n m (Embedding.refl _) r
    (by intro _ _ _ _ _ _ _ _; exact ⟨_, rfl⟩) b
  exact ⟨B, ⟨e, @h⟩⟩

structure PathTag (a : Sol (RingHom.id k) A)
    (α : Type) [Finite α] [DecidableEq α] (n m : ℕ) [NeZero m] (B : FinEt k A) where
  label {s} (c : PathBasis (Sol s A) α) (x : Sol s A) : B.Fiber x ≃ magnusImage (ZMod m) α n
  rule {s t} (b : PathBasis (Sol s A) α) (b' : PathBasis (Sol t A) α)
      {x : Sol s A} {y : Sol t A} (f : Arrow x y) (u) :
    (label b' y (f.act B u)).val.coeff = (mat a n m b b' f).val *ᵥ (label b x u).val.coeff

include b in
lemma exists_pathTag : ∃ B, Nonempty (PathTag a α n m B) := by
  let r := MulAction.toPermHom (GroupMat α n m) (Word α n → ZMod m)
  let i : magnusImage (ZMod m) α n ↪ (Word α n → ZMod m) :=
    ⟨fun j => j.val.coeff, fun _ _ h => Subtype.ext (coeff_injective h)⟩
  have st : Stable a n m i r := by
    intro s t d d' x y f j
    obtain ⟨p, rfl⟩ := d.proLabel_surjective (x:=a.extend s) (y:=x) j
    have c := a.conj_extend f.conj.base
    refine ⟨d'.proLabel _ _ ((ProPath.gal _ c f.conj p).trans f.p), ?_⟩
    change (d'.proBetti (ZMod m) n _).coeff = (mat a n m d d' f).val *ᵥ (d.proBetti _ _ p).coeff
    rw [d'.proBetti_trans, mat, Units.val_mul, ← mulVec_mulVec,
      d.mod_galMatrix_proBetti n d' m (ProPath.galRel _ c f.conj p), labelGL_val, leftMatrix_mulVec]
    rfl
  obtain ⟨B, e, h⟩ := labels a n m i r st b
  exact ⟨B, ⟨e, @h⟩⟩

omit [NumberField k] [ConnectedSpace (PrimeSpectrum A)] [CurveComponents]

-- In particular recover both requested transport rules separately.

namespace PathTag

variable {a n m} {B : FinEt k A}
    (T : PathTag a α n m B)

lemma tr {z : Sol ι A} (p : ProPath x z) (u) :
    T.label b z (B.tr p u) = b.proLabel (ZMod m) n p * T.label b x u := by
  have h := T.rule b b ⟨1, x, .one _, p⟩ u
  simp only [mat, PathBasis.galMatrix_one, map_one, mul_one, labelGL_val, leftMatrix_mulVec] at h
  exact Subtype.ext (coeff_injective h)

omit [SmoothCurve k A] [ProGalois] in
lemma conj {σ : Gal(ℂ/ℚ)} {u : B.Fiber x} {v : B.Fiber y} (c : Sol.Conj σ u v) :
    (T.label b' y v).val.coeff =
      (GeneralLinearGroup.map (ZHat.mod m)
        (b.galMatrix n b' (a.extend ι) x (a.extend ι') y σ)).val *ᵥ
          (T.label b x u).val.coeff := by
  have h := T.rule b b' ⟨σ, y, c.base, .refl y⟩ u
  simp only [Arrow.act, Equiv.trans_apply, B.tr_refl, Equiv.refl_apply,
    mat, b'.proLabel_refl, map_one, one_mul] at h
  rwa [c.conj_eq] at h

end PathTag

namespace FrameTag

variable {a n m} {B : FinEt k A}
    (T : FrameTag a α n m B)

def tag (u : Sol ι B) : GroupMat α n m :=
  T.label b (B.proj ι u) (B.fiberEquiv _ ⟨u, rfl⟩)

omit [SmoothCurve k A] [ProGalois] in
lemma bijective : Bijective fun u => (B.proj ι u, T.tag b u) := by
  have aux (x) (u) (h : B.proj ι u = x) :
      T.tag b u = T.label b x (B.fiberEquiv _ ⟨u, h⟩) := by
    subst x
    rfl
  constructor
  · intro u v h
    have hu : B.proj ι u = B.proj ι v := congrArg Prod.fst h
    have k : T.tag b u = T.tag b v := congrArg Prod.snd h
    rw [aux _ u hu, aux _ v rfl] at k
    exact congrArg Subtype.val ((B.fiberEquiv _).injective ((T.label b _).injective k))
  · rintro ⟨x, g⟩
    obtain ⟨u, rfl⟩ := (T.label b x).surjective g
    obtain ⟨⟨w, h⟩, rfl⟩ := (B.fiberEquiv _).surjective u
    exact ⟨w, Prod.ext h (aux _ _ h)⟩

lemma tag_tr {u v : Sol ι B} (p : ProPath u v) :
    T.tag b v = labelGL (b.proLabel (ZMod m) n (p.map (B.proj ι))) * T.tag b u := by
  have h := T.rule b b ⟨1, _, .one _, p.map (B.proj ι)⟩ (B.fiberEquiv _ ⟨u, rfl⟩)
  simp only [mat, b.galMatrix_one, map_one, mul_one] at h
  have e : (Arrow.mk 1 _ (.one (B.proj ι u)) (p.map (B.proj ι))).act B
      (B.fiberEquiv _ ⟨u, rfl⟩) = B.fiberEquiv _ ⟨v, rfl⟩ :=
    (B.tr_eq_iff _ (B.fiberEquiv _ ⟨u, rfl⟩) _).mpr ⟨p, rfl⟩
  rw [e] at h
  exact h

omit [SmoothCurve k A] [ProGalois] in
lemma tag_conj {σ : Gal(ℂ/ℚ)} {u : Sol ι B} {v : Sol ι' B}
    (c : Sol.Conj σ u v) :
    T.tag b' v = GeneralLinearGroup.map (ZHat.mod m)
      (b.galMatrix n b' (a.extend ι) (B.proj ι u) (a.extend ι') (B.proj ι' v) σ) * T.tag b u := by
  have c' : Sol.Conj σ (B.fiberEquiv _ ⟨u, rfl⟩) (B.fiberEquiv _ ⟨v, rfl⟩) := c
  have h := T.rule b b' ⟨_, _, c'.base, .refl _⟩ (B.fiberEquiv _ ⟨u, rfl⟩)
  simp only [Arrow.act, Equiv.trans_apply, B.tr_refl, Equiv.refl_apply,
    mat, b'.proLabel_refl, map_one, one_mul] at h
  rw [c'.conj_eq] at h
  exact h

end FrameTag

end OAI.NumberTheory.Transcendence.Curves.FiniteLabels
end
end

end

/-!
# Arithmetic splitting bounds for finite sheets

The arithmetic action on one fiber suffices to produce a splitting cover.
For frames its order is bounded by a wreath product; for path vectors by
the order of a general linear group.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.FiniteLabels

open ArithmeticBridge Function Series

variable {k : Type} [Field k] {ι : k →+* ℂ} {L : Line k}

def coverOf (B : FinEt k L.R) : Cover L := by
  letI := Algebra.compHom B (algebraMap (Polynomial k) L.R)
  exact { carrier := B, towerPoly := .of_algebraMap_eq fun _ => rfl }

section Split

variable (x : Sol ι L.R)

abbrev F (E : Cover L) := E.asFinEt.Fiber x

local instance finiteF (E : Cover L) : Finite (F x E) :=
  Finite.of_equiv _ (E.fiberOfSol x).symm

abbrev action (E : Cover L) : Γ x →* Equiv.Perm (F x E) :=
  perm x E.asFinEt

lemma splits (E T : Cover L) (f : F x T → Equiv.Perm (F x E))
    (h : ∀ γ u i, action x E γ (f u i) = f (action x T γ u) i) :
    E.SplitBy T := by
  let := Fintype.ofFinite (F x E)
  choose g hg using fun i =>
    full x T.asFinEt E.asFinEt (fun u => f u i) (fun γ u => h γ u i)
  apply Cover.SplitBy.of_fiber g _ (L.eval_isUnit x).ne_zero
  · intro t
    obtain ⟨u, rfl⟩ := (T.fiberOfSol x).surjective t
    intro i j e
    have : u.comp (g i) = u.comp (g j) := (E.fiberOfSol x).injective e
    rw [hg, hg] at this
    exact (f u).injective this
  · rw [← Nat.card_eq_fintype_card]
    exact E.card_asFinEt_fiber x

lemma regular {G : Type} [Group G] (T : Cover L) (e : F x T ≃ G)
    (h : ∀ γ, ∃ g : G, ∀ u, e (action x T γ u) = g * e u) :
    T.Regular := by
  constructor
  · refine splits x T T (fun u => e.trans ((Equiv.mulLeft (e u)).trans e.symm)) ?_
    intro γ u i
    obtain ⟨g, hg⟩ := h γ
    apply e.injective
    simp [hg]
  · have : Nonempty (F x T) := ⟨e.symm 1⟩
    exact (T.card_asFinEt_fiber x).symm.trans_ne (Nat.card_pos (α:=F x T)).ne'

lemma closure_exists (E : Cover L) :
    ∃ T : Cover L, T.Regular ∧ E.SplitBy T ∧ T.deg = Nat.card (action x E).range := by
  let G := (action x E).range
  let π := (action x E).rangeRestrict
  have lc : IsLocallyConstant π := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro γ
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
      (lc_perm x E.asFinEt) γ] with δ h
    exact Subtype.ext h
  let r := MulAction.toPermHom G G
  obtain ⟨B, e, h⟩ := realize x (r.comp π) (lc.comp r)
  let T := coverOf B
  change F x T ≃ G at e
  change ∀ γ u, e (action x T γ u) = π γ * e u at h
  refine ⟨T, regular x T e (fun γ => ⟨_, h γ⟩), splits x E T (fun u => (e u).val) ?_,
    (T.card_asFinEt_fiber x).symm.trans (Nat.card_congr e)⟩
  intro γ u i
  rw [h]
  rfl

end Split

attribute [local instance] finiteF

section Wreath

variable (x : Sol ι L.R)

/-- A compatible right action transitive on each block yields the
wreath-product bound. -/
lemma wreath {G : Type} [Group G] [Finite G]
    (A E : Cover L) (π : A →ₐ[L.R] E) (tag : E.Pt ι → G)
    (bij : Bijective fun u => (Cover.pull π u, tag u))
    (act : ∀ g, ∃ φ : E →ₐ[L.R] E, ∀ u : E.Pt ι,
      Cover.pull π (Cover.pull φ u) = Cover.pull π u ∧ tag (Cover.pull φ u) = tag u * g) :
    Nat.card (action x E).range ≤ A.deg.factorial * Nat.card G ^ A.deg := by
  let p : F x E → F x A := fun u => u.comp π
  let t : F x E → G := fun u => tag (E.asFinEt.point u)
  have pt (T : Cover L) : Injective (T.asFinEt.point (x:=x)) := by
    intro u v e
    exact (T.asFinEt.fiberEquiv x).symm.injective (Subtype.ext e)
  have ext (u v : F x E) (h : p u = p v) (k : t u = t v) : u = v := by
    have eq : E.asFinEt.point u = E.asFinEt.point v :=
      bij.1 (Prod.ext (congrArg A.asFinEt.point h) k)
    exact pt _ eq
  have h₀ (i : F x A) : ∃ u, p u = i ∧ t u = 1 := by
    obtain ⟨w, hw⟩ := bij.2 (A.asFinEt.point i, 1)
    have e : Cover.pull π w = A.asFinEt.point i := congrArg Prod.fst hw
    refine ⟨⟨w.toRingHom, fun b => ?_⟩, pt _ e, congrArg Prod.snd hw⟩
    rw [← π.commutes]
    exact (DFunLike.congr_fun e _).trans (i.commutes b)
  choose u₀ pu tu using h₀
  choose γ hy using fun g : (action x E).range => g.property
  let r g := (action x A (γ g), fun i => t (g.val (u₀ i)))
  have inj : Injective r := by
    intro g h e
    have rr (i) : g.val (u₀ i) = h.val (u₀ i) := by
      refine ext _ _ ?_ (congrFun (congrArg Prod.snd e) i)
      rw [← hy, ← hy]
      change ((et x).act E.asFinEt _ _).comp π = ((et x).act E.asFinEt _ _).comp π
      rw [← (et x).natural (D:=A.asFinEt), ← (et x).natural (D:=A.asFinEt)]
      exact DFunLike.congr_fun (congrArg Prod.fst e) _
    apply Subtype.ext
    refine Equiv.ext fun v => ?_
    obtain ⟨φ, hφ⟩ := act (t v)
    let w := u₀ (p v)
    have hw : w.comp φ = v := by
      have f := hφ (E.asFinEt.point w)
      have wt : t w = 1 := tu _
      exact ext _ _ ((pt A (a₁:=p (w.comp φ)) (a₂:=p w) f.1).trans (pu _))
        (f.2.trans (show t w * t v = t v by rw [wt, one_mul]))
    rw [← hw, ← hy, ← hy]
    change (et x).act E.asFinEt _ _ = (et x).act E.asFinEt _ _
    rw [(et x).natural (B:=E.asFinEt), (et x).natural (B:=E.asFinEt)]
    change (action x E _ w).comp φ = (action x E _ w).comp φ
    rw [hy, hy, rr]
  have perm : Nat.card (Equiv.Perm (F x A)) = (Nat.card (F x A)).factorial := by
    classical
    let := Fintype.ofFinite (F x A)
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.card_eq_fintype_card]
  simpa [perm, Nat.card_prod, Nat.card_fun, A.card_asFinEt_fiber x] using
    Nat.card_le_card_of_injective r inj

end Wreath

variable {α : Type} [Finite α] [DecidableEq α] {n m : ℕ} [NeZero m]

lemma card_mat : Nat.card (GroupMat α n m) ≤ m ^ (Nat.card (Word α n) ^ 2) := by
  have h := Nat.card_le_card_of_injective (Units.val : GroupMat α n m → _)
    (fun _ _ => Units.ext)
  change _ ≤ Nat.card (Word α n → Word α n → ZMod m) at h
  simpa [Nat.card_fun, ← pow_mul, pow_two] using h

variable [NumberField k] [CurveComponents]

lemma PathTag.split {a : Sol (RingHom.id k) L.R} {B : FinEt k L.R}
    (s : PathTag a α n m B) (b : PathBasis (Sol ι L.R) α) :
    ∃ T : Cover L, T.Regular ∧ (coverOf B).SplitBy T ∧
      T.deg ≤ m ^ (Nat.card (Word α n) ^ 2) := by
  let x := a.extend ι
  obtain ⟨T, h, r, d⟩ := closure_exists x (coverOf B)
  refine ⟨T, h, r, d.trans_le (le_trans ?_ card_mat)⟩
  change Nat.card (perm x B).range ≤ _
  choose γ hy using fun g : (perm x B).range => g.property
  choose p hp using fun g => exists_match a (γ g)
  refine Nat.card_le_card_of_injective (fun g => mat a n m b b (loop (p g))) ?_
  intro g h e
  refine Subtype.ext (Equiv.ext fun u => (s.label b x).injective
    (Subtype.ext (coeff_injective ?_)))
  rw [← hy, ← hy, ← hp g B, ← hp h B]
  beta_reduce at e
  exact (s.rule b b (loop (p g)) u).trans (by rw [e]; exact (s.rule b b (loop (p h)) u).symm)

namespace FrameTag

variable {A : Type} [CommRing A] [Algebra k A] [SmoothCurve k A]
    [ConnectedSpace (PrimeSpectrum A)] {a : Sol (RingHom.id k) A}
    {B : FinEt k A}

lemma shift (s : FrameTag a α n m B) (b : PathBasis (Sol ι A) α)
    (g : GroupMat α n m) :
    ∃ φ : B →ₐ[A] B, ∀ y u, s.label b y (u.comp φ) = s.label b y u * g := by
  let x := a.extend ι
  let l := s.label b x
  let f := fun u => l.symm (l u * g)
  have hf u : s.label b x (f u) = l u * g := l.apply_symm_apply _
  obtain ⟨φ, hφ⟩ := full x B B f (by
    intro γ u
    obtain ⟨p, hp⟩ := exists_match a γ
    rw [← hp B]
    change (loop p).act B (f u) = f ((loop p).act B u)
    apply (s.label b x).injective
    rw [s.rule, hf, hf]
    unfold l
    rw [s.rule, mul_assoc])
  refine ⟨φ, fun y u => ?_⟩
  let p : ProPath x y := .of (b.refPath _ _)
  let q : Arrow x y := ⟨1, x, .one x, p⟩
  obtain ⟨u, rfl⟩ := (B.tr p).surjective u
  rw [← FinEt.tr_comp]
  change s.label b y (q.act B (u.comp φ)) = s.label b y (q.act B u) * g
  rw [s.rule, s.rule, hφ, hf, ← mul_assoc]

end FrameTag

omit [Finite α] [DecidableEq α] [NumberField k] [CurveComponents] in
private lemma connected_spectrum (A : Cover L) (b : PathBasis (A.Pt ι) α)
    (x : A.Pt ι) : ConnectedSpace (PrimeSpectrum A) := by
  refine { toNonempty := PrimeSpectrum.nonempty_iff_nontrivial.mpr
             x.toRingHom.domain_nontrivial
           toPreconnectedSpace := preconnectedSpace_iff_clopen.mpr (fun S hS => ?_) }
  obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.mp hS
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (he.map x) with h|h
  · have : e = 0 := A.pt_ext ι fun y => by rw [idempotent_eq_of_joined (b.joined y x) e he, h, map_zero]
    simp [this]
  · have : e = 1 := A.pt_ext ι fun y => by rw [idempotent_eq_of_joined (b.joined y x) e he, h, map_one]
    simp [this]

variable [ProGalois]

lemma frameSheet (A : Cover L) (b : PathBasis (A.Pt ι) α)
    (a : Sol (RingHom.id k) A) :
    Nonempty (A.FrameSheet a α n m) := by
  have := connected_spectrum A b (a.extend ι)
  obtain ⟨B, ⟨s⟩⟩ := exists_frameTag a n m b
  let := Algebra.compHom B (algebraMap L.R A)
  let : IsScalarTower L.R A B := .of_algebraMap_eq fun _ => rfl
  let : IsScalarTower k L.R B := .of_algebraMap_eq fun x =>
    (IsScalarTower.algebraMap_apply k A B x).trans (by
      rw [IsScalarTower.algebraMap_apply k L.R A x]; rfl)
  let D : FinEt k L.R := {
    carrier := B
    etale := .comp _ A _
    finite := .trans A _
  }
  let E := coverOf D
  let π : A →ₐ[L.R] E := IsScalarTower.toAlgHom L.R A B
  refine ⟨{
    E := E
    proj := π
    tag c := s.tag c
    bijective c := s.bijective c
    tag_tr c := fun p => s.tag_tr c p
    tag_conj c d := fun h => s.tag_conj c d h
    split := ?_
  }⟩
  let x := A.res (a.extend ι)
  obtain ⟨T, r, h, d⟩ := closure_exists x E
  refine ⟨T, r, h, d.trans_le ((wreath x A E π (s.tag b) (s.bijective b) ?_).trans ?_)⟩
  · intro g
    obtain ⟨φ, hφ⟩ := s.shift b g
    refine ⟨(φ.restrictScalars L.R : B →ₐ[L.R] B), fun u => ?_⟩
    let u : Sol ι B := u
    let v := u.comp (φ.restrictScalars k)
    have e : B.proj ι v = B.proj ι u := Sol.ext fun a => congrArg _ (φ.commutes a)
    refine ⟨e, ?_⟩
    have aux (y) (hy : B.proj ι v = y) :
        s.tag b v = s.label b y (B.fiberEquiv _ ⟨v, hy⟩) := by
      subst y
      rfl
    exact (aux _ e).trans (hφ _ (B.fiberEquiv _ ⟨u, rfl⟩))
  · rw [pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left card_mat _)

namespace PathTag

variable {a : Sol (RingHom.id k) L.R} {B : FinEt k L.R}
    (s : PathTag a α n m B)

include s

omit [NumberField k] in
lemma regular_at {K : Type} [Field K] [IsAlgClosed K]
    (σ : k →+* K) (τ : K →+* ℂ)
    (b : PathBasis (Sol (τ.comp σ) L.R) α) :
    ((coverOf B).map σ).Regular := by
  let M := L.map σ
  let E : Cover M := (coverOf B).map σ
  let d := (coverOf B).change σ
  let φ := d.line.hom
  let f : C(Sol τ M.R, Sol (τ.comp σ) L.R) :=
    ⟨d.line.isChange.sol τ, (Sol.continuous_iff _).mpr (fun t => Sol.continuous_apply (φ t))⟩
  let x : Sol τ M.R := (d.line.isChange.sol τ).symm (a.extend _)
  let e : F x E ≃ B.Fiber (f x) := d.isChangeR.sol x.toRingHom
  refine regular x E (e.trans (s.label b (f x))) ?_
  intro γ
  obtain ⟨p, h⟩ := perm_as_tr x γ
  refine ⟨b.proLabel (ZMod m) n (p.map f), fun u => ?_⟩
  rw [action, h E.asFinEt, Equiv.trans_apply, Equiv.trans_apply, ← s.tr]
  exact congrArg _ (Sol.ext fun z => (E.asFinEt.tr_natural B f φ (fun _ _ => rfl)
    d.toRingHom d.map_L p u (e u) (fun _ => rfl) z).symm)

omit [NumberField k] in
lemma regular_all (b : PathBasis (Sol ι L.R) α)
    {K : Type} [Field K] [IsAlgClosed K] (σ : k →+* K) :
    ((coverOf B).map σ).Regular := by
  let σ₀ := algebraMap k (AlgebraicClosure k)
  have r : ((coverOf B).map σ₀).Regular := by
    let := ι.toAlgebra
    let τ : AlgebraicClosure k →ₐ[k] ℂ := IsAlgClosed.lift
    exact s.regular_at σ₀ τ.toRingHom
      ((show ι = τ.toRingHom.comp σ₀ from RingHom.ext (fun z => (τ.commutes z).symm)) ▸ b)
  let := σ.toAlgebra
  let τ : AlgebraicClosure k →ₐ[k] K := IsAlgClosed.lift
  have c : σ = τ.toRingHom.comp σ₀ := RingHom.ext (fun z => (τ.commutes z).symm)
  let d : Line.Change τ.toRingHom (L.map σ₀) (L.map σ) := by
    rw [c, ← L.map_map]
    exact Line.change ..
  let f := ((coverOf B).map σ₀).changeTo d
  let g := (f.comp ((coverOf B).change σ₀)).ofEq c.symm
  exact (r.change f).change (.ofEquiv (g.compare ((coverOf B).change σ)))

end PathTag

lemma pathSheet (b : PathBasis (Sol ι L.R) α) (a : Sol (RingHom.id k) L.R) :
    Nonempty (L.PathSheet a α n m) := by
  obtain ⟨B, ⟨s⟩⟩ := exists_pathTag a n m b
  exact ⟨{
    E := coverOf B
    label c := s.label c
    label_tr c := fun p u => s.tr c p u
    label_conj c d := fun h => s.conj c d h
    regular σ := s.regular_all b σ
    split := s.split b
  }⟩

end OAI.NumberTheory.Transcendence.Curves.FiniteLabels

namespace OAI.NumberTheory.Transcendence.Curves

theorem Cover.FrameSheets.assemblyStep [CurveComponents] [ProGalois] :
    Cover.FrameSheets where
  nonempty b a _ _ := FiniteLabels.frameSheet _ b a

theorem Line.PathSheets.assemblyStep [CurveComponents] [ProGalois] :
    Line.PathSheets where
  nonempty b a _ _ := FiniteLabels.pathSheet b a

end OAI.NumberTheory.Transcendence.Curves
