module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Line

/-!
# Twisting sheaves of modules

Regularity in twists, iterated twists, twist functor on morphisms,
and maps out of a line bundle.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
variable {x : X} {U : Set X} {L K : LineBundle R} {M : ModSh R} {N : ModSh R}

namespace ModSh

/-- Regularity of a section in a twist. These abbreviations specify that
the type of raw sections is independent of the line bundle, so one can
easily rewrite in the latter (e.g. `pow_add`). -/
abbrev TwRegAt (M : ModSh R) (L : LineBundle R) (x : X) (s : M.Raw) : Prop :=
  (M.twist L).RegAt x s

abbrev TwRegOn (M : ModSh R) (L : LineBundle R) (U : Set X) (s : M.Raw) : Prop :=
  (M.twist L).RegOn U s

end ModSh

namespace LineBundle

variable {s : R.Raw} {u : R.Rawˣ} {m : M.Raw}

theorem RegOn.twist_iff (h : L.RegOn U u) :
    (M.twist L).RegOn U m ↔ M.RegOn U ((u⁻¹).val • m) :=
  ⟨fun hm _ hx => (h hx).twist_iff.mp (hm hx),
   fun hm _ hx => (h hx).twist_iff.mpr (hm hx)⟩

theorem RegAt.tw_iff (h : L.RegAt x u) :
    M.TwRegAt L x m ↔ M.RegAt x ((u⁻¹).val • m) := h.twist_iff

theorem RegOn.tw_iff (h : L.RegOn U u) :
    M.TwRegOn L U m ↔ M.RegOn U ((u⁻¹).val • m) := h.twist_iff

theorem RegAt.smul_twist (hs : L.RegAt x s) (hm : M.RegAt x m) :
    M.TwRegAt L x (s • m) := by
  obtain ⟨_, hu⟩ := L.exists_frame x
  rw [hu.tw_iff, ← mul_smul]
  exact (hu.frame_iff.mp hs).smul hm

theorem RegOn.smul_twist (hs : L.RegOn U s) (hm : M.RegOn U m) :
    M.TwRegOn L U (s • m) :=
  fun _ hx => (hs hx).smul_twist (hm hx)

end LineBundle

namespace ModSh

variable {m : M.Raw}

theorem twist_one_regAt :
    (M.twist 1).RegAt x m ↔ M.RegAt x m := by
  have : (1 : LineBundle R).RegAt x ↑(1 : R.Rawˣ) := R.regAt_one x
  rw [this.twist_iff, inv_one, Units.val_one, one_smul]

theorem twist_one_regOn :
    (M.twist 1).RegOn U m ↔ M.RegOn U m :=
  ⟨fun h _ hx => twist_one_regAt.mp (h hx), fun h _ hx => twist_one_regAt.mpr (h hx)⟩

@[simp] theorem twRegAt_one : M.TwRegAt 1 x m ↔ M.RegAt x m := twist_one_regAt
@[simp] theorem twRegOn_one : M.TwRegOn 1 U m ↔ M.RegOn U m := twist_one_regOn

theorem twist_twist_regAt :
    ((M.twist K).twist L).RegAt x m ↔ M.TwRegAt (L * K) x m := by
  obtain ⟨u, hu⟩ := L.exists_frame x
  obtain ⟨v, hv⟩ := K.exists_frame x
  have h : (L * K).RegAt x ↑(u * v) := hu.mul hv
  rw [hu.twist_iff, hv.twist_iff, h.tw_iff, mul_inv_rev, Units.val_mul, mul_smul]

theorem twist_twist_regOn :
    ((M.twist K).twist L).RegOn U m ↔ M.TwRegOn (L * K) U m :=
  ⟨fun h _ hx => twist_twist_regAt.mp (h hx), fun h _ hx => twist_twist_regAt.mpr (h hx)⟩

theorem TwRegAt.smul {s : R.Raw} (h : M.TwRegAt K x m) (hs : L.RegAt x s) :
    M.TwRegAt (L * K) x (s • m) :=
  twist_twist_regAt.mp (hs.smul_twist h)

theorem TwRegOn.smul {s : R.Raw} (h : M.TwRegOn K U m) (hs : L.RegOn U s) :
    M.TwRegOn (L * K) U (s • m) :=
  twist_twist_regOn.mp (hs.smul_twist h)

/-! ## Morphisms of twists -/

/-- A homomorphism `L → M` corresponds to a section of `L⁻¹ ⊗ M`. -/
theorem homRegOn_of_line_iff {m : M.Raw} :
    L.toMod.HomRegOn M U
      (fun x => (LinearMap.id : R x →ₗ[R x] R x).smulRight (m x)) ↔ M.TwRegOn L⁻¹ U m := by
  constructor
  · intro h y hy
    obtain ⟨u, hu⟩ := L.exists_frame y
    change M.TwRegAt L⁻¹ y m
    rw [hu.inv.tw_iff, inv_inv]
    exact h hy hu
  · intro h y hy s hs
    change R.Raw at s
    change M.RegAt y (s • m)
    have : M.TwRegAt L⁻¹ y m := h hy
    simpa only [mul_inv_cancel, twRegAt_one] using this.smul (L := L) hs

def lineCoeff (f : L.toMod.Hom M) : M.Raw :=
  fun x => f x (1 : R x)

theorem lineCoeff_apply (f : L.toMod.Hom M) (x : X) (a : R x) :
    a • lineCoeff f x = f x a :=
  (map_smul (f x) a (1 : R x)).symm.trans (congrArg (f x) (mul_one a))

theorem twRegOn_lineCoeff (f : L.toMod.Hom M) :
    M.TwRegOn L⁻¹ U (lineCoeff f) := by
  apply homRegOn_of_line_iff.mp
  exact (f.homRegOn U).congr (fun _ _ => Filter.Eventually.of_forall
    fun _ => LinearMap.ext fun _ => (lineCoeff_apply ..).symm)

def smulMap (M : ModSh R) (s : R.Raw) (h : L.Reg s) :
    M.Hom (M.twist L) where
  stalk x := s x • (LinearMap.id : M x →ₗ[R x] M x)
  good := Sheets.map_of_regAt fun y _ => (h y).smul_twist

def smulEquiv (M : ModSh R) (u : R.Rawˣ) (h : L.Reg u) :
    M.Equiv (M.twist L) :=
  .ofBijective (M.smulMap u h) (fun x => (LineBundle.isUnit_apply u x).smul_bijective)

end ModSh

namespace LineBundle

def equivOfPrincipal (u : R.Rawˣ) (e : principal R u * L = K) :
    L.toMod.Equiv K.toMod :=
  e ▸ L.toMod.smulEquiv u (reg_principal R u)

theorem equivOfPrincipal_apply (u : R.Rawˣ) (e : principal R u * L = K)
    (x : X) (a : R x) :
    equivOfPrincipal u e x a = u.val x * a := by
  subst K; rfl

theorem exists_unit_of_equiv (e : L.toMod.Equiv K.toMod) :
    ∃ u, principal R u * L = K ∧ ∀ x (a : R x), e x a = u.val x * a := by
  let s : R.Raw := ModSh.lineCoeff e.toHom
  have h : (L⁻¹ * K).Reg s :=
    fun x => ModSh.twRegOn_lineCoeff e.toHom (Set.mem_univ x)
  have he (x : X) (a : R x) : e x a = s x * a := by
    rw [mul_comm]
    exact (ModSh.lineCoeff_apply e.toHom x a).symm
  have hu : IsUnit s := Pi.isUnit_iff.mpr fun x => by
    obtain ⟨a, ha⟩ := (e x).surjective (1 : R x)
    exact isUnit_iff_exists_inv.mpr ⟨a, (he x a).symm.trans ha⟩
  refine ⟨hu.unit, principal_mul_eq_iff.mpr ?_, he⟩
  rw [div_eq_mul_inv, mul_comm]
  exact h

theorem isomorphic_iff_equiv :
    L.Isomorphic K ↔ Nonempty (L.toMod.Equiv K.toMod) :=
  ⟨fun ⟨u, h⟩ => ⟨equivOfPrincipal u h⟩,
    fun ⟨e⟩ => let ⟨u, h, _⟩ := exists_unit_of_equiv e; ⟨u, h⟩⟩

end LineBundle

end OAI.NumberTheory.Transcendence
