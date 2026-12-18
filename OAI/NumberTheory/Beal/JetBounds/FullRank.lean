module

public import OAI.NumberTheory.Beal.JetBounds.Frame
public import OAI.NumberTheory.Beal.Asymptotic
public import OAI.NumberTheory.Beal.Cone.Sector
public import OAI.NumberTheory.Beal.ProbeCalculus.Definitions
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws
public import OAI.NumberTheory.Beal.ProbeCalculus.Series
public import OAI.NumberTheory.Transcendence.Tensor.Price
public import OAI.NumberTheory.Beal.JetBounds.Strip
public import OAI.NumberTheory.Beal.Band
public import OAI.NumberTheory.Beal.Cone.Environment
public import OAI.NumberTheory.Beal.Jets.Prism
public import OAI.NumberTheory.Beal.Profile.Band
public import OAI.NumberTheory.Beal.Residue
public import OAI.NumberTheory.Beal.NeutralSubstitution.Denominators

section
-- merged from OAI.NumberTheory.Beal.JetBounds.Coefficients

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal
open ProbeCalculus Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X : ι → Type} [∀ i, CommRing (X i)] [∀ i, Finite (X i)]
variable {P Q : BProbe L I X}
variable {κ : Type*} {s : Finset κ}

namespace ProbeCalculus.BProbe

/-- Closed under pull by arbitrary sequences of scalars. -/
def Stable (P : BProbe L I X) : Prop :=
  ∀ c : ∀ i, X i, P.pull (fun i => .mulLeft (c i)) ≤ P

theorem Stable.sup (h : P.Stable) (h' : Q.Stable) : (P ⊔ Q).Stable :=
  fun c => (pull_sup ..).trans_le (sup_le_sup (h c) (h' c))

theorem stable_finset_sup {p : κ → BProbe L I X} (h : ∀ i ∈ s, (p i).Stable) :
    (s.sup p).Stable :=
  fun c => (pull_finset_sup ..).trans_le (Finset.sup_mono_fun fun i hi => h i hi c)

theorem Stable.pull {Y : ι → Type} [∀ i, CommRing (Y i)] [∀ i, Finite (Y i)]
    (h : P.Stable) (f : ∀ i, Y i →+* X i) :
    (P.pull (fun i => (f i).toAddMonoidHom)).Stable := by
  intro c
  refine le_trans ?_ (pull_mono _ (h fun i => f i (c i)))
  rw [pull_pull, pull_pull]
  exact (pull_congr _ (Eventually.of_forall fun i x => map_mul (f i) _ _)).le

theorem Stable.pull_mul (h : P.Stable) (c : ∀ i, X i) :
    (P.pull (fun i => .mulLeft (c i))).Stable := by
  intro d
  refine le_trans ?_ (pull_mono _ (h d))
  rw [pull_pull, pull_pull]
  exact (pull_congr _ (Eventually.of_forall fun _ _ => mul_left_comm ..)).le

end ProbeCalculus.BProbe

namespace Jets.Coeff
open ProbeCalculus.BProbe

variable {R : Type} [CommRing R] (C : Coeff u R X)
variable {a b : R}

omit [∀ i, Finite (X i)] in
theorem zero : ∀ᶠ i in u, C.rep 0 i = 0 := by
  simpa using C.add 0 0

omit [∀ i, Finite (X i)] in
theorem act_apply (a : R) (i : ι) (x : X i) : C.act a i x = C.rep a i * x := rfl

/-- Pull by a coefficient. -/
def star (a : R) (P : BProbe L I X) : BProbe L I X := P.pull (C.act a)

theorem star_mono (a : R) (h : P ≤ Q) : C.star a P ≤ C.star a Q :=
  pull_mono _ h

theorem star_le (h : P.Stable) (a : R) : C.star a P ≤ P :=
  h _

theorem stable_star (h : P.Stable) (a : R) : (C.star a P).Stable :=
  h.pull_mul _

@[simp] theorem star_bot (a : R) : C.star a (⊥ : BProbe L I X) = ⊥ :=
  pull_bot _

theorem star_sup (a : R) (P Q : BProbe L I X) :
    C.star a (P ⊔ Q) = C.star a P ⊔ C.star a Q :=
  pull_sup ..

theorem star_finset_sup (a : R) (s : Finset κ) (p : κ → BProbe L I X) :
    C.star a (s.sup p) = s.sup (fun i => C.star a (p i)) :=
  pull_finset_sup ..

theorem cool_star (a : R) (P : BProbe L I X) (t : ℝ) :
    (C.star a P).cool t = C.star a (P.cool t) :=
  cool_pull ..

@[simp] theorem star_one (P : BProbe L I X) : C.star 1 P = P := by
  refine (pull_congr P ?_).trans (pull_id P)
  filter_upwards [C.one] with i h x
  simp [act_apply, h]

theorem star_mul (a b : R) (P : BProbe L I X) :
    C.star (a*b) P = C.star b (C.star a P) := by
  unfold star
  rw [pull_pull]
  refine pull_congr _ ?_
  filter_upwards [C.mul a b] with i h x
  rw [AddMonoidHom.coe_comp, Function.comp_apply, act_apply, act_apply, act_apply,
    h, mul_assoc]

theorem star_swap (a b : R) (P : BProbe L I X) :
    C.star a (C.star b P) = C.star b (C.star a P) := by
  rw [← star_mul, mul_comm, star_mul]

theorem star_anti (h : P.Stable) (hd : a ∣ b) : C.star b P ≤ C.star a P := by
  obtain ⟨_, rfl⟩ := hd
  rw [star_mul]
  exact C.star_le (C.stable_star h _) _

theorem kill_dvd (h : C.star a P = ⊥) (hd : a ∣ b) : C.star b P = ⊥ := by
  obtain ⟨_, rfl⟩ := hd
  rw [star_mul, h, star_bot]

theorem kill_down (h : P ≤ Q) (hk : C.star a Q = ⊥) : C.star a P = ⊥ :=
  le_bot_iff.mp ((C.star_mono a h).trans_eq hk)

theorem star_zero_of (P : BProbe L I X) (h : ∀ᶠ i in u, C.rep a i = 0) : C.star a P = ⊥ := by
  refine (pull_congr _ ?_).trans (pull_zero _)
  filter_upwards [h] with i hi x
  simp [act_apply, hi]

@[simp] theorem star_zero (P : BProbe L I X) : C.star 0 P = ⊥ :=
  C.star_zero_of P C.zero

theorem star_add (a b : R) (P : BProbe L I X) :
    C.star (a+b) P ≤ C.star a P ⊔ C.star b P := by
  refine (pull_congr _ ?_).trans_le (pull_add_le ..)
  filter_upwards [C.add a b] with i h x
  simp [act_apply, h, add_mul]

theorem star_sum (s : Finset κ) (f : κ → R) (P : BProbe L I X) :
    C.star (∑ i ∈ s, f i) P ≤ s.sup (fun i => C.star (f i) P) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sup_insert]
    exact (C.star_add ..).trans (sup_le_sup le_rfl ih)

theorem kill_sum (s : Finset κ) (f : κ → R) (h : ∀ i ∈ s, C.star (f i) P = ⊥) :
    C.star (∑ i ∈ s, f i) P = ⊥ :=
  le_bot_iff.mp <| (C.star_sum ..).trans (Finset.sup_le fun i hi => (h i hi).le)

theorem star_congr (h : C.star (a-b) P = ⊥) : C.star a P = C.star b P := by
  have aux (a b : R) (h : C.star (a-b) P = ⊥) : C.star a P ≤ C.star b P := by
    simpa only [sub_add_cancel, h, bot_sup_eq] using C.star_add (a-b) b P
  exact le_antisymm (aux a b h) (aux b a (C.kill_dvd h (by rw [← neg_sub a b, dvd_neg])))

/-! ## Kernel -/

/-- Largest subprobe killed by a coefficient. -/
def ker (a : R) (P : BProbe L I X) : BProbe L I X :=
  ⟨P.raw.transfer (C.act a) (Probe.tap 0),
    (Probe.le_transfer_iff _ _ _ le_rfl).mpr ⟨P.floor, (Probe.pull_tap ..).le⟩,
    bd_of_le (Probe.transfer_le ..)⟩

theorem has_ker {W : World L} {x : W.Val X} :
    W.Has (C.ker a P).raw x ↔
      ∃ y : W.Val X, W.Has (Probe.tap 0 : Probe L I X) y ∧
        W.Has P.raw (fun i w => x i w - C.rep a i * y i w) :=
  World.has_transfer

theorem le_ker : P ≤ C.ker a Q ↔ P ≤ Q ∧ C.star a P = ⊥ := by
  rw [← le_bot_iff]
  exact Probe.le_transfer_iff _ _ _ le_rfl

theorem ker_le (a : R) (P : BProbe L I X) : C.ker a P ≤ P :=
  (C.le_ker.mp le_rfl).1

@[simp] theorem kill_ker (a : R) (P : BProbe L I X) :
    C.star a (C.ker a P) = ⊥ :=
  (C.le_ker.mp le_rfl).2

theorem ker_mono (a : R) (h : P ≤ Q) : C.ker a P ≤ C.ker a Q :=
  C.le_ker.mpr ⟨(C.ker_le ..).trans h, C.kill_ker ..⟩

theorem ker_interval (hl : C.ker a Q ≤ P) (hu : P ≤ Q) :
    C.ker a P = C.ker a Q :=
  le_antisymm (C.ker_mono a hu) (C.le_ker.mpr ⟨hl, C.kill_ker ..⟩)

theorem ker_dvd (hd : a ∣ b) (P : BProbe L I X) : C.ker a P ≤ C.ker b P :=
  C.le_ker.mpr ⟨C.ker_le .., C.kill_dvd (C.kill_ker ..) hd⟩

/-! ## Loss -/

def loss (a : R) (P : BProbe L I X) : ℝ :=
  P.cap - (C.star a P).cap

theorem cap_star (a : R) (P : BProbe L I X) : (C.star a P).cap = P.cap - C.loss a P :=
  (sub_sub_cancel ..).symm

theorem cap_ker (a : R) (P : BProbe L I X) :
    (C.ker a P).cap = C.loss a P := by
  unfold loss
  rw [← defect_bot (C.star a P)]
  apply scale_inj u I
  rw [map_sub, scale_cap, scale_cap, scale_defect]
  exact Probe.len_transfer _ _ le_rfl

theorem cap_add (a : R) (P : BProbe L I X) :
    (C.star a P).cap + (C.ker a P).cap = P.cap := by
  rw [cap_ker, loss, add_sub_cancel]

@[simp] theorem loss_one (P : BProbe L I X) : C.loss 1 P = 0 := by simp [loss]

theorem loss_of_kill (h : C.star a P = ⊥) : C.loss a P = P.cap := by simp [loss, h]

theorem loss_eq_defect (a : R) (h : P.Stable) :
    C.loss a P = P.defect (C.star a P) :=
  (defect_of_ge (C.star_le h a)).symm

theorem loss_mul_eq (a b : R) (P : BProbe L I X) :
    C.loss (a*b) P = C.loss a P + C.loss b (C.star a P) := by
  rw [loss, loss, loss, star_mul, sub_add_sub_cancel]

theorem loss_mul (h : P.Stable) (a b : R) :
    C.loss (a*b) P ≤ C.loss a P + C.loss b P := by
  rw [loss_mul_eq]
  exact add_le_add le_rfl (pull_loss_mono _ (C.star_le h _))

theorem loss_mul_of_le (h : P.Stable) (hle : C.ker b P ≤ C.star a P) :
    C.loss (a*b) P = C.loss a P + C.loss b P := by
  rw [loss_mul_eq, ← cap_ker C b, C.ker_interval hle (C.star_le h _), cap_ker]

theorem loss_pow (h : P.Stable) (a : R) (n : ℕ) :
    C.loss (a^n) P ≤ n * C.loss a P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (C.loss_mul h ..).trans (add_le_add ih le_rfl)

theorem loss_finset_sup (s : Finset κ) (p : κ → BProbe L I X)
    (h : ∀ i ∈ s, (p i).Stable) (a : R) :
    C.loss a (s.sup p) ≤ ∑ i ∈ s, C.loss a (p i) := by
  rw [C.loss_eq_defect _ (stable_finset_sup h), star_finset_sup]
  exact (defect_finset_sup ..).trans_eq
    (Finset.sum_congr rfl fun i hi => (C.loss_eq_defect _ (h i hi)).symm)

/-! ## Full rank -/

/-- A nilpotent attaining full rank (morally, with all Jordan blocks
of maximal size). -/
structure Full (x : R) (n : ℕ) (P : BProbe L I X) : Prop where
  stable : P.Stable
  nilp : C.star (x^n) P = ⊥
  rank : P.cap = n * C.loss x P

namespace Full

variable {C} {x : R} {n : ℕ} (h : C.Full x n P)
variable {i j : ℕ}
include h

theorem loss_pow_eq (hi : i ≤ n) : C.loss (x^i) P = i * C.loss x P := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  apply le_antisymm (C.loss_pow h.stable ..)
  apply le_of_add_le_add_right (a := j * C.loss x P)
  rw [← add_mul, ← Nat.cast_add, ← h.rank, ← C.loss_of_kill h.nilp, pow_add]
  exact (C.loss_mul h.stable ..).trans (add_le_add le_rfl (C.loss_pow h.stable ..))

theorem ker_pow (hi : i ≤ n) : C.ker (x^i) P = C.star (x^(n-i)) P := by
  symm
  refine eq_of_cap_le (C.le_ker.mpr ⟨C.star_le h.stable _, ?_⟩) ?_
  · rw [← star_mul, ← pow_add, Nat.sub_add_cancel hi, h.nilp]
  rw [cap_ker, cap_star, h.loss_pow_eq hi, h.loss_pow_eq (Nat.sub_le ..),
    Nat.cast_sub hi, h.rank, sub_mul, sub_sub_cancel]

/-- In the lower half the kernel is contained in the image. -/
theorem ker_le_star (hi : 2*i ≤ n) : C.ker (x^i) P ≤ C.star (x^i) P := by
  rw [h.ker_pow (by omega : i ≤ n)]
  exact C.star_anti h.stable (pow_dvd_pow _ (by omega))

theorem loss_mul_eq_of_dvd (hi : 2*i ≤ n) (hd : a*b ∣ x^i) :
    C.loss (a*b) P = C.loss a P + C.loss b P :=
  C.loss_mul_of_le h.stable <| calc
    _ ≤ C.ker (x^i) P := C.ker_dvd (dvd_of_mul_left_dvd hd) _
    _ ≤ _ := (h.ker_le_star hi).trans (C.star_anti h.stable (dvd_of_mul_right_dvd hd))

theorem loss_prod_eq_of_dvd (hi : 2*i ≤ n) (s : Finset κ) (f : κ → R)
    (hd : (∏ i ∈ s, f i) ∣ x^i) :
    C.loss (∏ i ∈ s, f i) P = ∑ i ∈ s, C.loss (f i) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hk ih =>
    rw [Finset.prod_insert hk] at hd
    rw [Finset.prod_insert hk, Finset.sum_insert hk,
      h.loss_mul_eq_of_dvd hi hd, ih (dvd_of_mul_left_dvd hd)]

/-- Formula for the kernel of a factor. -/
theorem ker_factor (hi : 2*i ≤ n) (he : b*a = x^i) :
    C.ker a P = C.star (x^(n-i)*b) P := by
  have hi' : i ≤ n := by omega
  symm
  refine eq_of_cap_le (C.le_ker.mpr ⟨C.star_le h.stable _, ?_⟩) ?_
  · rw [← star_mul, mul_assoc, he, ← pow_add, Nat.sub_add_cancel hi', h.nilp]
  rw [cap_ker, cap_star, le_sub_iff_add_le', h.rank]
  refine (add_le_add (C.loss_mul h.stable ..) le_rfl).trans ?_
  rw [add_assoc, ← h.loss_mul_eq_of_dvd hi (dvd_of_eq he), he,
    h.loss_pow_eq hi', h.loss_pow_eq (Nat.sub_le ..), Nat.cast_sub hi',
    sub_mul, sub_add_cancel]

end Full

end Jets.Coeff

end OAI.NumberTheory.Beal
end
end

end

section
-- merged from OAI.NumberTheory.Beal.JetBounds.Curved

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal
open ProbeCalculus Cone Profile Filter NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}

namespace ProbeCalculus.BProbe

variable {X Y Z : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)]

/-- Reading a bounded probe on an atomic alphabet. -/
def read (P : BProbe L I X) (g : ∀ i, Z i → X i) :
    Read L (fun i => Env.atom I (Z i)) :=
  P.raw.read g

omit [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)] in
theorem atom_typed {g : ∀ i, Z i → X i} :
    ∀ᶠ i in u, (Env.atom I (Z i)).Typed I (g i) :=
  Eventually.of_forall fun _ => Env.typed_atom

theorem sees_read {W : World L} {z : W.Val Z} {P : BProbe L I X} {g : ∀ i, Z i → X i} :
    W.Sees (P.read g) z ↔
      W.Assigns (fun i => Env.atom I (Z i)) z ∧ W.Has P.raw (fun i w => g i (z i w)) :=
  World.sees_read atom_typed

theorem cost_read_id (P : BProbe L I X) :
    (P.read (fun _ => id)).cost = scale u I P.cap := by
  simpa only [read, Probe.cost_read_id, raw_bot, defect_bot] using
    (scale_defect P ⊥).symm

theorem read_pull (P : BProbe L I Y) (f : ∀ i, X i →+ Y i) (g : ∀ i, Z i → X i) :
    (P.pull f).read g = P.read (fun i z => f i (g i z)) := by
  refine Read.ext fun W z hz => ?_
  obtain ⟨ht, ha⟩ := World.assigns_atom.mp hz
  rw [sees_read, sees_read, has_pull, World.has_tap, and_iff_right (ht.map g),
    and_iff_right (ha.map g)]

end ProbeCalculus.BProbe

namespace Jets

open ProbeCalculus.BProbe

variable {p : Nat.Primes} {b : Budget p}
variable {D : Band} {t E : ℝ} {f g k : Strip b}

namespace Curved

variable {X Y : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P : Strip b → BProbe L I X}

theorem pull (h : Curved P) (e : ∀ i, Y i →+ X i) : Curved (fun g => (P g).pull e) := by
  intro t f g k hc Z _ _ z
  change Read.Interp t (read _ z) (read _ z) (read _ z)
  rw [read_pull, read_pull, read_pull]
  exact h hc _

theorem cap_convex (h : Curved P) (hc : Strip.Chord t f g k) :
    (P k).cap ≤ (1-t) * (P f).cap + t * (P g).cap := by
  rw [← scale_le u I, map_add, ← smul_eq_mul, map_smul, ← smul_eq_mul, map_smul,
    ← cost_read_id, ← cost_read_id, ← cost_read_id]
  exact (h hc _).cost hc.1

/-- If capacity is bounded by a multiple of area and saturates on
tiny rectangles covering a period, then it saturates on any profile
supported in a period. -/
theorem saturation (h : Curved P) (c : ℝ) (hE : 0 < E)
    (upper : ∀ g, (P g).cap ≤ c * g.area)
    (lower : ∀ (g : Strip b) {D t}, Period p D → g.Flat D t → g.Low E →
      c * g.area ≤ (P g).cap)
    (hs : g.Simple) : (P g).cap = c * g.area := by
  obtain ⟨D, hd, ho⟩ := hs
  obtain ⟨f, k, t, _, _, ht, hc, hf, hl⟩ := Strip.reflect ho hE
  apply (upper g).antisymm
  by_contra! hlt
  refine lt_irrefl (c * k.area) <| calc
    _ ≤ (P k).cap := lower _ hd hf hl
    _ ≤ _ := h.cap_convex hc
    _ < (1-t) * (c * f.area) + t * (c * g.area) :=
      add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left (upper _) (sub_nonneg.mpr hc.1.2))
        (mul_lt_mul_of_pos_left hlt ht)
    _ = _ := by rw [hc.area]; ring

end Curved

variable {K : Type} [Field K] [NumberField K]
variable {P : Prism p K} (T : Frame L P b)

theorem cap_tap_prime (K : Type) [Field K] [NumberField K] (p : Nat.Primes)
    (m : ℕ) (ht : 0 ≤ t) :
    (tap t : BProbe L I (fun _ => ModO K (p.val ^ m))).cap =
      m * (Module.finrank ℚ K * (Real.log p.val * t)) := by
  rw [cap_tap ht, ModO.card, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
  ring

namespace Frame

variable (I)

theorem stable_F (g : Strip b) : (T.F I g).Stable := T.stable I g

@[simp] theorem F_bot : T.F I ⊥ = ⊥ := by rw [← cap_eq_zero]; simp [cap_F]

theorem F_sup (f g : Strip b) : T.F I (f ⊔ g) = T.F I f ⊔ T.F I g :=
  T.sup_F I (fun _ _ => rfl)

theorem F_mono : Monotone (T.F I) :=
  fun _ _ h => sup_eq_right.mp ((T.F_sup ..).symm.trans (congrArg _ (sup_eq_right.mpr h)))

theorem cap_split (hd : Disjoint f g) {A B : BProbe L I T.X}
    (ha : A ≤ T.F I f) (hb : B ≤ T.F I g) :
    (A ⊔ B).cap = A.cap + B.cap := by
  have hf := cap_modular (T.F I f) (T.F I g)
  rw [← F_sup, cap_F, cap_F, cap_F, Strip.area_sup hd, mul_add, mul_add,
    add_eq_left] at hf
  have := (cap_mono (inf_le_inf ha hb)).trans_eq hf
  rw [← cap_modular, this.antisymm (cap_nonneg _), add_zero]

theorem saturation {A : Strip b → BProbe L I T.X}
    (curved : Curved A)
    (sub : ∀ g, A g ≤ T.F I g) (sup : ∀ f g, A (f ⊔ g) = A f ⊔ A g)
    (c : ℝ) (hE : 0 < E)
    (upper : ∀ g, (A g).cap ≤ c * g.area)
    (lower : ∀ (g : Strip b) {D t}, Period p D → g.Flat D t → g.Low E →
      c * g.area ≤ (A g).cap)
    (g : Strip b) : (A g).cap = c * g.area := by
  refine Strip.induction_simple (fun _ => curved.saturation c hE upper lower) ?_ g
  intro f g hd hf hg
  rw [sup, T.cap_split I hd (sub _) (sub _), hf, hg, Strip.area_sup hd, mul_add]

theorem cap_ghost {s : Slot p K} (hs : s.1 ≤ b.shifts) (g : Strip b) :
    (T.ghost s I g).cap = g.area := by
  rw [← one_mul g.area]
  exact T.saturation I (T.interp_ghost hs I) (T.ghost_le hs I)
    (fun _ _ => T.sup_ghost hs I fun _ _ => rfl) 1
    (div_pos (NeutralSubstitution.prime_log_pos p) (pow_pos (one_pos.trans (NeutralSubstitution.prime_one_lt p)) s.1))
    (fun g => (T.cap_ghost_le hs I g).trans_eq (one_mul _).symm)
    (fun g _ _ hd hf hl => (one_mul _).trans_le (T.le_cap_ghost hs I g hd hf hl)) g

theorem F_cool (g : Strip b) (ht : 0 ≤ t) :
    (T.F I g).cool t = T.F I (g.cool t) :=
  T.cool_F I ht (fun _ _ => g.cool_apply ht _)

theorem star_F {c : P.R} (s : Slot p K) (hc : P.isTeich c) (hn : c ≠ 0)
    (g : Strip b) :
    T.C.star c (T.F I g) = T.F I (g.tilt (P.w s c)) :=
  T.teich I s hc hn (fun _ hr => g.tilt_apply (P.w_nonneg ..) hr)

/-- Literal map (additively). -/
def lit (i : ι) : ModO K (p.val ^ b.n) →+ T.X i :=
  (T.literal i).toAddMonoidHom

theorem cap_lit_F (hs : g.Simple) :
    ((T.F I g).pull T.lit).cap = (T.F I g).cap := by
  rw [cap_F, ← mul_assoc]
  apply Curved.saturation (Curved.pull (T.interp_F I) T.lit) _ (NeutralSubstitution.prime_log_pos p) _ _ hs
  · intro g
    rw [mul_assoc, ← T.cap_F I]
    exact cap_pull_le ..
  · intro f D t hd hf hl
    have he : (T.F I f).pull T.lit = _ := T.saturate I f hd hf hl
    rw [he, cap_tap_prime K p b.n hf.1, hf.area, hd.len, mul_assoc]

variable {I}

theorem cap_lit {A : BProbe L I T.X} (hs : g.Simple) (ha : A ≤ T.F I g) :
    (A.pull T.lit).cap = A.cap :=
  cap_pull_sub _ ha (T.cap_lit_F I hs)

theorem lit_star (a : 𝓞 K) (A : BProbe L I T.X) :
    (T.C.star (P.of a) A).pull T.lit =
      (A.pull T.lit).pull (fun _ => .mulLeft (modO _ a)) := by
  rw [Coeff.star, pull_pull, pull_pull]
  refine pull_congr _ ?_
  filter_upwards [T.compatible a] with i h x
  change T.C.rep (P.of a) i * T.literal i x = T.literal i (modO _ a * x)
  rw [map_mul, h]

end Frame
end Jets
end OAI.NumberTheory.Beal
end
end

end

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K]

/-! ## Reduction -/

variable {I : Sector}
section Reduction

variable {m n : ℕ}

/-- Residue ring reduction. -/
def reduce (h : m ∣ n) : ModO K n →+* ModO K m :=
  ModO.lift (modO m) (by obtain ⟨_, rfl⟩ := h; simp)

@[simp] theorem reduce_modO (h : m ∣ n) (x : 𝓞 K) :
    reduce h (modO n x) = modO m x := ModO.lift_modO ..

theorem surj_reduce (h : m ∣ n) :
    Function.Surjective (reduce (K := K) h) := by
  intro y
  obtain ⟨x, rfl⟩ := modO_surjective y
  exact ⟨_, reduce_modO h x⟩

def down (h : m ∣ n) (_ : ι) : ModO K n →+ ModO K m :=
  (reduce h).toAddMonoidHom

@[simp] theorem down_modO (h : m ∣ n) (i : ι) (x : 𝓞 K) :
    down h i (modO n x) = modO m x := reduce_modO h x

theorem surj_down (h : m ∣ n) :
    ∀ᶠ (i : ι) in u, Function.Surjective (down (K := K) h i) :=
  Eventually.of_forall fun _ => surj_reduce h

variable {t : ℝ}

theorem tap_pull_le {A B C : Type} [Finite A] [Finite B] [Finite C]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (ht : 0 ≤ t) (f : A →+ B) (g : A →+ C)
    (h : ∀ x : A, g x = 0 → f x = 0) :
    (tap t).pull (fun _ => f) ≤
      ((tap t).pull (fun _ => g) : BProbe L I (fun _ => A)) := by
  refine le_iff.mpr fun W x hx => ?_
  rw [has_pull, raw_tap ht] at hx ⊢
  let r := Function.invFun g
  have eq (x) : f (r (g x)) = f x := by
    rw [← sub_eq_zero, ← map_sub]
    exact h _ (by rw [map_sub, sub_eq_zero]; exact Function.invFun_eq ⟨_, rfl⟩)
  exact ⟨hx.1, by simpa only [eq] using tap_map hx.2 (fun _ y => f (r y))⟩

variable [NumberField K]

/-- Tapping through multiplication. -/
theorem tap_mul [NeZero m] [NeZero n] (ht : 0 ≤ t) (hd : m ∣ n)
    (c : ℕ) (hc : n = c*m) :
    (tap t).pull (fun _ => .mulLeft (modO n c)) =
      ((tap t).pull (down hd) : BProbe L I (fun _ => ModO K n)) := by
  have hz : (c : 𝓞 K) ≠ 0 := by
    exact_mod_cast (left_ne_zero_of_mul (hc ▸ NeZero.ne n))
  have hk (x : ModO K n) : modO n c * x = 0 ↔ reduce hd x = 0 := by
    obtain ⟨y, rfl⟩ := modO_surjective x
    rw [← map_mul, reduce_modO, modO_eq_zero, modO_eq_zero, hc, Nat.cast_mul,
      mul_dvd_mul_iff_left hz]
  exact le_antisymm (tap_pull_le ht _ (reduce hd).toAddMonoidHom fun x => (hk x).mpr)
    (tap_pull_le ht (reduce hd).toAddMonoidHom _ fun x => (hk x).mp)

end Reduction

/-! ## Teichmüller term -/

theorem cp_norm_p (p : Nat.Primes) : ‖(p.val : ℂ_[p])‖ = (p.val : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]

def threshold (p : Nat.Primes) (m : ℕ) : ℝ := Real.log p.val / p.val ^ m

theorem threshold_pos (p : Nat.Primes) (m : ℕ) : 0 < threshold p m :=
  div_pos (NeutralSubstitution.prime_log_pos p) (pow_pos (one_pos.trans (NeutralSubstitution.prime_one_lt p)) m)

@[simp] theorem threshold_zero (p : Nat.Primes) : threshold p 0 = Real.log p.val := by
  simp [threshold]

theorem threshold_le (p : Nat.Primes) (m : ℕ) : threshold p m ≤ Real.log p.val :=
  div_le_self (NeutralSubstitution.prime_log_pos p).le (one_le_pow₀ (NeutralSubstitution.prime_one_lt p).le)

variable [NumberField K] {b : Budget p} {P : Prism p K} {g : Strip b}

namespace Frame

variable (T : Frame L P b) (I)

theorem teich_p_pow (m d : ℕ) (g : Strip b) :
    T.C.star ((P.teich m p.val)^d) (T.F I g) =
      T.F I (g.tilt (d * threshold p m)) := by
  let s : Slot p K := (m, Classical.ofNonempty)
  have he : P.ev s (P.teich m p.val) = p.val :=
    P.ev_teich m s.2 _ (by rw [cp_norm_p]; exact inv_le_one_of_one_le₀ (NeutralSubstitution.prime_one_lt p).le)
  have hw : P.w s (P.teich m p.val) = threshold p m := by
    rw [Prism.w, he, cp_norm_p, Real.log_inv, neg_neg]; rfl
  rw [T.star_F I s (P.teich_pow (P.isTeich_teich ..) _) ?_, P.w_pow, hw]
  intro h0
  have := congrArg (P.ev s) h0
  rw [map_zero, map_pow, he] at this
  exact pow_ne_zero _ (by exact_mod_cast p.prop.ne_zero) this

theorem kill_teich_p_pow (m d : ℕ) (hl : g.Low (d * threshold p m)) :
    T.C.star ((P.teich m p.val)^d) (T.F I g) = ⊥ := by
  rw [teich_p_pow, Strip.tilt_eq_bot hl, F_bot]

variable {m : ℕ}

theorem kill_p_sub_xi (hl : g.Low (threshold p m)) :
    T.C.star (p.val - P.xi m) (T.F I g) = ⊥ := by
  rw [P.xi_def, sub_sub_cancel]
  simpa using T.kill_teich_p_pow I m 1 (by simpa using hl)

theorem star_p (hl : g.Low (threshold p m)) {A : BProbe L I T.X} (ha : A ≤ T.F I g) :
    T.C.star p.val A = T.C.star (P.xi m) A :=
  T.C.star_congr (T.C.kill_down ha (T.kill_p_sub_xi I hl))

/-! ## Nilpotence -/

private theorem dvd_choose {q d n i : ℕ} (hi : i ≤ d) (hd : d ≤ n)
    (h : q^d * d.factorial ∣ n) :
    q^i ∣ n.choose i := by
  cases i with
  | zero => simp
  | succ i =>
    rcases n with _|n
    · omega
    rw [← mul_dvd_mul_iff_right (Nat.succ_ne_zero i), ← Nat.add_one_mul_choose_eq]
    exact dvd_mul_of_dvd_left
      ((mul_dvd_mul (pow_dvd_pow q hi) (Nat.dvd_factorial (by omega) hi)).trans h) _

theorem nilp_p (A : BProbe L I T.X) :
    T.C.star ((p.val : P.R)^b.n) A = ⊥ := by
  apply T.C.star_zero_of
  filter_upwards [T.compatible ((p.val ^ b.n : ℕ) : 𝓞 K)] with i h
  rwa [map_natCast, Nat.cast_pow, map_natCast, ModO.cast_self, map_zero] at h

theorem nilp (hm : m ≤ b.shifts) (g : Strip b) :
    T.C.star (P.xi m ^ b.n) (T.F I g) = ⊥ := by
  obtain ⟨d, hd, he, hdvd⟩ := b.enough
  have hl : g.Low (d * threshold p m) := by
    refine fun _ hr => (g.low hr).trans ?_
    rw [threshold, ← mul_div_assoc, le_div_iff₀' (pow_pos (one_pos.trans (NeutralSubstitution.prime_one_lt p)) m)]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (NeutralSubstitution.prime_one_lt p).le hm) b.pos.le).trans he
  rw [P.xi_def, sub_eq_neg_add, add_pow]
  refine T.C.kill_sum _ _ fun i _ => ?_
  rcases le_or_gt d i with hi | hi
  · refine T.C.kill_dvd (T.kill_teich_p_pow I m d hl) ?_
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      ((pow_dvd_pow _ hi).trans (pow_dvd_pow_of_dvd (by simp) _)) _) _
  · refine T.C.kill_dvd (T.nilp_p I _) ?_
    rw [mul_assoc]
    refine dvd_mul_of_dvd_right ?_ _
    have hh := Nat.cast_dvd_cast (α := P.R) (dvd_choose hi.le hd hdvd)
    rw [Nat.cast_pow] at hh
    exact dvd_trans (by rw [← pow_add, Nat.sub_add_cancel (hi.le.trans hd)])
      (mul_dvd_mul dvd_rfl hh)

/-! ## Full rank -/

variable {D : Band} {t : ℝ}

theorem lit_xi_pow (hd : Period p D) (hf : g.Flat D t) (hl : g.Low (threshold p m))
    (i j : ℕ) (h : b.n = i + j) :
    (T.C.star (P.xi m ^ i) (T.F I g)).pull T.lit =
      (tap t).pull (down (pow_dvd_pow p.val (by omega : j ≤ b.n))) := by
  have hp : T.C.star ((p.val : P.R)^i) (T.F I g) = _ :=
    T.C.star_congr (T.C.kill_dvd (T.kill_p_sub_xi I hl) (sub_dvd_pow_sub_pow ..))
  have he : (T.F I g).pull T.lit = tap t :=
    T.saturate I _ hd hf (hl.mono (threshold_le ..))
  rw [← hp, ← Nat.cast_pow, ← map_natCast P.of, T.lit_star, he]
  exact tap_mul hf.1 _ _ (by rw [h, pow_add])

theorem loss_xi_ge (hm : m ≤ b.shifts) (g : Strip b) :
    Module.finrank ℚ K * g.area ≤ T.C.loss (P.xi m) (T.F I g) := by
  have hb : 0 < b.n := Nat.lt_of_lt_of_le (by decide) b.big
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hb : (0 : ℝ) < b.n)
  rw [← T.cap_F I, ← T.C.loss_of_kill (T.nilp I hm g)]
  exact T.C.loss_pow (T.stable_F I g) _ _

theorem cap_star_xi (hm : m ≤ b.shifts) (g : Strip b) :
    (T.C.star (P.xi m) (T.F I g)).cap =
      ((b.n : ℝ)-1) * Module.finrank ℚ K * g.area := by
  refine T.saturation I (A := fun g => T.C.star (P.xi m) (T.F I g))
    (Curved.pull (T.interp_F I) _) (fun g => T.C.star_le (T.stable_F I _) _)
    (fun f g => by rw [F_sup, Coeff.star_sup]) _ (threshold_pos p m) ?_ ?_ g
  · intro g
    rw [T.C.cap_star, cap_F, mul_assoc, sub_mul, one_mul]
    exact sub_le_sub_left (T.loss_xi_ge I hm g) _
  · intro g D t hd hf hl
    have hb : 1 ≤ b.n := le_trans (by decide) b.big
    have he := T.lit_xi_pow I hd hf hl 1 (b.n-1) (by omega)
    rw [pow_one] at he
    refine le_trans ?_ (cap_pull_le T.lit _)
    rw [he, cap_pull _ _ (surj_down _), cap_tap_prime K p _ hf.1, hf.area,
      hd.len, Nat.cast_sub hb, Nat.cast_one, mul_assoc]

theorem loss_xi (hm : m ≤ b.shifts) (g : Strip b) :
    T.C.loss (P.xi m) (T.F I g) = Module.finrank ℚ K * g.area := by
  rw [Coeff.loss, cap_F, T.cap_star_xi I hm, mul_assoc, sub_mul, one_mul, sub_sub_cancel]

theorem full (hm : m ≤ b.shifts) (g : Strip b) :
    T.C.Full (P.xi m) b.n (T.F I g) :=
  ⟨T.stable_F I g, T.nilp I hm g, by rw [T.loss_xi I hm, cap_F]⟩

/-! ## Each branch contributes -/

variable {s : Slot p K}

theorem ghost_le_ker (hs : s.1 ≤ b.shifts) (g : Strip b) :
    T.ghost s I g ≤ T.C.ker (P.eta s) (T.F I g) :=
  T.C.le_ker.mpr ⟨T.ghost_le hs I g, T.ghost_killed hs I g⟩

theorem loss_eta_ge (hs : s.1 ≤ b.shifts) (g : Strip b) :
    g.area ≤ T.C.loss (P.eta s) (T.F I g) := by
  rw [← T.cap_ghost I hs, ← Coeff.cap_ker]
  exact cap_mono (T.ghost_le_ker I hs g)

theorem loss_eta (hs : s.1 ≤ b.shifts) (g : Strip b) :
    T.C.loss (P.eta s) (T.F I g) = g.area := by
  obtain ⟨m, σ⟩ := s
  have hi : 2*1 ≤ b.n := le_trans (by decide) b.big
  have he : ∑ _ : (K →+* ℂ_[p]), g.area =
      ∑ τ, T.C.loss (P.eta (m,τ)) (T.F I g) := by
    rw [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul,
      ← (T.full I (m := m) hs g).loss_prod_eq_of_dvd hi _ _ (by rw [pow_one, P.xi_eq_prod]),
      ← P.xi_eq_prod, T.loss_xi I hs]
  exact ((Finset.sum_eq_sum_iff_of_le (fun τ _ => T.loss_eta_ge I (s := (m,τ)) hs g)).mp
    he σ (Finset.mem_univ _)).symm

theorem ghost_eq_ker (hs : s.1 ≤ b.shifts) (g : Strip b) :
    T.ghost s I g = T.C.ker (P.eta s) (T.F I g) :=
  eq_of_cap_le (T.ghost_le_ker I hs g)
    (by rw [Coeff.cap_ker, T.loss_eta I hs, T.cap_ghost I hs])

end Frame

end OAI.NumberTheory.Beal.Jets
