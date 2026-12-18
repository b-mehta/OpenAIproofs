module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.Defs
public import OAI.NumberTheory.Transcendence.Geo.Smooth.RingTangentDefs
public import OAI.NumberTheory.Transcendence.Geo.Point.Local
import OAI.NumberTheory.Transcendence.Geo.Smooth.Basic
import OAI.NumberTheory.Transcendence.Geo.Smooth.RingTangent
import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed
import Mathlib.RingTheory.Smooth.Field
import OAI.NumberTheory.Transcendence.Geo.Smooth.Difference

section
-- merged from OAI.NumberTheory.Transcendence.Geo.Resolution.Place

/-!
# Places and coordinates

Local model for resolution in characteristic zero: a smooth germ.
Every ring used in a test of equivalence will be geometric, i.e.,
the local ring at such a place. We give an elementary account of
order and marked ideals starting from any coordinate system;
here and in the next few files we concentrate on the local ring.

The `Place.A` synonym permits recovering the place automatically
in constructs like `Clean`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory

structure Place (k : Type) [Field k] [CharZero k] where
  X : Scheme.{0}
  x : X
  π : X ⟶ Sp k
  smooth : π.SmoothAt x

namespace Place

variable (P : Place k)

def A : Type := P.X.Os P.x

instance : CommRing P.A := inferInstanceAs (CommRing (P.X.Os P.x))
instance : IsLocalRing P.A := inferInstanceAs (IsLocalRing (P.X.Os P.x))

abbrev m : Ideal P.A := IsLocalRing.maximalIdeal P.A

def scalar : k →+* P.A :=
  (P.π.pt (P.X.ptOs P.x)).toRingHom

abbrev dim : ℕ := P.π.rdim P.x

variable {ι : Type}

def Coord (z : ι → P.A) : Prop := P.π.Coord P.x z
def Chart (z : ι → P.A) : Prop := P.π.Chart P.x z

abbrev Diff : Type := P.scalar.Tangent (RingHom.id _)


lemma isUnit_cast {n : ℕ} (hn : n ≠ 0) : IsUnit (n : P.A) := by
  simpa using (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn : (n : k) ≠ 0)).map P.scalar

lemma scalar_eq :
    P.scalar = ((P.π.mapOs P.x).comp ((Sp k).ptOs (P.π P.x)).toRingHom : k →+* P.A) := by
  unfold scalar
  rw [Scheme.pt_ptOs, Sp.toRingHom_map]

omit [CharZero k] in
lemma base_bijective (x : Sp k) :
    Function.Bijective ((Sp k).ptOs x).toRingHom := by
  let e := ((Sp k).ptOs x).toRingHom
  refine ⟨e.injective, ?_⟩
  let p := Sp.pt (RingHom.id k)
  have h : p.support = x := Subsingleton.elim ..
  have h' : p.map e = (Sp k).ptOs x := by
    apply Sp.ptEquiv.injective
    change (p.map _).toRingHom = e
    rw [Sp.toRingHom_map, show p.toRingHom = _ from Sp.toRingHom_pt _, RingHom.comp_id]
  have : e.comp (p.evalOs' x h) = RingHom.id _ := by
    apply Scheme.ptOs_map_injective x
    rw [← Scheme.pt.map_map, Scheme.pt.ptOs_map_evalOs', h', Scheme.pt.map_id]
  exact fun b => ⟨_, RingHom.congr_fun this b⟩

omit [CharZero k] in
lemma base_etale (x : Sp k) :
    ((Sp k).ptOs x).toRingHom.FormallyEtale :=
  RingHom.FormallyEtale.of_bijective (base_bijective x)

lemma eft : P.scalar.EssFiniteType := by
  rw [scalar_eq]
  exact (RingHom.FiniteType.of_surjective _ (base_bijective _).2).essFiniteType.comp
    P.smooth.fpAt.essFiniteType

instance : IsNoetherianRing P.A := by
  let := P.scalar.toAlgebra
  have : Algebra.EssFiniteType k P.A := P.eft
  exact Algebra.EssFiniteType.isNoetherianRing k _

lemma formallySmooth : P.scalar.FormallySmooth := by
  rw [scalar_eq]
  exact (base_etale _).formallySmooth.comp P.smooth.formal

variable {P} {z : ι → P.A} {κ : Type}

lemma coord_iff :
    P.Coord z ↔ P.scalar.FormalCoord z := by
  rw [scalar_eq]
  unfold Coord
  exact ⟨fun h => h.formal.precomp (base_etale _).formallySmooth,
    fun h => ⟨P.smooth.fpAt, h.of_precomp (base_etale _).formallyUnramified⟩⟩

lemma chart_iff :
    P.Chart z ↔ P.scalar.FormalChart z := by
  rw [scalar_eq]
  unfold Chart
  exact ⟨fun h => h.formal.precomp (base_etale _),
    fun h => ⟨P.smooth.fpAt, h.of_precomp (base_etale _).formallyUnramified⟩⟩

lemma Chart.coord (h : P.Chart z) : P.Coord z :=
  Scheme.Hom.Chart.coord h

lemma Coord.restrict (h : P.Coord z) {f : κ → ι} (hf : Function.Injective f) :
    P.Coord (z ∘ f) :=
  Scheme.Hom.Coord.restrict h hf

lemma coord_empty [IsEmpty ι] (z : ι → P.A) : P.Coord z :=
  Scheme.Hom.coord_empty.mpr P.smooth

lemma Coord.left {w : κ → P.A} (h : P.Coord (Sum.elim z w)) : P.Coord z :=
  h.restrict Sum.inl_injective

lemma Coord.diff (h : P.Coord z) (d : ι → P.A) :
    ∃ δ : P.Diff, ∀ i, δ (z i) = d i := by
  obtain ⟨δ, e⟩ := (coord_iff.mp h).surjective_evalPi (RingHom.id _) d
  exact ⟨δ, congrFun e⟩

lemma Chart.unique {R : Type} [CommRing R] {f : P.A →+* R}
    (h : P.Chart z) {D D' : P.scalar.Tangent f} (eq : ∀ i, D (z i) = D' (z i)) :
    D = D' :=
  ((chart_iff.mp h).bijective_evalPi f).1 (funext eq)

lemma Diff.mul (δ : P.Diff) (a b : P.A) :
    δ (a * b) = a * δ b + b * δ a := δ.leibniz a b

lemma Diff.pow_step (δ : P.Diff) (a : P.A) (n : ℕ) :
    δ (a ^ (n+1)) = ((n+1 : ℕ) : P.A) * a ^ n * δ a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, δ.mul, ih, pow_succ]; push_cast; ring

end Place

section Ideal

variable {R S : Type} [CommRing R] [CommRing S] {ι κ : Type}
  {z : ι → R} {I : Ideal R} {a : R}

/-- Ideal generated by a family (short notation). -/
def gen (z : ι → R) := Ideal.span (Set.range z)

/-- Principal ideal. -/
def van (a : R) := Ideal.span ({a} : Set R)

lemma mem_gen (z : ι → R) (i : ι) : z i ∈ gen z :=
  Ideal.subset_span (Set.mem_range_self i)

lemma gen_le : gen z ≤ I ↔ ∀ i, z i ∈ I :=
  Ideal.span_le.trans Set.range_subset_iff

lemma gen_comp {f : κ → ι} (hf : Function.Surjective f) (z : ι → R) :
    gen (z ∘ f) = gen z := by rw [gen, hf.range_comp]; rfl

lemma map_gen (f : R →+* S) (z : ι → R) :
    (gen z).map f = gen (f ∘ z) := by rw [gen, Ideal.map_span, ← Set.range_comp]; rfl

lemma gen_elim (z : ι → R) (w : κ → R) : gen (Sum.elim z w) = gen z ⊔ gen w := by
  refine eq_of_forall_ge_iff fun J => ?_
  simp [gen_le, Sum.forall]

lemma gen_empty [IsEmpty ι] (z : ι → R) : gen z = ⊥ :=
  bot_unique (gen_le.mpr isEmptyElim)

lemma gen_const [Nonempty ι] (a : R) : gen (fun _ : ι => a) = van a := by
  rw [gen, Set.range_const]; rfl

lemma van_le : van a ≤ I ↔ a ∈ I := Ideal.span_singleton_le_iff_mem _

lemma mem_van (a : R) : a ∈ van a := van_le.mp le_rfl

lemma mem_van_iff {b : R} : b ∈ van a ↔ a ∣ b := Ideal.mem_span_singleton

lemma van_mul (a b : R) : van (a*b) = van a * van b :=
  (Ideal.span_singleton_mul_span_singleton ..).symm

lemma van_eq_top : van a = ⊤ ↔ IsUnit a := Ideal.span_singleton_eq_top

lemma van_one : van (1 : R) = ⊤ := van_eq_top.mpr isUnit_one

lemma map_van (f : R →+* S) (a : R) : (van a).map f = van (f a) := by
  rw [van, Ideal.map_span, Set.image_singleton]; rfl

lemma sup_proper [IsLocalRing R] {J : Ideal R}
    (hi : I ≠ ⊤) (hj : J ≠ ⊤) : I ⊔ J ≠ ⊤ :=
  ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal R).ne_top
    (sup_le (IsLocalRing.le_maximalIdeal hi) (IsLocalRing.le_maximalIdeal hj))

lemma proper_of_le {J : Ideal R}
    (h : I ≤ J) (hj : J ≠ ⊤) : I ≠ ⊤ := ne_top_of_le_ne_top hj h

end Ideal

variable {P : Place k} {H C : Ideal P.A} {c : ℕ} {ι : Type}

lemma Place.proper (P : Place k) : P.m ≠ ⊤ := (IsLocalRing.maximalIdeal.isMaximal _).ne_top

lemma le_m (h : H ≠ ⊤) : H ≤ P.m := IsLocalRing.le_maximalIdeal h

lemma le_m_iff : H ≤ P.m ↔ H ≠ ⊤ := ⟨fun h => proper_of_le h P.proper, le_m⟩

/-- Ideal of a smooth center of codimension `c`.
True for all `c` for the unit ideal. -/
def Clean (H : Ideal P.A) (c : ℕ) : Prop :=
  H ≠ ⊤ → ∃ z : Fin c → P.A, P.Coord z ∧ gen z = H

def Neat (H : Ideal P.A) : Prop := ∃ c, Clean H c

lemma Clean.neat (h : Clean H c) : Neat H := ⟨_, h⟩

lemma Place.Coord.clean [Finite ι] {z : ι → P.A} (hz : P.Coord z) :
    Clean (gen z) (Nat.card ι) := by
  let e := (Finite.equivFin ι).symm
  exact fun _ => ⟨z ∘ e, hz.restrict e.injective, gen_comp e.surjective _⟩

lemma Place.Coord.clean_fin {z : Fin c → P.A} (hz : P.Coord z) : Clean (gen z) c :=
  fun _ => ⟨z, hz, rfl⟩

lemma clean_top : Clean (P := P) ⊤ c := fun h => (h rfl).elim
lemma neat_top : Neat (P := P) ⊤ := ⟨0, clean_top⟩

lemma clean_bot : Clean (P := P) ⊥ 0 :=
  fun _ => ⟨_, P.coord_empty 0, gen_empty _⟩

lemma neat_bot : Neat (P := P) ⊥ := clean_bot.neat

lemma Clean.exists_generator (h : Clean H 1) : ∃ t, van t = H := by
  by_cases he : H = ⊤
  · exact ⟨1, van_one.trans he.symm⟩
  obtain ⟨z, _, rfl⟩ := h he
  refine ⟨z 0, le_antisymm (van_le.mpr (mem_gen _ _)) (gen_le.mpr fun i => ?_)⟩
  rw [Subsingleton.elim i 0]; exact mem_van _

/-- Differential preserves ideal. -/
def Logs (δ : P.Diff) (H : Ideal P.A) : Prop :=
  ∀ ⦃x⦄, x ∈ H → δ x ∈ H

lemma gen_induction {R : Type} [CommRing R] {z : ι → R} {p : R → Prop}
    (gen : ∀ i, p (z i))
    (zero : p 0)
    (add : ∀ x y, p x → p y → p (x+y))
    (mul : ∀ a x, x ∈ Resolution.gen z → p x → p (a*x))
    {x} (hx : x ∈ Resolution.gen z) : p x :=
  Submodule.span_induction (p := fun x _ => p x) (by rintro _ ⟨i, rfl⟩; exact gen i)
    zero (fun x y _ _ => add x y) mul hx

lemma diff_gen {z : ι → P.A} {δ : P.Diff}
    (h : gen z ≤ H) (d : ∀ i, δ (z i) ∈ H)
    {x} (hx : x ∈ gen z) : δ x ∈ H := by
  refine gen_induction (p := fun x => δ x ∈ H) d (by simp) ?_ ?_ hx
  · intro x y hx hy
    rw [map_add]; exact H.add_mem hx hy
  · intro a x hx ih
    rw [δ.mul]
    exact H.add_mem (H.mul_mem_left _ ih) (H.mul_mem_right _ (h hx))

lemma logs_gen {z : ι → P.A} {δ : P.Diff}
    (d : ∀ i, δ (z i) ∈ gen z) : Logs δ (gen z) :=
  fun _ hx => diff_gen le_rfl d hx

lemma card_ne_add_one [Finite ι] (i : ι) :
    Nat.card {j // j ≠ i} + 1 = Nat.card ι := by
  classical
  cases nonempty_fintype ι
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Fintype.card_option]
  exact Fintype.card_congr (Equiv.optionSubtypeNe i)

/-! ## Exchange -/

variable [Finite ι]

private lemma exchange_one {a : P.A} (w : ι → P.A)
    (h : H ⊔ gen w ≤ P.m) (ha : a ∈ H ⊔ gen w)
    {δ : P.Diff} (dH : Logs δ H) (da : δ a ∉ P.m) :
    ∃ i : ι, gen w ≤ H ⊔ van a ⊔ gen (fun j : {j // j ≠ i} => w j) := by
  classical
  cases nonempty_fintype ι
  obtain ⟨x, hx, y, hy, e⟩ := Submodule.mem_sup.mp ha
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun P.A).mp hy
  simp only [smul_eq_mul] at e
  have : ∃ i, IsUnit (b i) := by
    by_contra! hb
    apply da
    rw [← e, map_add, map_sum]
    refine P.m.add_mem (h (Submodule.mem_sup_left (dH hx))) (P.m.sum_mem fun i _ => ?_)
    rw [δ.mul]
    exact P.m.add_mem (P.m.mul_mem_right _ (hb i))
      (P.m.mul_mem_right _ (h (Submodule.mem_sup_right (mem_gen w i))))
  obtain ⟨i, hi⟩ := this
  let v : {j // j ≠ i} → P.A := fun j => w j
  let J := H ⊔ van a ⊔ gen v
  refine ⟨i, gen_le.mpr fun j => ?_⟩
  have hh : ∀ j : {j // j ≠ i}, w j ∈ J :=
    fun j => Submodule.mem_sup_right (mem_gen v j)
  by_cases hji : j ≠ i
  · exact hh ⟨j, hji⟩
  rw [not_ne_iff.mp hji]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i] at e
  have ha' : a ∈ J := Submodule.mem_sup_left (Submodule.mem_sup_right (mem_van _))
  have hx' : x ∈ J := Submodule.mem_sup_left (Submodule.mem_sup_left hx)
  have hs : ∑ j : {j // j ≠ i}, b j * w j ∈ J :=
    J.sum_mem fun j _ => J.mul_mem_left _ (hh j)
  rwa [← e, J.add_mem_iff_right hx', J.add_mem_iff_left hs,
    J.unit_mul_mem_iff_mem hi] at ha'

private lemma exchange_fin (w : ι → P.A) (h : gen w ≤ P.m)
    {n : ℕ} {z : Fin n → P.A} (hz : P.Coord z) (le : gen z ≤ gen w) :
    ∃ (κ : Type) (_ : Finite κ) (v : κ → P.A),
      n + Nat.card κ = Nat.card ι ∧ gen z ⊔ gen v = gen w := by
  induction n with
  | zero => exact ⟨ι, inferInstance, w, zero_add _, sup_eq_right.mpr le⟩
  | succ n ih =>
    let z' := z ∘ Fin.succ
    have hzz : gen z' ≤ gen z := gen_le.mpr fun i => mem_gen z _
    obtain ⟨κ, _, v, card, eq⟩ := ih (hz.restrict (Fin.succ_injective n)) (hzz.trans le)
    change gen z' ⊔ gen v = _ at eq
    obtain ⟨δ, hδ⟩ := hz.diff (fun i => if i = 0 then 1 else 0)
    have hd : Logs δ (gen z') := logs_gen fun i => by simp [z', hδ]
    have hu : δ (z 0) ∉ P.m := by
      rw [hδ, ite_eq_left rfl]
      exact fun hh => hh isUnit_one
    rw [← eq] at h le ⊢
    obtain ⟨i, hi⟩ := exchange_one v h (le (mem_gen _ _)) hd hu
    refine ⟨{j // j ≠ i}, inferInstance, fun j => v j, ?_, ?_⟩
    · rw [← card, ← card_ne_add_one i]; omega
    refine le_antisymm (sup_le le (le_trans (gen_le.mpr fun j => mem_gen v j.val) (le_sup_right (b := gen v))))
      (sup_le (hzz.trans le_sup_left) (hi.trans (sup_le_sup ?_ le_rfl)))
    exact sup_le hzz (van_le.mpr (mem_gen z _))

lemma Clean.extend_gen (h : Clean C c) (ne : C ≠ ⊤)
    {z : ι → P.A} (hz : P.Coord z) (le : gen z ≤ C) :
    ∃ (κ : Type) (_ : Finite κ) (v : κ → P.A),
      Nat.card ι + Nat.card κ = c ∧ gen z ⊔ gen v = C := by
  obtain ⟨w, _, rfl⟩ := h ne
  let e := (Finite.equivFin ι).symm
  simpa only [Nat.card_fin, gen_comp e.surjective] using
    exchange_fin w (le_m ne) (hz.restrict e.injective) (by rw [gen_comp e.surjective]; exact le)

lemma Clean.codim_le {d : ℕ} (h : Clean H d) (hc : Clean C c)
    (le : H ≤ C) (ne : C ≠ ⊤) : d ≤ c := by
  obtain ⟨z, hz, rfl⟩ := h (proper_of_le le ne)
  obtain ⟨κ, _, v, card, _⟩ := hc.extend_gen ne hz le
  rw [← card, Nat.card_fin]; exact Nat.le_add_right _ _

lemma Clean.eq_of_le (h : Clean H c) (hc : Clean C c)
    (le : H ≤ C) (ne : C ≠ ⊤) : H = C := by
  obtain ⟨z, hz, rfl⟩ := h (proper_of_le le ne)
  obtain ⟨κ, _, v, card, eq⟩ := hc.extend_gen ne hz le
  have : IsEmpty κ := by
    by_contra! dn
    have : 0 < Nat.card κ := Nat.card_pos
    rw [Nat.card_fin] at card
    omega
  rwa [gen_empty v, sup_bot_eq] at eq

lemma Clean.codim_unique {d : ℕ} (h : Clean H c) (h' : Clean H d)
    (ne : H ≠ ⊤) : c = d :=
  (h.codim_le h' le_rfl ne).antisymm (h'.codim_le h le_rfl ne)

end OAI.NumberTheory.Transcendence.Resolution
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Geo.Resolution.Clean

/-!
# Clean coordinate flags

Apply the tangent criterion and coordinate exchange to build
coordinates compatible with any clean flag.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P : Place k} {H C : Ideal P.A} {c d : ℕ}
  {ι κ : Type} {z : ι → P.A}

namespace Place

open AlgebraicGeometry.Scheme

lemma Coord.card_le (h : P.Coord z) : Nat.card ι ≤ P.dim := Hom.Coord.card_le h

lemma Coord.exists_chart (h : P.Coord z) :
    ∃ t : Fin (P.dim - Nat.card ι) → P.A, P.Chart (Sum.elim z t) :=
  Hom.Coord.exists_chart h

open IsLocalRing in
lemma Coord.append_of_diff (h : P.Coord z) {t : P.A}
    (δ : P.Diff) (hδ : ∀ i, δ (z i) ∈ P.m) (u : IsUnit (δ t)) :
    P.Coord (Sum.elim z (fun _ : Unit => t)) := by
  rw [coord_iff, RingHom.formalCoord_iff_surjective_evalPi
    P.formallySmooth P.eft (residue P.A)]
  let d : P.scalar.Tangent (residue P.A) := RingHom.Tangent.map (residue P.A) δ
  have hz (i) : d (z i) = 0 := (residue_eq_zero_iff _).mpr (hδ i)
  have ht : d t ≠ 0 := (u.map (residue P.A)).ne_zero
  intro f
  obtain ⟨e, he⟩ := (coord_iff.mp h).surjective_evalPi (residue P.A) (f ∘ Sum.inl)
  refine ⟨e + ((f (.inr ()) - e t) / d t) • d, funext ?_⟩
  rintro (i|⟨⟩)
  · simp only [RingHom.Tangent.evalPi_apply, RingHom.Tangent.add_apply,
      RingHom.Tangent.smul_apply, Sum.elim_inl, hz, mul_zero, add_zero]
    exact congrFun he i
  · simp [div_mul_cancel₀ _ ht]

end Place

lemma Clean.le_dim (h : Clean H c) (ne : H ≠ ⊤) : c ≤ P.dim := by
  obtain ⟨z, hz, _⟩ := h ne
  simpa only [Nat.card_fin] using hz.card_le

lemma Clean.section_of_diff (h : Clean H c) {t : P.A}
    (δ : P.Diff) (hδ : Logs δ H) (u : IsUnit (δ t)) :
    Clean (H ⊔ van t) (c+1) := by
  by_cases he : H = ⊤
  · rw [he, top_sup_eq]; exact clean_top
  obtain ⟨z, hz, rfl⟩ := h he
  simpa only [gen_elim, gen_const, Nat.card_sum, Nat.card_fin, Nat.card_unique] using
    (hz.append_of_diff δ (fun i => le_m he (hδ (mem_gen _ _))) u).clean

lemma Clean.coord [Finite ι] (h : Clean H c) (ne : H ≠ ⊤)
    (eq : gen z = H) (card : Nat.card ι = c) :
    P.Coord z := by
  obtain ⟨w, hw, rfl⟩ := h ne
  exact AlgebraicGeometry.Scheme.Hom.Coord.of_same_span hw ne eq (by rw [card, Nat.card_fin])

lemma Clean.extend [Finite ι] (h : Clean C c) (ne : C ≠ ⊤)
    (hz : P.Coord z) (le : gen z ≤ C) :
    ∃ (κ : Type) (_ : Finite κ) (w : κ → P.A),
      Nat.card ι + Nat.card κ = c ∧ gen z ⊔ gen w = C ∧ P.Coord (Sum.elim z w) := by
  obtain ⟨κ, _, w, card, eq⟩ := h.extend_gen ne hz le
  exact ⟨κ, inferInstance, w, card, eq, h.coord ne ((gen_elim ..).trans eq) (by
    rw [Nat.card_sum, card])⟩

lemma Clean.diff_section (h : Clean H c) {t : P.A}
    (ht : Clean (H ⊔ van t) (c+1)) (ne : H ⊔ van t ≠ ⊤) :
    ∃ δ : P.Diff, Logs δ H ∧ δ t = 1 := by
  obtain ⟨z, _, rfl⟩ := h (proper_of_le le_sup_left ne)
  have hco : P.Coord (Sum.elim z (fun _ : Unit => t)) :=
    ht.coord ne (by rw [gen_elim, gen_const]) (by rw [Nat.card_sum, Nat.card_fin, Nat.card_unique])
  obtain ⟨δ, hd⟩ := hco.diff (Sum.elim 0 1)
  refine ⟨δ, logs_gen fun i => ?_, hd (.inr ())⟩
  rw [show δ (z i) = 0 from hd (.inl i)]
  exact Ideal.zero_mem _

open IsLocalRing in
lemma Place.neat_m (P : Place k) : Neat P.m := by
  have h : ((residue P.A).comp P.scalar).FormallySmooth := by
    let := ((residue P.A).comp P.scalar).toAlgebra
    have : Algebra.EssFiniteType k (ResidueField P.A) :=
      P.eft.comp (RingHom.FiniteType.of_surjective _ residue_surjective).essFiniteType
    exact Algebra.FormallySmooth.of_perfectField
  obtain ⟨z, hz, e⟩ := h.exists_formalCoord_ker P.formallySmooth P.eft
    residue_surjective (IsNoetherian.noetherian _)
  have eq : P.m = gen z := ker_residue.symm.trans e
  rw [eq]
  exact (Place.coord_iff.mpr hz).clean.neat

end OAI.NumberTheory.Transcendence.Resolution
end
end

end

/-!
# Order in a clean flag

On a smooth subspace, consider order along a smaller smooth center.
We work in the ambient ring, representing the subspace by
its ideal `H` and the center by `C`. Here we define the filtration,
prove differential detection by the elementary Euler identity, and
prepare to show that order is additive.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P : Place k} {H C I J : Ideal P.A} {a b : P.A} {n m : ℕ}

def fil (H C : Ideal P.A) (n : ℕ) : Ideal P.A :=
  H ⊔ C ^ n

structure Sharp (H C : Ideal P.A) (n : ℕ) (a : P.A) : Prop where
  mem : a ∈ fil H C n
  notMem : a ∉ fil H C (n+1)

structure Flag (H C : Ideal P.A) : Prop where
  left : Neat H
  right : Neat C
  le : H ≤ C


lemma le_fil : H ≤ fil H C n := le_sup_left
lemma pow_le_fil : C ^ n ≤ fil H C n := le_sup_right

lemma fil_zero : fil H C 0 = ⊤ := by simp [fil, Ideal.one_eq_top]
lemma fil_top_left : fil ⊤ C n = ⊤ := top_sup_eq _
lemma fil_top_right : fil H ⊤ n = ⊤ := by rw [fil, ← Ideal.one_eq_top, one_pow, Ideal.one_eq_top, sup_top_eq]

lemma fil_one (le : H ≤ C) : fil H C 1 = C := by rw [fil, pow_one, sup_eq_right.mpr le]
lemma Flag.fil_one (h : Flag H C) : fil H C 1 = C := Resolution.fil_one h.le

lemma fil_anti (h : n ≤ m) : fil H C m ≤ fil H C n :=
  sup_le_sup le_rfl (Ideal.pow_le_pow_right h)

lemma fil_mem_weaken (h : n ≤ m) (ha : a ∈ fil H C m) : a ∈ fil H C n := fil_anti h ha

lemma fil_le (le : H ≤ C) (hn : 0 < n) : fil H C n ≤ C :=
  (fil_anti hn).trans (fil_one le).le

lemma fil_mono (h : H ≤ I) (c : C ≤ J) : fil H C n ≤ fil I J n :=
  sup_le_sup h (Ideal.pow_right_mono c n)

lemma fil_mul : fil H C n * fil H C m ≤ fil H C (n+m) := by
  have hleft : H * (H ⊔ C ^ m) ≤ H := Ideal.mul_le_left
  have hright : C ^ n * H ≤ H := Ideal.mul_le_right
  unfold fil
  rw [Ideal.sup_mul, Ideal.mul_sup (C ^ n), pow_add]
  exact sup_le (hleft.trans le_sup_left) (sup_le (hright.trans le_sup_left) le_sup_right)

lemma mul_le_fil (hi : I ≤ fil H C n) (hj : J ≤ fil H C m) :
    I * J ≤ fil H C (n+m) :=
  (Ideal.mul_mono hi hj).trans fil_mul

lemma mul_mem_fil (ha : a ∈ fil H C n) (hb : b ∈ fil H C m) :
    a * b ∈ fil H C (n+m) :=
  fil_mul (Ideal.mul_mem_mul ha hb)

lemma power_le_fil (hi : I ≤ fil H C n) (r : ℕ) :
    I ^ r ≤ fil H C (r * n) := by
  induction r with
  | zero => rw [zero_mul, fil_zero]; exact le_top
  | succ r ih => rw [pow_succ, Nat.succ_mul]; exact mul_le_fil ih hi

lemma pow_mem_fil (ha : a ∈ fil H C n) (r : ℕ) :
    a ^ r ∈ fil H C (r * n) :=
  power_le_fil le_rfl r (Ideal.pow_mem_pow ha r)

lemma fil_succ : fil H C (n+1) = H ⊔ C * fil H C n := by
  unfold fil
  rw [pow_succ', Ideal.mul_sup, ← sup_assoc, sup_eq_left.mpr (Ideal.mul_le_right : C * H ≤ H)]

lemma map_fil {Q : Place k} (f : P.A →+* Q.A) :
    (fil H C n).map f = fil (H.map f) (C.map f) n := by
  unfold fil; rw [Ideal.map_sup, Ideal.map_pow]

lemma Logs.fil {δ : P.Diff} (h : Logs δ H)
    (ha : a ∈ fil H C (n+1)) : δ a ∈ Resolution.fil H C n := by
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp ha
  rw [map_add]
  exact Ideal.add_mem _ (le_fil (h hx)) (pow_le_fil (δ.apply_mem_pow hy))

lemma Sharp.proper (ha : Sharp H C n a) : C ≠ ⊤ := by
  intro e
  apply ha.notMem
  rw [e, fil_top_right]
  trivial

lemma sharp_zero_iff (le : H ≤ C) : Sharp H C 0 a ↔ a ∉ C := by
  constructor
  · intro h
    exact (fil_one le) ▸ h.notMem
  · intro h
    exact ⟨by rw [fil_zero]; trivial, by rw [fil_one le]; exact h⟩

lemma Neat.flag_m (h : Neat H) (ne : H ≠ ⊤) : Flag H P.m :=
  ⟨h, P.neat_m, le_m ne⟩

lemma Flag.coords (h : Flag H C) (ne : C ≠ ⊤) :
    ∃ (ι κ : Type) (_ : Finite ι) (_ : Finite κ) (z : ι → P.A) (v : κ → P.A),
      gen z = H ∧ H ⊔ gen v = C ∧ P.Coord (Sum.elim z v) := by
  obtain ⟨⟨_, hh⟩, ⟨_, hc⟩, le⟩ := h
  obtain ⟨z, hz, rfl⟩ := hh (proper_of_le le ne)
  obtain ⟨κ, _, v, _, he, he'⟩ := hc.extend ne hz le
  exact ⟨_,_,inferInstance,inferInstance,z,v,rfl,he,he'⟩

lemma fil_gen_induction {ι : Type} {v : ι → P.A} (he : H ⊔ gen v = C) {p : P.A → Prop}
    (base : ∀ x ∈ H, p x) (step : ∀ i x, x ∈ fil H C n → p (v i * x))
    (add : ∀ x y, p x → p y → p (x+y))
    (ha : a ∈ fil H C (n+1)) : p a := by
  rw [fil_succ] at ha
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp ha
  refine add _ _ (base x hx) ?_
  refine Submodule.smul_induction_on hy ?_ add
  intro r hr t ht
  rw [← he] at hr
  obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hr
  rw [smul_eq_mul, add_mul]
  refine add _ _ (base _ (H.mul_mem_right _ hu)) ?_
  revert t
  refine gen_induction (p := fun w => ∀ t ∈ fil H C n, p (w*t)) step ?_ ?_ ?_ hw
  · intro t _
    rw [zero_mul]
    exact base _ (H.zero_mem)
  · intro a b ha hb t ht
    rw [add_mul]
    exact add _ _ (ha t ht) (hb t ht)
  · intro a b _ hb t ht
    rw [mul_comm a, mul_assoc]
    exact hb _ (Ideal.mul_mem_left _ _ ht)

/-! ## Euler's identity -/

lemma euler {ι : Type} {v : ι → P.A} (he : H ⊔ gen v = C)
    (E : P.Diff) (hl : Logs E H) (hE : ∀ x, E x ∈ C) (hv : ∀ i, E (v i) = v i)
    (ha : a ∈ fil H C n) :
    E a - n*a ∈ fil H C (n+1) := by
  have le : H ≤ C := le_sup_left.trans he.le
  induction n generalizing a with
  | zero => simpa only [Nat.cast_zero, zero_mul, sub_zero, fil_one le] using hE a
  | succ n ih =>
    refine fil_gen_induction he (p := fun a => E a - ((n+1 : ℕ) : P.A) * a ∈ fil H C (n+1+1))
      ?_ ?_ ?_ ha
    · intro x hx
      exact le_fil (H.sub_mem (hl hx) (H.mul_mem_left _ hx))
    · intro i x hx
      have : E (v i * x) - ((n+1 : ℕ) : P.A) * (v i * x) = (E x - n*x) * v i := by
        rw [E.mul, hv]
        push_cast; ring
      rw [this]
      refine mul_mem_fil (ih hx) ?_
      rw [fil_one le, ← he]
      exact Submodule.mem_sup_right (mem_gen v i)
    · intro x y hx hy
      rw [map_add, mul_add, add_sub_add_comm]
      exact Ideal.add_mem _ hx hy

/-- Differential detection of symbols, using the Euler field. -/
lemma Flag.detect (h : Flag H C) (ha : Sharp H C (n+1) a) :
    ∃ δ : P.Diff, Logs δ H ∧ Sharp H C n (δ a) := by
  classical
  by_contra! bad
  obtain ⟨ι, κ, _, _, z, v, rfl, he, hv⟩ := h.coords ha.proper
  let := Fintype.ofFinite κ
  choose d hd using fun i : κ => hv.diff (Sum.elim 0 (fun j => if i = j then 1 else 0))
  have dl (i) : Logs (d i) (gen z) :=
    logs_gen fun j => by rw [show (d i) (z j) = 0 from hd i (.inl j)]; exact Ideal.zero_mem _
  have vc (i) : v i ∈ C := he ▸ Submodule.mem_sup_right (mem_gen v i)
  let E : P.Diff := ∑ i, v i • d i
  have eq (x) : E x = ∑ i, v i * d i x := by simp [E]
  have ea : E a ∈ fil (gen z) C (n+1+1) := by
    rw [eq]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [mul_comm]
    refine mul_mem_fil ?_ (by rw [h.fil_one]; exact vc i)
    by_contra hn
    exact bad _ (dl i) ⟨(dl i).fil ha.mem, hn⟩
  apply ha.notMem
  apply (Ideal.unit_mul_mem_iff_mem _ (P.isUnit_cast (Nat.succ_ne_zero n))).mp
  suffices E a - ((n+1 : ℕ) : P.A) * a ∈ fil (gen z) C (n+1+1) by
    simpa using Ideal.sub_mem _ ea this
  refine euler he E ?_ ?_ ?_ ha.mem
  · intro x hx; rw [eq]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (dl i hx)
  · intro x; rw [eq]
    exact C.sum_mem fun i _ => C.mul_mem_right _ (vc i)
  · intro j
    have this (i) : d i (v j) = if i = j then 1 else 0 := hd i (.inr j)
    simp [eq, this]

/-! ## Products

Very roughly, a symbol killed in a product can be squared so as to
kill a derivative of the other factor, whose degree is lower.
Iterating, some power kills a nonzero scalar, so must vanish
(we check multiplication by scalars separately). This reduces to
excluding nilpotents, which we also do by induction.
-/

private lemma scalar_mul (h : Flag H C) (hc : C.IsPrime)
    (ha : a ∉ C) (hb : Sharp H C n b) :
    Sharp H C n (a*b) := by
  induction n generalizing b with
  | zero =>
    rw [sharp_zero_iff h.le] at *
    exact fun hm => (hc.mem_or_mem hm).elim ha hb
  | succ n ih =>
    refine ⟨Ideal.mul_mem_left _ _ hb.mem, fun hm => ?_⟩
    obtain ⟨δ, hl, hd⟩ := h.detect hb
    apply (ih hd).notMem
    have := hl.fil hm
    rwa [δ.mul, Ideal.add_mem_iff_left _ (Ideal.mul_mem_right _ _ hb.mem)] at this

private def reduced_sym (H C : Ideal P.A) (n : ℕ) (a : P.A) : Prop :=
  ∀ r, Sharp H C (r*n) (a^r)

private lemma reduced_mul (h : Flag H C) (hc : C.IsPrime)
    (hr : reduced_sym H C n a) (hb : Sharp H C m b) :
    Sharp H C (n+m) (a*b) := by
  have ha : Sharp H C n a := by simpa only [one_mul, pow_one] using hr 1
  induction m generalizing a b n with
  | zero =>
    rw [add_zero, mul_comm]
    exact scalar_mul h hc ((sharp_zero_iff h.le).mp hb) ha
  | succ m ih =>
    cases n with
    | zero =>
      rw [zero_add]
      exact scalar_mul h hc ((sharp_zero_iff h.le).mp ha) hb
    | succ n =>
      refine ⟨mul_mem_fil ha.mem hb.mem, fun hm => ?_⟩
      obtain ⟨δ, hl, hd⟩ := h.detect hb
      have hr' : reduced_sym H C (2*(n+1)) (a^2) := by
        intro r; rw [← pow_mul, ← mul_assoc, mul_comm r 2]; exact hr _
      apply (ih hr' hd (hr 2)).notMem
      have e : a^2 * δ b = a * δ (a*b) - a*b*δ a := by rw [δ.mul]; ring
      rw [e]
      apply Ideal.sub_mem
      · exact fil_mem_weaken (by omega) (mul_mem_fil ha.mem (hl.fil hm))
      · exact fil_mem_weaken (by omega) (mul_mem_fil hm (hl.fil ha.mem))

private lemma reduced_of_sharp (h : Flag H C) (hc : C.IsPrime)
    (ha : Sharp H C n a) :
    reduced_sym H C n a := by
  induction n generalizing a with
  | zero =>
    intro r
    rw [mul_zero, sharp_zero_iff h.le]
    exact fun hm => ((sharp_zero_iff h.le).mp ha) (hc.mem_of_pow_mem _ hm)
  | succ n ih =>
    obtain ⟨δ, hl, hd⟩ := h.detect ha
    intro r
    induction r with
    | zero =>
      rw [zero_mul, pow_zero, sharp_zero_iff h.le]
      exact fun hm => hc.ne_top (C.eq_top_iff_one.mpr hm)
    | succ r hr =>
      refine ⟨pow_mem_fil ha.mem _, fun hm => ?_⟩
      apply (reduced_mul h hc (ih hd) hr).notMem
      have hmem := hl.fil hm
      rwa [δ.pow_step, mul_assoc, Ideal.unit_mul_mem_iff_mem _ (P.isUnit_cast (Nat.succ_ne_zero r)),
        mul_comm _ (δ a), show (r+1)*(n+1) = n + r*(n+1) + 1 by ring] at hmem

private lemma sharp_product (h : Flag H C) (hc : C.IsPrime)
    (ha : Sharp H C n a) (hb : Sharp H C m b) :
    Sharp H C (n+m) (a*b) :=
  reduced_mul h hc (reduced_of_sharp h hc ha) hb

/-! ## Separation and primality -/

lemma fil_sep (ne : C ≠ ⊤) (ha : ∀ n, a ∈ fil H C n) : a ∈ H := by
  by_cases he : H = ⊤
  · rw [he]; trivial
  have : Nontrivial (P.A ⧸ H) := Ideal.Quotient.nontrivial_iff.mpr he
  have : IsLocalRing (P.A ⧸ H) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mk H) := .of_surjective _ Ideal.Quotient.mk_surjective
  have hp : C.map (Ideal.Quotient.mk H) ≠ ⊤ :=
    proper_of_le ((Ideal.map_mono (le_m ne)).trans (IsLocalRing.map_maximalIdeal_le _))
      (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing _ hp]
  refine Ideal.mem_iInf.mpr fun n => ?_
  have := Ideal.mem_map_of_mem (Ideal.Quotient.mk H) (ha n)
  rwa [fil, Ideal.map_sup, Ideal.map_quotient_self, Ideal.map_pow, bot_sup_eq] at this

lemma exists_sharp (ne : C ≠ ⊤) (ha : a ∉ H) : ∃ n, Sharp H C n a := by
  by_contra! hn
  apply ha
  apply fil_sep ne
  intro n
  induction n with
  | zero => rw [fil_zero]; trivial
  | succ n ih => by_contra hm; exact hn n ⟨ih, hm⟩

lemma Neat.isPrime (h : Neat H) (ne : H ≠ ⊤) : H.IsPrime := by
  refine ⟨ne, fun {a b} hm => ?_⟩
  by_contra! hn
  obtain ⟨n, ha⟩ := exists_sharp P.proper hn.1
  obtain ⟨m, hb⟩ := exists_sharp P.proper hn.2
  exact (sharp_product (h.flag_m ne) inferInstance ha hb).notMem (le_fil hm)

instance : IsDomain P.A := by
  have h : (⊥ : Ideal P.A).IsPrime := neat_bot.isPrime bot_ne_top
  have : NoZeroDivisors P.A := ⟨fun {_ _} => h.mem_or_mem⟩
  exact NoZeroDivisors.to_isDomain _

lemma Flag.product (h : Flag H C) (ha : Sharp H C n a) (hb : Sharp H C m b) :
    Sharp H C (n+m) (a*b) :=
  sharp_product h (h.right.isPrime ha.proper) ha hb

lemma Flag.pow (h : Flag H C) (ha : Sharp H C n a) (r : ℕ) :
    Sharp H C (r*n) (a^r) :=
  reduced_of_sharp h (h.right.isPrime ha.proper) ha r

/-! ## Order of an ideal -/

/-- Exact order `n`. -/
structure Grade (H C : Ideal P.A) (n : ℕ) (I : Ideal P.A) : Prop where
  le : I ≤ fil H C n
  not_le : ¬ I ≤ fil H C (n+1)

lemma Grade.exists_sharp (g : Grade H C n I) :
    ∃ a ∈ I, Sharp H C n a := by
  by_contra! hn
  apply g.not_le
  intro x hx
  by_contra hx'
  exact hn x hx ⟨g.le hx, hx'⟩

lemma Sharp.grade (ha : Sharp H C n a) (hi : I ≤ fil H C n) (hm : a ∈ I) :
    Grade H C n I :=
  ⟨hi, fun h => ha.notMem (h hm)⟩

lemma Grade.le_fil_iff (g : Grade H C n I) :
    I ≤ fil H C m ↔ m ≤ n :=
  ⟨fun h => not_lt.mp fun hn => g.not_le (h.trans (fil_anti hn)),
    fun h => g.le.trans (fil_anti h)⟩

lemma Grade.unique (g : Grade H C n I) (g' : Grade H C m I) : n = m :=
  (g'.le_fil_iff.mp g.le).antisymm (g.le_fil_iff.mp g'.le)

lemma Grade.not_le_left (g : Grade H C n I) : ¬ I ≤ H :=
  fun h => g.not_le (h.trans le_fil)

lemma Grade.sup_left (g : Grade H C n I) : Grade H C n (H ⊔ I) :=
  ⟨sup_le le_fil g.le, fun h => g.not_le (le_sup_right.trans h)⟩

lemma grade_van : Grade H C n (van a) ↔ Sharp H C n a :=
  ⟨fun g => ⟨van_le.mp g.le, mt van_le.mpr g.not_le⟩, fun h =>
    h.grade (van_le.mpr h.mem) (mem_van _)⟩

lemma grade_zero_iff (le : H ≤ C) : Grade H C 0 I ↔ ¬ I ≤ C := by
  conv_rhs => rw [← fil_one le]
  exact ⟨Grade.not_le, fun h => ⟨by rw [fil_zero]; exact le_top, h⟩⟩

lemma grade_top (le : H ≤ C) (ne : C ≠ ⊤) : Grade H C 0 ⊤ :=
  (grade_zero_iff le).mpr (mt top_unique ne)

lemma exists_grade (ne : C ≠ ⊤) (hn : ¬ I ≤ H) : ∃ n, Grade H C n I := by
  by_contra! bad
  have le (n) : I ≤ fil H C n := by
    induction n with
    | zero => rw [fil_zero]; exact le_top
    | succ n ih => by_contra hi; exact bad n ⟨ih, hi⟩
  exact hn fun a ha => fil_sep ne fun n => le n ha

lemma exists_grade_of_not_le (hi : ¬ I ≤ fil H C n) :
    ∃ m < n, Grade H C m I := by
  have ne : C ≠ ⊤ := fun e => hi (by rw [e, fil_top_right]; exact le_top)
  obtain ⟨m, g⟩ := exists_grade ne (show ¬ I ≤ H from fun h => hi (h.trans le_fil))
  exact ⟨m, not_le.mp (mt g.le_fil_iff.mpr hi), g⟩

lemma Grade.mul (g : Grade H C n I) (h : Flag H C) (g' : Grade H C m J) :
    Grade H C (n+m) (I*J) := by
  obtain ⟨a, ha, hs⟩ := g.exists_sharp
  obtain ⟨b, hb, ht⟩ := g'.exists_sharp
  exact (h.product hs ht).grade (mul_le_fil g.le g'.le) (Ideal.mul_mem_mul ha hb)

lemma Grade.pow (g : Grade H C n I) (h : Flag H C) (r : ℕ) :
    Grade H C (r*n) (I^r) := by
  obtain ⟨a, ha, hs⟩ := g.exists_sharp
  exact (h.pow hs r).grade (power_le_fil g.le r) (Ideal.pow_mem_pow ha r)

lemma Flag.pow_le_iff (h : Flag H C) {r : ℕ} (hr : 0 < r) :
    I ^ r ≤ fil H C (r*n) ↔ I ≤ fil H C n := by
  refine ⟨fun hi => ?_, fun hi => power_le_fil hi _⟩
  by_contra hn
  obtain ⟨m, hm, g⟩ := exists_grade_of_not_le hn
  exact not_lt_of_ge ((g.pow h r).le_fil_iff.mp hi) (Nat.mul_lt_mul_of_pos_left hm hr)

lemma Grade.mul_le_iff (g : Grade H C n I) (h : Flag H C) :
    I * J ≤ fil H C m ↔ J ≤ fil H C (m-n) := by
  constructor
  · intro hi
    by_contra hn
    obtain ⟨r, hr, g'⟩ := exists_grade_of_not_le hn
    have := (g.mul h g').le_fil_iff.mp hi
    omega
  · intro hj
    exact (mul_le_fil g.le hj).trans (fil_anti (by omega))

/-! ## Order one -/

lemma sharp_one_of_diff (le : H ≤ C) (ha : a ∈ C)
    {δ : P.Diff} (hl : Logs δ H) (hd : δ a ∉ C) :
    Sharp H C 1 a := by
  refine ⟨by rw [fil_one le]; exact ha, fun hn => hd ?_⟩
  have := hl.fil hn
  rwa [fil_one le] at this

lemma Clean.sharp_section {c : ℕ} (h : Clean H c)
    (hs : Clean (H ⊔ van a) (c+1)) (le : H ≤ C) (ne : C ≠ ⊤) (ha : a ∈ C) :
    Sharp H C 1 a := by
  obtain ⟨δ, hl, hd⟩ := h.diff_section hs (proper_of_le (sup_le le (van_le.mpr ha)) ne)
  refine sharp_one_of_diff le ha hl ?_
  rw [hd]
  exact mt C.eq_top_iff_one.mpr ne

lemma Clean.of_sharp_one {c : ℕ} (h : Clean H c) (hs : Sharp H P.m 1 a) :
    Clean (H ⊔ van a) (c+1) := by
  by_cases he : H = ⊤
  · rw [he, top_sup_eq]; exact clean_top
  obtain ⟨δ, hl, hd⟩ := (h.neat.flag_m he).detect hs
  apply h.section_of_diff _ hl
  exact not_not.mp ((sharp_zero_iff (le_m he)).mp hd)

lemma Clean.section_iff {c : ℕ} (h : Clean H c) (ne : H ≠ ⊤) :
    Clean (H ⊔ van a) (c+1) ↔ a ∉ fil H P.m 2 := by
  constructor
  · intro hs ha
    exact (h.sharp_section hs (le_m ne) P.proper (fil_le (le_m ne) (by decide) ha)).notMem ha
  · intro ha
    by_cases he : IsUnit a
    · rw [van_eq_top.mpr he, sup_top_eq]; exact clean_top
    exact h.of_sharp_one ⟨by rw [fil_one (le_m ne)]; exact he, ha⟩

lemma Flag.grade_one (h : Flag H I) (hlt : H ≠ I) (le : I ≤ C) (ne : C ≠ ⊤) :
    Grade H C 1 I := by
  have hf : I ≤ fil H C 1 := by rw [Resolution.fil_one (h.le.trans le)]; exact le
  obtain ⟨ι, κ, _, _, z, v, rfl, he, hv⟩ := h.coords (proper_of_le le ne)
  cases isEmpty_or_nonempty κ with
  | inl _ =>
    rw [gen_empty v, sup_bot_eq] at he
    exact (hlt he).elim
  | inr hk =>
    obtain ⟨j⟩ := hk
    have hvj : v j ∈ I := he ▸ Submodule.mem_sup_right (mem_gen v j)
    obtain ⟨δ, hd⟩ := hv.diff (Sum.elim 0 1)
    have hl := logs_gen (z := z) (δ := δ) fun i => by
      rw [show δ (z i) = 0 from hd (.inl i)]
      exact Ideal.zero_mem _
    refine (sharp_one_of_diff (h.le.trans le) (le hvj) hl ?_).grade hf hvj
    rw [show δ (v j) = 1 from hd (.inr j)]
    exact mt C.eq_top_iff_one.mpr ne

end OAI.NumberTheory.Transcendence.Resolution
