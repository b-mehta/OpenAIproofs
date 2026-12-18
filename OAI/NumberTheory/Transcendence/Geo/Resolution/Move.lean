module

public import OAI.NumberTheory.Transcendence.Geo.Resolution.Filtration
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Colon

section
-- merged from OAI.NumberTheory.Transcendence.Geo.Resolution.Modulo

/-!
# Calculation modulo an ideal

Congruence of ideals after adding another (`Same`), and Cartier
ideals on a subspace (`Cuts`). We will use these to organize the
arithmetic of controlled transforms and monomial factors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {R : Type} [CommRing R] {H G I J I' J' : Ideal R}

def Same (H I J : Ideal R) : Prop := H ⊔ I = H ⊔ J

namespace Same

@[refl] lemma refl : Same H I I := rfl
@[symm] lemma symm (e : Same H I J) : Same H J I := Eq.symm e
lemma trans (e : Same H I J) (e' : Same H J I') : Same H I I' := Eq.trans e e'

lemma of_eq (e : I = J) : Same H I J := by rw [e]

lemma mono (e : Same H I J) (h : H ≤ G) : Same G I J := by
  unfold Same at *
  rw [← sup_eq_left.mpr h, sup_assoc, sup_assoc, e]

lemma le_iff (e : Same H I J) (h : H ≤ G) : I ≤ G ↔ J ≤ G := by
  simpa [sup_le_iff, h] using Iff.of_eq (congrArg (· ≤ G) e)

lemma le (e : Same H I J) : I ≤ H ⊔ J := le_sup_right.trans (Eq.le e)

lemma of_le (h : I ≤ H ⊔ J) (h' : J ≤ H ⊔ I) : Same H I J :=
  le_antisymm (sup_le le_sup_left h) (sup_le le_sup_left h')


lemma add_left : Same H I (H ⊔ I) := of_le
  (le_sup_right.trans le_sup_right) le_rfl

lemma eq (e : Same H I J) (h : H ≤ I) (h' : H ≤ J) : I = J := by
  unfold Same at e
  rwa [sup_eq_right.mpr h, sup_eq_right.mpr h'] at e

lemma bot (e : Same ⊥ I J) : I = J := e.eq bot_le bot_le

lemma sup (e : Same H I J) (e' : Same H I' J') : Same H (I ⊔ I') (J ⊔ J') := by
  unfold Same at *
  rw [← sup_assoc, e, sup_right_comm H J, e', sup_right_comm H J', sup_assoc]

lemma mul_right (e : Same H I J) (I' : Ideal R) : Same H (I*I') (J*I') := by
  have := congrArg (fun K => H ⊔ K*I') e
  simpa only [Same, Ideal.sup_mul, ← sup_assoc,
    sup_eq_left.mpr (Ideal.mul_le_left : H*I' ≤ H)] using this

lemma mul_left (e : Same H I J) (I' : Ideal R) : Same H (I'*I) (I'*J) := by
  rw [mul_comm, mul_comm I']; exact e.mul_right _

lemma mul (e : Same H I J) (e' : Same H I' J') : Same H (I*I') (J*J') :=
  (e.mul_right _).trans (e'.mul_left _)

lemma pow (e : Same H I J) (n : ℕ) : Same H (I^n) (J^n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]
  | succ _ ih => rw [pow_succ, pow_succ]; exact ih.mul e

lemma map {S : Type} [CommRing S] (e : Same H I J) (f : R →+* S) :
    Same (H.map f) (I.map f) (J.map f) := by
  unfold Same at *
  rw [← Ideal.map_sup, ← Ideal.map_sup, e]

section

variable {P : Place k} {H I J C : Ideal P.A} {n : ℕ}

lemma fil_iff (e : Same H I J) : I ≤ fil H C n ↔ J ≤ fil H C n :=
  e.le_iff le_fil

end

end Same

variable {E : Ideal R} {a t : R}

/-- An ambient principal ideal that cuts out a divisor modulo H. -/
def Cuts (H E : Ideal R) : Prop :=
  (∃ e, van e = E) ∧ H.quotBy E ≤ H

lemma mem_quotBy_van : a ∈ I.quotBy (van t) ↔ t * a ∈ I := by
  rw [van, Ideal.mem_quotBy_span_singleton, mul_comm]

lemma mem_van_mul : a ∈ van t * I ↔ ∃ x ∈ I, t * x = a :=
  Ideal.mem_span_singleton_mul

lemma factor_van (h : I ≤ H ⊔ van t) :
    Same H I (van t * (H ⊔ I).quotBy (van t)) := by
  refine Same.of_le ?_ (by rw [mul_comm]; exact Ideal.quotBy_mul_le)
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (h hx)
  obtain ⟨c, rfl⟩ := mem_van_iff.mp hb
  refine Submodule.mem_sup.mpr
    ⟨_, ha, _, mem_van_mul.mpr ⟨c, mem_quotBy_van.mpr ?_, rfl⟩, rfl⟩
  exact ((H ⊔ I).add_mem_iff_right (Submodule.mem_sup_left ha)).mp (Submodule.mem_sup_right hx)

namespace Cuts

lemma of_van (h : ∀ x, t * x ∈ H → x ∈ H) : Cuts H (van t) :=
  ⟨⟨_, rfl⟩, fun x hx => h x (mem_quotBy_van.mp hx)⟩

lemma of_prime (he : ∃ t, van t = E)
    (hp : H ≠ ⊤ → H.IsPrime) (hn : H ≠ ⊤ → ¬ E ≤ H) : Cuts H E := by
  obtain ⟨t, rfl⟩ := he
  apply of_van
  by_cases ne : H = ⊤
  · subst H; exact fun _ _ => trivial
  exact fun _ hx => ((hp ne).mem_or_mem hx).resolve_left (mt van_le.mpr (hn ne))

lemma exists_generator (h : Cuts H E) : ∃ t, van t = E := h.1

lemma cancel_mem (h : Cuts H E) (e : van t = E) (ha : t * a ∈ H) : a ∈ H := by
  subst E; exact h.2 (mem_quotBy_van.mpr ha)

lemma mul_mem_iff (h : Cuts H E) (e : van t = E) :
    t*a ∈ H ⊔ E*I ↔ a ∈ H ⊔ I := by
  subst E
  constructor
  · intro ha
    obtain ⟨x, hx, y, hy, eq⟩ := Submodule.mem_sup.mp ha
    obtain ⟨z, hz, rfl⟩ := mem_van_mul.mp hy
    refine Submodule.mem_sup.mpr
      ⟨a-z, h.cancel_mem rfl ?_, z, hz, sub_add_cancel _ _⟩
    rwa [mul_sub, ← eq, add_sub_cancel_right]
  · intro ha
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp ha
    exact Submodule.mem_sup.mpr ⟨t*x, H.mul_mem_left _ hx, t*y,
      mem_van_mul.mpr ⟨y, hy, rfl⟩, (mul_add ..).symm⟩

lemma factor (h : Cuts H E) (hi : I ≤ H ⊔ E) : Same H I (E * (H ⊔ I).quotBy E) := by
  obtain ⟨t, rfl⟩ := h.1; exact factor_van hi

lemma quot_mul (h : Cuts H E) (I : Ideal R) : (H ⊔ E*I).quotBy E = H ⊔ I := by
  obtain ⟨t, rfl⟩ := h.1
  exact Ideal.ext fun _ => mem_quotBy_van.trans (h.mul_mem_iff rfl)

lemma cancel_le (h : Cuts H E) (hi : E * I ≤ H ⊔ E * J) : I ≤ H ⊔ J := by
  rw [← h.quot_mul, Ideal.le_quotBy_iff, mul_comm I]
  exact hi

lemma cancel (h : Cuts H E) (e : Same H (E*I) (E*J)) : Same H I J :=
  Same.of_le (h.cancel_le e.le) (h.cancel_le e.symm.le)

lemma cancel_eq (h : Cuts ⊥ E) (e : E*I = E*J) : I = J :=
  (h.cancel (Same.of_eq e)).bot

lemma mul (h : Cuts H I) (h' : Cuts H J) : Cuts H (I*J) := by
  obtain ⟨x, rfl⟩ := h.1
  obtain ⟨y, rfl⟩ := h'.1
  rw [← van_mul]
  apply of_van
  intro a ha
  rw [mul_assoc] at ha
  exact h'.cancel_mem rfl (h.cancel_mem rfl ha)

lemma top : Cuts H ⊤ := by
  rw [← van_one]; apply of_van; simp

lemma one : Cuts H 1 := by rw [Ideal.one_eq_top]; exact top

lemma pow (h : Cuts H E) (n : ℕ) : Cuts H (E^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma prod {ι : Type} (s : Finset ι) (I : ι → Ideal R) (h : ∀ i ∈ s, Cuts H (I i)) :
    Cuts H (∏ i ∈ s, I i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Cuts

lemma Clean.cuts {P : Place k} {H E : Ideal P.A} {c : ℕ}
    (h : Clean H c) (he : Clean E 1) (hs : Clean (H ⊔ E) (c+1)) :
    Cuts H E := by
  refine Cuts.of_prime he.exists_generator h.neat.isPrime fun ne le => ?_
  rw [sup_eq_left.mpr le] at hs
  exact Nat.succ_ne_self _ (hs.codim_unique h ne)

lemma Clean.cuts_bot {P : Place k} {E : Ideal P.A} (he : Clean E 1) :
    Cuts ⊥ E :=
  clean_bot.cuts he (by rw [bot_sup_eq]; exact he)

end OAI.NumberTheory.Transcendence.Resolution
end
end

end

/-!
# Local moves

A single permissible modification of the ambient space,
as seen between two places. For testing purposes this can
also be passive (`C = ⊤`), increasing dimension or localizing.

Here we study the strict transform (`strict`) of a subspace
containing the center and the way clean flags transform.
Compatibility with a given resolution problem will be
additional conditions on the center, not baked into `Move`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

structure Move (P Q : Place k) where
  C : Ideal P.A
  φ : P.A →+* Q.A
  neat : Neat C
  scalar : φ.comp P.scalar = Q.scalar
  passive : C = ⊤ → ∀ {ι : Type} [Finite ι] {z}, P.Coord z → Q.Coord (φ ∘ z : ι → Q.A)
  isLocal : C ≠ ⊤ → IsLocalHom φ
  changeCoord : C ≠ ⊤ → ∀ {ι κ : Type} [Finite ι] [Finite κ]
    {z : ι → P.A} {w : κ → P.A}, P.Coord (Sum.elim z w) → gen z = C →
    ∃ (i : ι) (v : ι → Q.A),
      Q.Coord (Sum.elim v (φ ∘ w)) ∧ van (v i) = C.map φ ∧ φ (z i) = v i ∧
      ∀ j, j ≠ i → φ (z j) = v i * v j

namespace Move

variable {P Q : Place k} (s : Move P Q)
  {H I J K : Ideal P.A} {c d : ℕ}

def E : Ideal Q.A := s.C.map s.φ

def strict (H : Ideal P.A) : Ideal Q.A :=
  (H.map s.φ).quotBy s.E


lemma E_passive (h : s.C = ⊤) : s.E = ⊤ := by rw [E, h, Ideal.map_top]

lemma map_proper [IsLocalHom s.φ] (ne : I ≠ ⊤) : I.map s.φ ≠ ⊤ :=
  le_m_iff.mp ((Ideal.map_mono (le_m ne)).trans (IsLocalRing.map_maximalIdeal_le _))

lemma E_proper (h : s.C ≠ ⊤) : s.E ≠ ⊤ :=
  letI := s.isLocal h
  s.map_proper h

lemma clean_E : Clean s.E 1 := by
  by_cases h : s.C = ⊤
  · rw [s.E_passive h]; exact clean_top
  obtain ⟨_, hc⟩ := s.neat
  obtain ⟨z, hz, e⟩ := hc h
  obtain ⟨_, hw⟩ := hz.exists_chart
  obtain ⟨i, v, hv, eq, _, _⟩ := s.changeCoord h hw.coord e
  have hi : Q.Coord (fun _ : Unit => v i) :=
    hv.left.restrict (Function.injective_of_subsingleton (fun _ : Unit => i))
  rw [E, ← eq, ← gen_const (ι := Unit)]
  simpa only [Nat.card_unique] using hi.clean

lemma cuts_E : Cuts ⊥ s.E := s.clean_E.cuts_bot

lemma exists_generator : ∃ e, van e = s.E := s.clean_E.exists_generator

lemma strict_passive (h : s.C = ⊤) : s.strict H = H.map s.φ := by
  rw [strict, s.E_passive h, Ideal.quotBy_top]

lemma map_le_strict : H.map s.φ ≤ s.strict H := Ideal.le_quotBy

lemma strict_mono (h : H ≤ I) : s.strict H ≤ s.strict I :=
  Ideal.quotBy_mono (Ideal.map_mono h) le_rfl

lemma map_eq (le : H ≤ s.C) : H.map s.φ = s.E * s.strict H := by
  have := (s.cuts_E.factor ((Ideal.map_mono (f := s.φ) le).trans le_sup_right)).bot
  rwa [bot_sup_eq] at this

lemma strict_center : s.strict s.C = ⊤ := by
  apply s.cuts_E.cancel_eq
  rw [← s.map_eq le_rfl, Ideal.mul_top]; rfl

lemma strict_bot : s.strict ⊥ = ⊥ := by
  apply s.cuts_E.cancel_eq
  rw [← s.map_eq bot_le, Ideal.map_bot]
  simp

lemma strict_top : s.strict ⊤ = ⊤ :=
  top_unique (s.strict_center.ge.trans (s.strict_mono le_top))

lemma proper_of_strict (hne : s.strict H ≠ ⊤) : H ≠ ⊤ :=
  fun e => hne (e ▸ s.strict_top)

lemma strict_sup (hi : I ≤ s.C) (hj : J ≤ s.C) :
    s.strict (I ⊔ J) = s.strict I ⊔ s.strict J := by
  apply s.cuts_E.cancel_eq
  rw [← s.map_eq (sup_le hi hj), Ideal.map_sup, Ideal.mul_sup, ← s.map_eq hi, ← s.map_eq hj]

lemma strict_van {t : P.A} {e t' : Q.A} (ht : t ∈ s.C) (he : van e = s.E)
    (eq : s.φ t = e * t') : s.strict (van t) = van t' := by
  apply s.cuts_E.cancel_eq
  rw [← s.map_eq (van_le.mpr ht), map_van, eq, van_mul, he]

lemma exists_ratio {t : P.A} (ht : t ∈ s.C) {e : Q.A} (he : van e = s.E) :
    ∃ t', s.φ t = e*t' :=
  mem_van_iff.mp (by rw [he]; exact Ideal.mem_map_of_mem _ ht)

lemma strict_gen {ι : Type} {z : ι → P.A} (le : gen z ≤ s.C)
    {e : Q.A} (he : van e = s.E) {v : ι → Q.A}
    (eq : ∀ i, s.φ (z i) = e * v i) :
    s.strict (gen z) = gen v := by
  apply s.cuts_E.cancel_eq
  rw [← s.map_eq le, map_gen, ← he]
  apply le_antisymm
  · apply gen_le.mpr
    intro i
    rw [Function.comp_apply, eq]
    exact Ideal.mul_mem_mul (mem_van _) (mem_gen v i)
  · rw [mul_comm, ← Ideal.le_quotBy_iff]
    refine gen_le.mpr fun i => mem_quotBy_van.mpr ?_
    rw [← eq]
    exact mem_gen (s.φ ∘ z) i

lemma passive_clean (hs : s.C = ⊤) (h : Clean H c) : Clean (H.map s.φ) c := by
  by_cases he : H = ⊤
  · rw [he, Ideal.map_top]; exact clean_top
  obtain ⟨z, hz, rfl⟩ := h he
  rw [map_gen]; exact (s.passive hs hz).clean_fin

private lemma coord_pick {ι κ τ : Type} {v : ι ⊕ κ → Q.A} {w : τ → Q.A}
    (h : Q.Coord (Sum.elim v w)) (i : κ) :
    Q.Coord (Sum.elim (Sum.elim (v ∘ Sum.inl) w) (fun _ : Unit => v (.inr i))) := by
  let f : (ι ⊕ τ) ⊕ Unit → (ι ⊕ κ) ⊕ τ :=
    Sum.elim (Sum.elim (fun x => .inl (.inl x)) Sum.inr)
      (fun _ => .inl (.inr i))
  have inj : Function.Injective f := by
    rintro ((_|_)|⟨⟩) ((_|_)|⟨⟩) <;> simp [f]
  convert h.restrict inj using 1
  funext x
  rcases x with ((_|_)|⟨⟩) <;> rfl

/-- Strict transform of a subspace containing the center,
together with transversal parameters and the exceptional divisor. -/
lemma transverse {r : ℕ} (hc : Clean s.C r) (le : H ≤ s.C)
    (h : Clean H c) (j : Clean J d)
    (hj : Clean (H ⊔ J) (c+d)) (cj : Clean (s.C ⊔ J) (r+d)) :
    Clean (s.strict H ⊔ J.map s.φ) (c+d) ∧
      Clean ((s.strict H ⊔ J.map s.φ) ⊔ s.E) (c+d+1) := by
  by_cases hs : s.C = ⊤
  · rw [s.strict_passive hs, ← Ideal.map_sup, s.E_passive hs, sup_top_eq]
    exact ⟨s.passive_clean hs hj, clean_top⟩
  by_cases ej : J = ⊤
  · rw [ej, Ideal.map_top, sup_top_eq, top_sup_eq]; exact ⟨clean_top, clean_top⟩
  obtain ⟨z, hz, rfl⟩ := h (proper_of_le le hs)
  obtain ⟨κ, _, t, card, eq, _⟩ := hc.extend hs hz le
  have et : gen (Sum.elim z t) = s.C := (gen_elim ..).trans eq
  obtain ⟨w, _, rfl⟩ := j ej
  have hzw : P.Coord (Sum.elim (Sum.elim z t) w) :=
    cj.coord (sup_proper hs ej) (by rw [gen_elim, et])
      (by rw [Nat.card_sum, Nat.card_sum, card, Nat.card_fin])
  obtain ⟨(i|i), v, hv, he, hi, he'⟩ := s.changeCoord hs hzw et
  · -- a defining equation of H is exceptional: strict H is empty.
    have : s.strict (gen z) = ⊤ := by
      apply s.cuts_E.cancel_eq
      rw [← s.map_eq le, Ideal.mul_top]
      refine le_antisymm (Ideal.map_mono le) ?_
      rw [E, ← he, ← hi]
      exact van_le.mpr (Ideal.mem_map_of_mem _ (mem_gen z i))
    rw [this, top_sup_eq, top_sup_eq]
    exact ⟨clean_top, clean_top⟩
  · let v' := v ∘ Sum.inl
    have ht : s.strict (gen z) = gen v' :=
      s.strict_gen le he fun i' => he' (.inl i') (by simp)
    rw [ht, map_gen, E, ← he]
    have h' := coord_pick hv i
    constructor
    · simpa only [gen_elim, Nat.card_sum, Nat.card_fin] using h'.left.clean
    · simpa only [gen_elim, gen_const, Nat.card_sum, Nat.card_fin, Nat.card_unique] using h'.clean

lemma clean_pair (h : Clean H c) (le : H ≤ s.C) :
    Clean (s.strict H) c ∧ Clean (s.strict H ⊔ s.E) (c+1) := by
  obtain ⟨_, hc⟩ := s.neat
  simpa only [Ideal.map_bot, sup_bot_eq, add_zero] using
    s.transverse hc le h clean_bot (by simpa) (by simpa)

lemma clean_strict (h : Clean H c) (le : H ≤ s.C) : Clean (s.strict H) c :=
  (s.clean_pair h le).1

lemma neat_strict (h : Neat H) (le : H ≤ s.C) : Neat (s.strict H) :=
  let ⟨_, hh⟩ := h
  (s.clean_strict hh le).neat

lemma cuts_strict (h : Neat H) (le : H ≤ s.C) : Cuts (s.strict H) s.E :=
  let ⟨_, h⟩ := h
  let ⟨h', h''⟩ := s.clean_pair h le
  h'.cuts s.clean_E h''

lemma grade_E (hs : s.C ≠ ⊤) (h : Neat H) (le : H ≤ s.C)
    (ne : s.strict H ≠ ⊤) :
    Grade (s.strict H) Q.m 1 s.E := by
  obtain ⟨_, h⟩ := h
  obtain ⟨h', h''⟩ := s.clean_pair h le
  obtain ⟨e, he⟩ := s.exists_generator
  have hm : e ∈ Q.m := le_m (s.E_proper hs) (van_le.mp he.le)
  rw [← he] at h'' ⊢
  exact grade_van.mpr (h'.sharp_section h'' (le_m ne) Q.proper hm)

/-! ## Controlled transform -/

def ctrl (H : Ideal P.A) (n : ℕ) (I : Ideal P.A) : Ideal Q.A :=
  (s.strict H ⊔ I.map s.φ).quotBy (s.E ^ n)

/-- Transformation law (doesn't require adding the subspace ideal). -/
def Carries (H : Ideal P.A) (n : ℕ) (I : Ideal P.A) (I' : Ideal Q.A) : Prop :=
  Same (s.strict H) (I.map s.φ) (s.E ^ n * I')

variable {n m : ℕ} {I' J' : Ideal Q.A}

lemma ctrl_passive (hs : s.C = ⊤) (hi : H ≤ I) :
    s.ctrl H n I = I.map s.φ := by
  rw [ctrl, s.strict_passive hs, sup_eq_right.mpr (Ideal.map_mono hi), s.E_passive hs,
    ← Ideal.one_eq_top, one_pow, Ideal.one_eq_top, Ideal.quotBy_top]

lemma le_ctrl : s.strict H ≤ s.ctrl H n I :=
  le_sup_left.trans Ideal.le_quotBy

lemma map_le_ctrl : I.map s.φ ≤ s.ctrl H n I :=
  le_sup_right.trans Ideal.le_quotBy

lemma ctrl_top : s.ctrl H n ⊤ = ⊤ :=
  top_unique ((Ideal.map_top _).ge.trans s.map_le_ctrl)

lemma ctrl_mono (hi : I ≤ J) : s.ctrl H n I ≤ s.ctrl H n J :=
  Ideal.quotBy_mono (sup_le_sup le_rfl (Ideal.map_mono hi)) le_rfl

lemma carries_ctrl (hi : I ≤ fil H s.C n) :
    s.Carries H n I (s.ctrl H n I) := by
  obtain ⟨e, he⟩ := (s.cuts_E.pow n).exists_generator
  unfold Carries ctrl
  rw [← he]
  apply factor_van
  rw [he]
  refine (Ideal.map_mono hi).trans ?_
  rw [fil, Ideal.map_sup, Ideal.map_pow]
  exact sup_le_sup s.map_le_strict le_rfl

lemma carries_strict (hi : I ≤ s.C) : s.Carries H 1 I (s.strict I) := by
  unfold Carries; rw [pow_one, s.map_eq hi]

lemma carries_map : s.Carries H 0 I (I.map s.φ) := by
  unfold Carries; rw [pow_zero, one_mul]

namespace Carries

variable {s}

lemma same (hc : s.Carries H n I I') : Same (s.strict H) (I.map s.φ) (s.E ^ n * I') := hc

lemma mono (hc : s.Carries H n I I') (h : H ≤ K) : s.Carries K n I I' :=
  hc.same.mono (s.strict_mono h)

lemma change (hc : s.Carries H n I I')
    (h : Same H I J) (h' : Same (s.strict H) I' J') :
    s.Carries H n J J' :=
  ((h.symm.map s.φ).mono s.map_le_strict).trans (hc.same.trans (h'.mul_left _))

lemma mul (hc : s.Carries H n I I') (hc' : s.Carries H m J J') :
    s.Carries H (n+m) (I*J) (I'*J') := by
  unfold Carries
  rw [Ideal.map_mul, pow_add, mul_mul_mul_comm]
  exact hc.same.mul hc'.same

lemma pow (hc : s.Carries H n I I') (r : ℕ) :
    s.Carries H (r*n) (I^r) (I'^r) := by
  unfold Carries
  rw [Ideal.map_pow, mul_comm r, pow_mul, ← mul_pow]
  exact hc.same.pow _

lemma sup (hc : s.Carries H n I I') (hc' : s.Carries H n J J') :
    s.Carries H n (I ⊔ J) (I' ⊔ J') := by
  unfold Carries
  rw [Ideal.map_sup, Ideal.mul_sup]
  exact hc.same.sup hc'.same

lemma finset_sup {ι : Type} (t : Finset ι)
    (I : ι → Ideal P.A) (I' : ι → Ideal Q.A)
    (hc : ∀ i ∈ t, s.Carries H n (I i) (I' i)) :
    s.Carries H n (t.sup I) (t.sup I') := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Carries, Same]
  | insert i t hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact (hc i (by simp)).sup (ih fun j hj => hc j (Finset.mem_insert_of_mem hj))

lemma ctrl_eq (hc : s.Carries H n I I') (h : Neat H) (le : H ≤ s.C) :
    s.ctrl H n I = s.strict H ⊔ I' := by
  unfold Carries Same at hc
  rw [ctrl, hc, ((s.cuts_strict h le).pow n).quot_mul]

lemma drop (hc : s.Carries H n I I') (hm : m ≤ n) :
    s.Carries H m I (s.E ^ (n-m) * I') := by
  unfold Carries
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hm]
  exact hc

end Carries

/-! ## Compatibility with clean orders -/

/-- Transform a center bound along an intermediate smooth ideal. -/
lemma ctrl_le_fil (h : Neat H) (le : H ≤ s.C)
    (hj : J ≤ s.C) (hi : I ≤ fil H J n) :
    s.ctrl H n I ≤ fil (s.strict H) (s.strict J) n := by
  have hc : s.Carries H n (fil H J n) (s.strict J ^ n) := by
    rw [fil]
    apply Carries.change (I := J ^ n) (I' := s.strict J ^ n)
    · simpa only [mul_one] using (s.carries_strict (H := H) hj).pow n
    · exact Same.add_left
    · rfl
  exact (s.ctrl_mono hi).trans (hc.ctrl_eq h le).le

end Move

end OAI.NumberTheory.Transcendence.Resolution
