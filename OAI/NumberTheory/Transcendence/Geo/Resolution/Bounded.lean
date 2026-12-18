module

public import OAI.NumberTheory.Transcendence.Geo.Resolution.Contact
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Bound
import OAI.NumberTheory.Transcendence.Geo.Resolution.Order
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Family
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Strip

section
-- merged from OAI.NumberTheory.Transcendence.Geo.Resolution.Coefficient

/-!
# Coefficient descent

The lower dimensional problem determined by a section t of maximal
contact. For descent from mark m use the jets of orders j = 0 to m−1
with markings m−j; combine them with common mark m!.

We give a direct differential proof of equivalence. The coefficient
system itself needn't transform exactly as jets. We keep auxiliary
ideals K(j) that do transform exactly; they stay contained in jets,
and are related by a derivation transverse to the section. That is
enough both to test by restriction and to continue.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q}
  {m : ℕ+} {c : ℕ} {gentle : Prop} {F R S : Finset ℕ} {i : ℕ}
  {C : Ideal P.A} {p : Problem P m} {s : Move P Q}

def big (m : ℕ+) : ℕ+ := ⟨_, Nat.factorial_pos m⟩
lemma big_one : big 1 = 1 := rfl

def copies (m : ℕ+) (j : ℕ) : ℕ := (big m:ℕ) / ((m:ℕ)-j)

lemma copies_mul {j : ℕ} (hj : j < m) :
    copies m j * ((m:ℕ)-j) = (big m:ℕ) :=
  Nat.div_mul_cancel (Nat.dvd_factorial (Nat.sub_pos_of_lt hj) (Nat.sub_le ..))

lemma copies_pos {j : ℕ} (hj : j < m) : 0 < copies m j := by
  have := (big m).pos
  rw [← copies_mul hj] at this
  exact Nat.pos_of_mul_pos_right this

namespace Problem

variable {K : ℕ → Ideal P.A} {q : Problem P (big m)} {t : P.A} {j : ℕ}

/-- Weighted sum with marking big m. -/
def combined (m : ℕ+) (K : ℕ → Ideal P.A) : Ideal P.A :=
  (Finset.range m).sup fun j => K j ^ copies m j

lemma pow_le_combined (hj : j < m) : K j ^ copies m j ≤ combined m K :=
  Finset.le_sup (f := fun j => K j ^ copies m j) (Finset.mem_range.mpr hj)

lemma combined_le_fil {H : Ideal P.A} (h : Flag H C) :
    combined m K ≤ fil H C (big m) ↔ ∀ j < (m:ℕ), K j ≤ fil H C ((m:ℕ)-j) := by
  simp only [combined, Finset.sup_le_iff, Finset.mem_range]
  exact forall₂_congr fun j hj => by rw [← copies_mul hj, h.pow_le_iff (copies_pos hj)]

lemma combined_one (K : ℕ → Ideal P.A) : combined 1 K = K 0 := by
  simp [combined, copies, big_one]

def coeff (p : Problem P m) (V : Ideal P.A) : Problem P (big m) where
  H := p.H ⊔ V
  I := (p.H ⊔ V) ⊔ combined m (fun j => jets p.H j p.I)
  le := le_sup_left

/-- Certificate that q still represents coefficient descent from p. -/
structure Expansion (p : Problem P m) (q : Problem P (big m)) where
  neat : Neat p.H
  neat' : Neat q.H
  t : P.A
  mem : t ∈ p.topJet
  eq : q.H = p.H ⊔ van t
  K : ℕ → Ideal P.A
  first : K 0 = p.I
  formula : q.I = q.H ⊔ combined m K
  sub : ∀ j < (m:ℕ), K j ≤ jets p.H j p.I
  diff : q.H ≠ ⊤ → ∃ δ : P.Diff, Logs δ p.H ∧ IsUnit (δ t) ∧
    ∀ (j : ℕ), j+1 < (m:ℕ) → DiffIn δ (K j) (K j ⊔ K (j+1))

def Expands (p : Problem P m) (q : Problem P (big m)) : Prop := Nonempty (Expansion p q)

lemma expands_coeff (h : Clean p.H c)
    (ht : t ∈ p.topJet) (hc : Clean (p.H ⊔ van t) (c+1)) :
    p.Expands (p.coeff (van t)) := by
  refine ⟨⟨h.neat,hc.neat,t,ht,rfl,fun j => jets p.H j p.I,rfl,rfl,fun j _ => le_rfl,?_⟩⟩
  intro ne
  obtain ⟨δ,hl,u⟩ := h.diff_section hc ne
  refine ⟨δ,hl,u.symm ▸ isUnit_one,fun j _ => ⟨le_sup_left, fun _ hx => ?_⟩⟩
  exact Submodule.mem_sup_right (by rw [jets_succ]; exact hl.mem_D hx)

namespace Expansion

variable (e : Expansion p q)
include e

lemma le : p.H ≤ q.H := le_sup_left.trans e.eq.ge

lemma sub_fil (a : p.Accept C) (hj : j < m) :
    e.K j ≤ fil p.H C ((m:ℕ)-j) :=
  (e.sub j hj).trans (jets_le_fil a.order j)

lemma accept (hc : Neat C) : p.Accept C ↔ q.Accept C := by
  constructor
  · intro a
    have le := e.eq.le.trans (sup_le a.le (van_le.mpr (a.topJet e.neat hc e.mem)))
    refine ⟨le,e.formula.le.trans (sup_le le_sup_left
      ((combined_le_fil ⟨e.neat', hc, le⟩).mpr fun j hj => ?_))⟩
    exact (e.sub_fil a hj).trans (fil_mono e.le le_rfl)
  · intro b
    by_cases ne : C = ⊤
    · exact ne ▸ p.accepts_top
    obtain ⟨δ,hl,u,hd⟩ := e.diff (proper_of_le b.le ne)
    have ht := van_le.mp (le_sup_right.trans (e.eq.ge.trans b.le))
    refine ⟨e.le.trans b.le,e.first.ge.trans (test_sequence_of_section hl u ht e.K
      (fun j hj _ hx => (hd j hj).send hx) ?_)⟩
    rw [← e.eq]
    exact (combined_le_fil (b.flag e.neat' hc)).mp
      (le_sup_right.trans (e.formula.ge.trans b.order))

lemma turn (a : p.Accept s.C) : (p.turn s).Expands (q.turn s) := by
  have b := (e.accept s.neat).mp a
  obtain ⟨g, hg⟩ := s.exists_generator
  obtain ⟨t', ht', ht, heq⟩ := a.contact_ratio e.neat e.mem hg
  let K' j := s.ctrl p.H ((m : ℕ) - j) (e.K j)
  have hc : s.Carries q.H (big m) q.I (combined m K') := by
    refine ((Move.Carries.finset_sup _ (fun j => e.K j ^ copies m j) _ fun j hj => ?_).mono
      e.le).change (e.formula ▸ Same.add_left) rfl
    rw [Finset.mem_range] at hj
    exact copies_mul hj ▸ (s.carries_ctrl (e.sub_fil a hj)).pow _
  rw [← e.eq] at heq
  refine ⟨⟨neat_turn e.neat a, neat_turn e.neat' b, t', ht', heq, K',
    congrArg (s.ctrl p.H m) e.first, hc.ctrl_eq e.neat' b.le,
    fun j hj => (s.ctrl_mono (e.sub j hj)).trans
      (s.ctrl_jets_le e.neat a.le a.order hj.le), fun ne => ?_⟩⟩
  obtain ⟨δ, hl, u, hd⟩ := e.diff (s.proper_of_strict ne)
  obtain ⟨δ', hδ⟩ := s.lift hg δ
  refine ⟨δ', hδ.logs_strict hl, hδ.unit u ht
    (van_eq_top.not.mp (proper_of_le (le_sup_right.trans heq.ge) ne)), fun j hj => ?_⟩
  have hm : (m : ℕ) - (j + 1) + 1 = m - j := by omega
  have := hδ.diffIn e.neat a.le hl (hm ▸ e.sub_fil a (by omega)) (e.sub_fil a hj) (hd j hj)
  rwa [hm] at this

end Expansion

namespace Expands

variable (h : p.Expands q)
include h

lemma accept (hc : Neat C) : p.Accept C ↔ q.Accept C :=
  h.some.accept hc

lemma turn (a : p.Accept s.C) : (p.turn s).Expands (q.turn s) :=
  h.some.turn a

lemma similar : Similar B p q := by
  refine Similar.coinduct (fun _ p q => p.Expands q) h ?_
  exact ⟨fun _ _ _ _ h _ _ hc => h.accept hc.neat, fun _ _ _ _ h _ _ _ _ _ a => h.turn a⟩

lemma ideal_one (hm : m = 1) : q.I = p.I := by
  subst m
  obtain ⟨e⟩ := h
  rw [e.formula, combined_one, e.first, e.eq]
  exact sup_eq_right.mpr (sup_le p.le (van_le.mpr e.mem))

lemma pure {W : Ideal P.A} (hp : p.Pure W) : q.Pure W := by
  have a := (h.accept hp.neat).mp hp.accept
  refine ⟨hp.neat, a.le, le_antisymm a.order (sup_le q.le ?_)⟩
  obtain ⟨e⟩ := h
  rw [e.formula, ← copies_mul m.pos, Nat.sub_zero, pow_mul']
  refine le_trans ?_ ((pow_le_combined m.pos).trans le_sup_right)
  rw [e.first, hp.eq]
  exact Ideal.pow_right_mono pow_le_fil _

lemma permit (hn : ¬ gentle) (hc : Neat C)
    (ok : q.Permitted B gentle C) : p.Permitted B gentle C :=
  (p.permitted_iff hn).mpr
    ⟨(h.accept hc).mpr ok.accept, fun hb ne W hp => ok.shield hb ne W (h.pure hp)⟩

lemma not_bad (hn : ¬ gentle) (hq : ¬ q.Bad B gentle) : ¬ p.Bad B gentle :=
  fun hp => hq ((q.bad_iff hn).mpr ((h.accept P.neat_m).mp hp.1))

end Expands

end Problem

end OAI.NumberTheory.Transcendence.Resolution
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Geo.Resolution.Companion

/-!
# The companion problem

At a positive bound r, we create a new problem asking to
lower that bound. The companion tests both the original
ideal at the original marking and the residual ideal at r.
Using intrinsicness of order it is compatible with similarity.
Crucially it is simple, since the residual ideal already has
order at most r on the cosupport.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q}
  {m : ℕ+} {c : ℕ} {gentle : Prop} {F R S : Finset ℕ} {i : ℕ}
  {C : Ideal P.A} {p : Problem P m} {s : Move P Q}
  {T : Finset ℕ} {w : ℕ → ℕ}
  {r : ℕ+}

namespace Problem

def companion (p : Problem P m) (B : Border P) (w : ℕ → ℕ)
    (r : ℕ+) : Problem P (m*r) where
  H := p.H
  I := p.H ⊔ (p.I ^ (r:ℕ) ⊔ p.residual B w ^ (m:ℕ))
  le := le_sup_left

lemma accept_companion (h : Neat p.H) (hc : Neat C) :
    (p.companion B w r).Accept C ↔
      p.Accept C ∧ p.residual B w ≤ fil p.H C r := by
  constructor
  · intro a
    have le : p.H ≤ C := a.le
    have flag : Flag p.H C := ⟨h,hc,le⟩
    have e : p.I ^ (r:ℕ) ⊔ p.residual B w ^ (m:ℕ) ≤ fil p.H C ((m:ℕ)*r) :=
      le_sup_right.trans a.order
    refine ⟨⟨le,(flag.pow_le_iff r.pos).mp ?_⟩,
      (flag.pow_le_iff m.pos).mp (le_sup_right.trans e)⟩
    rw [mul_comm]
    exact le_sup_left.trans e
  · rintro ⟨a,j⟩
    refine ⟨a.le,sup_le le_fil (sup_le ?_ (power_le_fil j m))⟩
    rw [PNat.mul_coe, Nat.mul_comm]
    exact power_le_fil a.order r

namespace Bound

variable (h : p.Bound B F c w r)
include h

lemma simple_companion : (p.companion B w r).Simple := by
  refine simple_iff.mpr fun a => ⟨a.order, fun lt => ?_⟩
  obtain ⟨hit,j⟩ := (accept_companion h.neat P.neat_m).mp a
  have g : Grade p.H P.m r (p.residual B w) := ⟨j,h.low hit⟩
  exact (g.pow (hit.flag h.neat P.neat_m) m).not_le
    (le_sup_right.trans (le_sup_right.trans lt))

lemma turn_of_companion (x : Cross B B' s S)
    (a : (p.companion B w r).Accept s.C) :
    (p.turn s).Bound B' F c (reweight w B.n S m r) r := by
  obtain ⟨a,j⟩ := (accept_companion h.neat s.neat).mp a
  exact h.turn x a j

lemma turn_companion (x : Cross B B' s S)
    (a : (p.companion B w r).Accept s.C) :
    (p.companion B w r).turn s =
      (p.turn s).companion B' (reweight w B.n S m r) r := by
  obtain ⟨a,j⟩ := (accept_companion h.neat s.neat).mp a
  have carries : s.Carries p.H ((m:ℕ)*r)
      (p.companion B w r).I
      ((p.turn s).I ^ (r:ℕ) ⊔ (p.turn s).residual B' (reweight w B.n S m r) ^ (m:ℕ)) := by
    rw [h.residual_turn x a j (h.weight_add a x.center)]
    have := (s.carries_ctrl a.order).pow r
    rw [Nat.mul_comm] at this
    exact (this.sup ((s.carries_ctrl j).pow m)).change Same.add_left (by rfl)
  exact Problem.ext rfl (carries.ctrl_eq h.neat a.le)

lemma companion_iff {q : Problem P m} (h' : q.Bound B F c w r)
    (sim : Similar B p q) (hc : B.Center S C) :
    (p.companion B w r).Accept C ↔ (q.companion B w r).Accept C := by
  rw [accept_companion h.neat hc.neat, accept_companion h'.neat hc.neat,
    ← sim.accept hc]
  apply and_congr_right
  intro a
  rw [h.residual_order hc a.le,
    h'.residual_order hc ((sim.accept hc).mp a).le,
    sim.order_iff h.fit h'.fit hc a]

lemma similar_companion {q : Problem P m} (h' : q.Bound B F c w r)
    (sim : Similar B p q) :
    Similar B (p.companion B w r) (q.companion B w r) := by
  refine Similar.coinduct (fun {P} B p' q' => ∃ (p q : Problem P m) (w : ℕ → ℕ),
    p' = p.companion B w r ∧ q' = q.companion B w r ∧
    p.Bound B F c w r ∧ q.Bound B F c w r ∧ Similar B p q)
    ⟨_,_,_,rfl,rfl,h,h',sim⟩ ?_
  constructor
  · rintro _ _ _ _ ⟨_,_,_,rfl,rfl,h,h',sim⟩
    exact fun _ _ => h.companion_iff h' sim
  · rintro _ _ _ _ ⟨_,_,_,rfl,rfl,h,h',sim⟩ _ _ s _ x a
    have b := (h.companion_iff h' sim x.center).mp a
    exact ⟨_,_,_,h.turn_companion x a,h'.turn_companion x b,
      h.turn_of_companion x a,h'.turn_of_companion x b,
      sim.turn x ((accept_companion h.neat s.neat).mp a).1⟩

lemma pure_companion {W : Ideal P.A} (hp : p.Pure W)
    (hb : B.Bare) (hit : (p.companion B w r).Hit) :
    (p.companion B w r).Pure W := by
  obtain ⟨a,j⟩ := (accept_companion h.neat P.neat_m).mp hit
  have g : Grade p.H P.m r p.I := by
    rw [← residual_eq (w := w) hb.mon_top]
    exact ⟨j,h.low a⟩
  have ne : p.H ≠ W := by
    intro eq
    apply g.not_le_left
    rw [eq]
    exact hp.accept.sub
  have e : r = m := Subtype.ext (g.unique (hp.grade h.neat ne a P.neat_m P.proper))
  subst r
  have acc := (accept_companion (B := B) (w := w) (r := m) h.neat hp.neat).mpr
    ⟨hp.accept, by rw [residual_eq hb.mon_top]; exact hp.eq.le⟩
  refine ⟨hp.neat, hp.le, le_antisymm acc.order (sup_le (p.companion B w m).le ?_)⟩
  rw [PNat.mul_coe, pow_mul]
  exact (Ideal.pow_right_mono (pow_le_fil.trans hp.eq.ge) m).trans
    (le_sup_left.trans le_sup_right)

lemma permit_of_companion (hr : gentle → 2 ≤ (r:ℕ))
    (hc : Neat C) (ok : (p.companion B w r).Permitted B False C) :
    p.Permitted B gentle C := by
  obtain ⟨a,j⟩ := (accept_companion h.neat hc).mp ok.accept
  refine ⟨a, fun hb ne W hp =>
    ok.shield hb ne W (h.pure_companion hp hb (ok.accept.hit ne)),
    fun ne => ⟨a.hit ne, fun hg => ?_⟩⟩
  exact (le_residual.trans j).trans ((fil_anti (hr hg)).trans
    (fil_mono le_sup_left (le_m ne)))

lemma lower {a : ℕ} (ha : a+1 = (r:ℕ))
    (done : ¬ (p.companion B w r).Bad B False) :
    p.Bound B F c w a :=
  { h with
    low := fun hit g => done
      ⟨(accept_companion h.neat P.neat_m).mpr ⟨hit,by rwa [ha] at g⟩, False.elim⟩ }

end Bound

end Problem

end OAI.NumberTheory.Transcendence.Resolution
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Geo.Resolution.Wall

/-!
# Clearing a wall

To upgrade a contact across an old border label, cut by
that wall (adding its marked power), then descend the cut
problem via coefficient expansion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q}
  {m : ℕ+} {c : ℕ} {gentle : Prop} {F R S : Finset ℕ} {i : ℕ}
  {C : Ideal P.A} {p : Problem P m} {s : Move P Q}

namespace Problem

def cut (p : Problem P m) (B : Border P) (i : ℕ) : Problem P m where
  H := p.H
  I := p.I ⊔ (B.wall i) ^ (m:ℕ)
  le := p.le.trans le_sup_left

lemma accept_cut (hc : Neat C) :
    (p.cut B i).Accept C ↔ p.Accept C ∧ B.wall i ≤ C := by
  constructor
  · intro a
    refine ⟨⟨a.le, le_sup_left.trans a.order⟩, ?_⟩
    by_cases e : C = ⊤
    · rw [e]; exact le_top
    exact fun _ hx => (hc.isPrime e).mem_of_pow_mem m
      (a.sub (Submodule.mem_sup_right (Ideal.pow_mem_pow hx m)))
  · rintro ⟨a,h⟩
    exact ⟨a.le, sup_le a.order ((Ideal.pow_right_mono h _).trans pow_le_fil)⟩

lemma turn_cut (h : Neat p.H) (x : Cross B B' s S)
    (a : (p.cut B i).Accept s.C) :
    (p.cut B i).turn s = (p.turn s).cut B' i := by
  obtain ⟨ha,hi⟩ := (accept_cut s.neat).mp a
  have carries : s.Carries p.H m (p.cut B i).I ((p.turn s).cut B' i).I := by
    apply (s.carries_ctrl ha.order).sup
    rw [x.strict_of_le hi]
    simpa only [mul_one] using (s.carries_strict (H := p.H) hi).pow m
  exact Problem.ext rfl ((carries.ctrl_eq h a.le).trans
    (sup_eq_right.mpr ((p.turn s).cut B' i).le))

lemma similar_cut {p' : Problem P m}
    (h : Neat p.H) (h' : Neat p'.H) (sim : Similar B p p') :
    Similar B (p.cut B i) (p'.cut B i) := by
  refine Similar.coinduct (fun B q q' => ∃ p p', q = cut p B i ∧ q' = cut p' B i ∧
    Neat p.H ∧ Neat p'.H ∧ Similar B p p') ⟨_,_,rfl,rfl,h,h',sim⟩ ?_
  constructor
  · rintro _ _ _ _ ⟨p,p',rfl,rfl,_,_,s⟩ _ _ hc
    rw [accept_cut hc.neat, accept_cut hc.neat, s.accept hc]
  · rintro _ _ _ _ ⟨p,p',rfl,rfl,h,h',sim⟩ _ _ s _ x a
    obtain ⟨ha,hi⟩ := (accept_cut s.neat).mp a
    have b := (sim.accept x.center).mp ha
    exact ⟨_,_,turn_cut h x a,turn_cut h' x ((accept_cut s.neat).mpr ⟨b,hi⟩),
      neat_turn h ha, neat_turn h' b, sim.turn x ha⟩

def wallCoeff (p : Problem P m) (B : Border P) (i : ℕ) : Problem P (big m) :=
  (p.cut B i).coeff (B.wall i)

structure Wall (p : Problem P m) (B : Border P) (i : ℕ)
    (q : Problem P (big m)) : Prop where
  space : q.H = p.H ⊔ B.wall i
  expands : (p.cut B i).Expands q

lemma wall_coeff (h : Fits B F p.H c) (hi : i ∉ F) :
    p.Wall B i (p.wallCoeff B i) := by
  refine ⟨rfl,?_⟩
  obtain ⟨t,e⟩ := (B.clean_wall i).exists_generator
  have hc : Clean ((p.cut B i).H ⊔ van t) (c+1) := by
    rw [e]; exact h.meets.clean_wall hi
  rw [wallCoeff, ← e]
  apply expands_coeff (p := p.cut B i) h.clean _ hc
  apply h.clean.mem_jets_of_pow hc (p.cut B i).le
  apply Submodule.mem_sup_right
  exact Ideal.pow_mem_pow (van_le.mp e.le) m

namespace Wall

variable {q : Problem P (big m)} (h : p.Wall B i q)
include h

lemma neat : Neat p.H := h.expands.some.neat

lemma similar {p' : Problem P m} {q' : Problem P (big m)}
    (h' : p'.Wall B i q') (sim : Similar B p p') :
    Similar B q q' :=
  (h.expands.similar.symm.trans (similar_cut h.neat h'.neat sim)).trans h'.expands.similar

lemma accept (hc : Neat C) :
    q.Accept C ↔ p.Accept C ∧ B.wall i ≤ C := by
  rw [← h.expands.accept hc, accept_cut hc]

lemma hit : q.Hit ↔ p.Hit ∧ i ∈ B.active := by
  rw [Hit, h.accept P.neat_m, le_m_iff, B.mem_active]

lemma turn (x : Cross B B' s S) (a : q.Accept s.C) :
    (p.turn s).Wall B' i (q.turn s) := by
  constructor
  · obtain ⟨b,hi⟩ := (h.accept s.neat).mp a
    change s.strict q.H = s.strict p.H ⊔ _
    rw [h.space, s.strict_sup b.le hi, x.strict_of_le hi]
  · have b := (h.expands.accept s.neat).mpr a
    rw [← turn_cut h.neat x b]
    exact h.expands.turn b

lemma deep_iff (hi : i ∈ B.active) (hm : m = 1) :
    q.I ≤ B.deep q.H ↔ p.I ≤ B.deep p.H := by
  rw [h.expands.ideal_one hm, Border.deep, h.space,
    sup_assoc, sup_eq_right.mpr (B.le_zone hi)]
  exact sup_le_iff.trans (and_iff_left ((Ideal.pow_le_self m.ne_zero).trans
    ((B.le_zone hi).trans (le_sup_right.trans le_sup_left))))

lemma bad (hm : gentle → m = 1) :
    q.Bad B gentle ↔ p.Bad B gentle ∧ i ∈ B.active := by
  rw [Bad, h.hit]
  exact ⟨fun ⟨⟨a,hi⟩,d⟩ => ⟨⟨a, fun hg => (h.deep_iff hi (hm hg)).mp (d hg)⟩,hi⟩,
    fun ⟨⟨a,d⟩,hi⟩ => ⟨⟨a,hi⟩, fun hg => (h.deep_iff hi (hm hg)).mpr (d hg)⟩⟩

lemma permit (hm : gentle → m = 1) (hc : Neat C)
    (ok : q.Permitted B gentle C) : p.Permitted B gentle C := by
  obtain ⟨a,hi⟩ := (h.accept hc).mp ok.accept
  exact ⟨a, fun hb ne => (proper_of_le hi ne (hb i)).elim,
    fun ne => ((h.bad hm).mp (ok.bad ne)).1⟩

end Wall

end Problem

end OAI.NumberTheory.Transcendence.Resolution
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Geo.Resolution.Simple

/-!
# Solving a simple family

Inductively suppose we can solve all families in codimension c+1.
On this basis we solve a simple family in codimension c.

With full contact, descend directly to coefficient problems,
solving simultaneously for all choices. To achieve full contact,
count the number of nonfrozen labels we exclude from the
transversality requirement. To exclude one fewer, solve a
wall-coefficient problem for such a label: afterwards we are good
wherever it is active, so the exclusion is no longer needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData Filter Topology

variable {X Y : Scene k} {x : X.X}
  {m n : ℕ+} {gentle : Prop} {F : Finset ℕ} {c d : ℕ}

lemma RegularSys.coeff {p : Sys X m} {V : Ideals X}
    (h : RegularSys x p) (hn : Neat (p x).H) (hv : Spread x V) :
    RegularSys x (fun y => (p y).coeff (V y)) := by
  have left := h.space.sup hv
  exact ⟨left, left.sup (Spread.finite_sup (Finset.range m)
    (fun j y => jets (p y).H j (p y).I ^ copies m j)
    (fun j => (h.space.jet hn h.ideal (p x).le j).pow _))⟩

namespace Family

variable {L : Family X m} {R : Finset ℕ}

def Simple (L : Family X m) : Prop :=
  ∀ x p, L.has x p → p.Simple

def Contact (L : Family X m) (R : Finset ℕ) (c : ℕ) : Prop :=
  ∀ x p, L.has x p → p.Contact (X.border x) R c

def descent (L : Family X m) (F : Finset ℕ) (c : ℕ) : Family X (big m) where
  has x q := Fits (X.border x) F q.H (c+1) ∧
    ∃ p, L.has x p ∧ p.Expands q

lemma Valid.has_coeff (v : L.Valid F c) {p} (hp : L.has x p)
    {t} (ht : t ∈ p.topJet)
    (hm : Meets (X.border x) F (p.H ⊔ van t) (c+1)) :
    (L.descent F c).has x (p.coeff (van t)) :=
  ⟨⟨v.labels, (v.fit hp).le.trans le_sup_left, hm⟩, p, hp,
    Problem.expands_coeff (v.fit hp).clean ht hm.clean⟩

lemma Valid.descent (v : L.Valid F c) (h : L.Contact F c) :
    (L.descent F c).Valid F (c+1) where
  labels := v.labels
  fit h := h.1
  similar := by
    rintro x _ _ ⟨_,_,hp,e⟩ ⟨_,_,hp',e'⟩
    exact e.similar.symm.trans ((v.similar hp hp').trans e'.similar)
  localize x := by
    obtain ⟨p,nh,reg⟩ := v.localize x
    have hn := (v.fit nh.here).neat
    obtain ⟨t,ht,hm⟩ := h x _ nh.here
    obtain ⟨t,rt,rfl⟩ := Spread.extend_term t
    have rv := Spread.principal (x := x) (t := t) rt
    have jets : Spread x (fun y => (p y).topJet) :=
      reg.space.jet hn reg.ideal (p x).le _
    refine ⟨_, ?_, reg.coeff hn rv⟩
    filter_upwards [nh,jets.eventually_mem rt ht,(reg.space.sup rv).meets hm] with y hy hy' hy''
    exact v.has_coeff hy hy' hy''

lemma Solved.of_expands {K : Family X (big m)}
    (solve : K.Solved gentle) (hn : ¬ gentle)
    (rel : ∀ x p, L.has x p → ∃ q, K.has x q ∧ p.Expands q) :
    L.Solved gentle := by
  induction solve with
  | finish done =>
    refine .finish (fun x p hp => ?_)
    obtain ⟨q,hq,h⟩ := rel x p hp
    exact h.not_bad hn (done x q hq)
  | step s ok _ ih =>
    have ok' : L.Allows gentle s := by
      intro x p hp
      obtain ⟨q,hq,h⟩ := rel x p hp
      exact h.permit hn (s.center x).neat (ok x q hq)
    refine .step s ok' (ih ?_)
    rintro y _ ⟨p,hp,rfl⟩
    obtain ⟨q,hq,h⟩ := rel _ p hp
    exact ⟨_,⟨q,hq,rfl⟩,h.turn (ok'.accept hp)⟩

lemma full_contact (ind : Goal k d (c+1))
    (dim : X.DimLE d) (v : L.Valid F c) (hm : gentle → m = 1)
    (h : L.Contact F c) : L.Solved gentle := by
  by_cases hg : gentle
  · exact .finish (fun x p hp => (h x p hp).not_bad (v.fit hp) hg (hm hg))
  · have solv := ind (gentle := gentle) dim (v.descent h) fun hh => (hg hh).elim
    refine Solved.of_expands solv hg (fun x p hp => ?_)
    obtain ⟨t,ht,meet⟩ := h x p hp
    exact ⟨_, v.has_coeff hp ht meet, Problem.expands_coeff (v.fit hp).clean ht meet.clean⟩

def wall (L : Family X m) (i : ℕ) : Family X (big m) where
  has x q := ∃ p, L.has x p ∧ p.Wall (X.border x) i q

variable {i : ℕ}

lemma Valid.wall (v : L.Valid F c) (old : i ∈ X.labels) (hi : i ∉ F) :
    (L.wall i).Valid (insert i F) (c+1) where
  labels := Finset.insert_subset old v.labels
  fit := by
    rintro x q ⟨p,hp,h⟩
    rw [h.space]
    exact (v.fit hp).wall old hi
  similar := by
    rintro x _ _ ⟨_,hp,h⟩ ⟨_,hp',h'⟩
    exact h.similar h' (v.similar hp hp')
  localize x := by
    obtain ⟨p,nh,reg⟩ := v.localize x
    have rw : Spread x (fun y => (X.border y).wall i) := Spread.wall i
    have rc : RegularSys x (fun y => (p y).cut (X.border y) i) :=
      ⟨reg.space, reg.ideal.sup (rw.pow m)⟩
    refine ⟨fun y => (p y).wallCoeff (X.border y) i, ?_,
      rc.coeff (v.fit nh.here).neat rw⟩
    filter_upwards [nh] with y hy
    exact ⟨_,hy,Problem.wall_coeff (v.fit hy) hi⟩

lemma Contact.after (h : L.Contact R c) (v : L.Valid F c)
    {s : Step X Y} (ok : L.Allows gentle s) :
    (L.after s).Contact R c := by
  rintro y _ ⟨p,hp,rfl⟩
  exact (h _ p hp).turn (v.fit hp).neat (s.cross y) (ok.accept hp)

lemma Solved.of_wall {K : Family X (big m)} (solve : K.Solved gentle)
    (dim : X.DimLE d) (v : L.Valid F c) (hm : gentle → m = 1)
    (le : F ⊆ R) (old : R ⊆ X.labels)
    (h : L.Contact (insert i R) c)
    (rel : ∀ x p, L.has x p → ∃ q, K.has x q ∧ p.Wall (X.border x) i q)
    (cont : ∀ {X : Scene k} {L : Family X m}, X.DimLE d → L.Valid F c →
      R ⊆ X.labels → L.Contact R c → L.Solved gentle) :
    L.Solved gentle := by
  induction solve with
  | finish done =>
    refine cont dim v old (fun x p hp => ?_)
    obtain ⟨q,hq,w⟩ := rel x p hp
    exact (h x p hp).remove (v.fit hp) le
      (fun hi bad => done x q hq ((w.bad hm).mpr ⟨bad,hi⟩))
  | step s ok _ ih =>
    have ok' : L.Allows gentle s := by
      intro x p hp
      obtain ⟨q,hq,w⟩ := rel x p hp
      exact w.permit hm (s.center x).neat (ok x q hq)
    refine .step s ok' (ih (s.dim dim) (v.after ok') (old.trans s.labels)
      (h.after v ok') ?_)
    rintro y _ ⟨p,hp,rfl⟩
    obtain ⟨q,hq,w⟩ := rel _ p hp
    exact ⟨_,⟨q,hq,rfl⟩,w.turn (s.cross y) (ok.accept hq)⟩

lemma solve_contact (ind : Goal k d (c+1))
    (dim : X.DimLE d) (v : L.Valid F c) (hm : gentle → m = 1)
    (le : F ⊆ R) (old : R ⊆ X.labels)
    (h : L.Contact R c) : L.Solved gentle := by
  induction R using Finset.strongInductionOn generalizing X with
  | _ R ih =>
    by_cases hr : R ⊆ F
    · exact full_contact ind dim v hm (hr.antisymm le ▸ h)
    obtain ⟨i,hi,hf⟩ := Finset.not_subset.mp hr
    have le' : F ⊆ R.erase i := fun j hj =>
      Finset.mem_erase.mpr ⟨by rintro rfl; exact hf hj, le hj⟩
    have solv := ind (gentle := gentle) dim (v.wall (old hi) hf)
      (fun hg => by rw [hm hg, big_one])
    rw [← Finset.insert_erase hi] at h
    refine Solved.of_wall solv dim v hm le' ((R.erase_subset i).trans old) h ?_
      (fun dim v => ih _ (Finset.erase_ssubset hi) dim v le')
    intro x p hp
    have w := Problem.wall_coeff (v.fit hp) hf
    exact ⟨_, ⟨_,hp,w⟩, w⟩

lemma solve_simple (ind : Goal k d (c+1))
    (dim : X.DimLE d) (v : L.Valid F c) (hm : gentle → m = 1)
    (h : L.Simple) : L.Solved gentle :=
  solve_contact ind dim v hm v.labels le_rfl
    (fun x p hp => (h x p hp).contact (v.fit hp).clean)

end Family

end OAI.NumberTheory.Transcendence.Resolution
end
end

end

/-!
# Solving a family of bounded problems

We finish the inductions for a bounded family, assuming the
result for higher codimension.

* Main induction on the bound r, solving companions
  (a simple family) to lower the bound.
* At the stopping bound we strip heavy strata until
  there are none. The family then becomes simple.
  Stripping terminates: if no hot strata at threshold t+1,
  one can strip hotspots at threshold t without creating
  new ones.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData Filter Topology

variable {X Y : Scene k} {x : X.X}
  {m n : ℕ+} {gentle : Prop} {F : Finset ℕ} {c d : ℕ}

namespace Family

variable {L : Family X m} {w : ℕ → ℕ} {t r : ℕ} {T : Finset ℕ}

def Bounded (L : Family X m) (F : Finset ℕ) (c : ℕ)
    (w : ℕ → ℕ) (r : ℕ) : Prop :=
  ∀ x p, L.has x p → p.Bound (X.border x) F c w r

def Cold (L : Family X m) (F : Finset ℕ) (w : ℕ → ℕ) (t : ℕ) : Prop :=
  ∀ x p, L.has x p → ∀ T, ¬ p.Hot (X.border x) F w t T

lemma Valid.stratum (v : L.Valid F c) (b : L.Bounded F c w r)
    (heavy : Heavy m F w T) (labels : T ⊆ X.labels) :
    ∃ Y, ∃ s : Step X Y, L.Allows gentle s ∧ s.A = F ∪ T ∧
      ∀ y p, L.has (s.f y) p →
        p.stratum (X.border (s.f y)) T = (s.move y).C := by
  exact v.step (fun x p => p.stratum (X.border x) T) _
    (fun x p q hp hq =>
      (b x p hp).stratum_eq heavy labels (v.similar hp hq) (b x q hq))
    (fun _ _ _ h => h.space.sup (Spread.zone T))
    (fun x p hp => ⟨(b x p hp).stratum_center heavy labels,
      (b x p hp).stratum_permit heavy labels⟩)

private lemma cool
    (hm : gentle → m = 1)
    (cont : ∀ {X : Scene k} {L : Family X m} {w}, X.DimLE d → L.Valid F c →
      L.Bounded F c w (stop gentle) → L.Cold F w t → L.Solved gentle)
    (dim : X.DimLE d) (v : L.Valid F c) (b : L.Bounded F c w (stop gentle))
    (cold : L.Cold F w (t+1))
    (pool : Finset (Finset ℕ))
    (contains : ∀ x p, L.has x p → ∀ T, p.Hot (X.border x) F w t T → T ∈ pool) :
    L.Solved gentle := by
  induction pool using Finset.strongInductionOn generalizing X w with
  | _ pool ih =>
    by_cases done : L.Cold F w t
    · exact cont dim v b done
    unfold Cold at done
    push Not at done
    obtain ⟨x,p,hp,hex⟩ := done
    obtain ⟨T,hT,card,lt⟩ := Problem.Hot.select (b x p hp).null hex (cold x p hp)
    obtain ⟨Y,s,ok,a,e⟩ := v.stratum (gentle := gentle) b hT.heavy hT.labels
    have cr (y) : Cross (X.border (s.f y)) (Y.border y) (s.move y) (F ∪ T) :=
      a ▸ s.cross y
    refine .step s ok (ih _ (Finset.erase_ssubset (contains x p hp T hT))
      (w := reweight w X.n (F ∪ T) m 0) (s.dim dim) (v.after ok) ?_ ?_ ?_)
    · rintro y _ ⟨p,hp,rfl⟩
      exact (b _ p hp).strip hT.heavy (fun hg => card (hm hg)) (cr y) (e y p hp)
    · rintro y _ ⟨p,hp,rfl⟩ R hr
      exact cold _ p hp R
        (Problem.Hot.of_strip (cr y) (e y p hp) (lt.trans (Nat.lt_succ_self _)) hr).1
    · rintro y _ ⟨p,hp,rfl⟩ R hr
      obtain ⟨hr',ne⟩ := Problem.Hot.of_strip (cr y) (e y p hp) lt hr
      exact Finset.mem_erase.mpr ⟨ne,contains _ p hp R hr'⟩

private lemma cold_finish (ind : Goal k d (c+1)) (hm : gentle → m = 1)
    (dim : X.DimLE d) (v : L.Valid F c) (b : L.Bounded F c w (stop gentle))
    (cold : L.Cold F w t) : L.Solved gentle := by
  induction t generalizing X w with
  | zero =>
    exact solve_simple ind dim v hm
      (fun x p hp => (b x p hp).simple_terminal (cold x p hp))
  | succ _ ih =>
    exact cool hm ih dim v b cold X.labels.powerset
      (fun _ _ _ _ h => Finset.mem_powerset.mpr h.labels)

lemma solve_stop (ind : Goal k d (c+1)) (hm : gentle → m = 1)
    (dim : X.DimLE d) (v : L.Valid F c)
    (b : L.Bounded F c w (stop gentle)) : L.Solved gentle :=
  cold_finish (t := X.labels.sup w + 1) ind hm dim v b
    (fun _ _ _ _ h => Nat.not_succ_le_self _ h.bound)

def companion (L : Family X m) (w : ℕ → ℕ) (r : ℕ+) : Family X (m*r) where
  has x q := ∃ p, L.has x p ∧ p.companion (X.border x) w r = q

section
variable {a : ℕ+}

lemma Valid.companion (v : L.Valid F c) (b : L.Bounded F c w a) :
    (L.companion w a).Valid F c where
  labels := v.labels
  fit := by rintro x _ ⟨_,hp,rfl⟩; exact v.fit hp
  similar := by
    rintro x _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    exact (b x p hp).similar_companion (b x q hq) (v.similar hp hq)
  localize x := by
    obtain ⟨p,nh,reg⟩ := v.localize x
    have mon : Spread x (fun y => (X.border y).mon w) :=
      Spread.prod X.labels (fun i y => (X.border y).wall i ^ w i)
        (fun i => (Spread.wall i).pow _)
    refine ⟨fun y => (p y).companion (X.border y) w a, ?_, reg.space,
      reg.space.sup ((reg.ideal.pow a).sup ((reg.ideal.quot mon).pow m))⟩
    filter_upwards [nh] with y hy
    exact ⟨_,hy,rfl⟩

lemma simple_companion (b : L.Bounded F c w a) : (L.companion w a).Simple := by
  rintro x _ ⟨p,hp,rfl⟩
  exact (b x p hp).simple_companion

lemma Solved.of_companion {K : Family X (m*a)} (solve : K.Solved False)
    (hr : gentle → 2 ≤ (a:ℕ)) (ha : r+1 = (a:ℕ))
    (cont : ∀ {X : Scene k} {L : Family X m} {w},
      X.DimLE d → L.Valid F c → L.Bounded F c w r → L.Solved gentle)
    (dim : X.DimLE d) (v : L.Valid F c) (b : L.Bounded F c w a)
    (rel : ∀ x p, L.has x p → K.has x (p.companion (X.border x) w a)) :
    L.Solved gentle := by
  induction solve generalizing w with
  | finish done =>
    exact cont dim v (fun x p hp => (b x p hp).lower ha (done x _ (rel x p hp)))
  | @step X Y K s ok _ ih =>
    have ok' : L.Allows gentle s :=
      fun x p hp => (b x p hp).permit_of_companion hr (s.center x).neat
        (ok _ _ (rel x p hp))
    refine .step s ok' (ih (w := reweight w X.n s.A m a)
      (s.dim dim) (v.after ok') ?_ ?_)
    · rintro y _ ⟨p,hp,rfl⟩
      exact (b _ p hp).turn_of_companion (s.cross y) (ok.accept (rel _ p hp))
    · rintro y _ ⟨p,hp,rfl⟩
      exact ⟨_, rel _ p hp, (b _ p hp).turn_companion (s.cross y)
        (ok.accept (rel _ p hp))⟩

end

lemma Bounded.mono (b : L.Bounded F c w r) (le : r ≤ t) : L.Bounded F c w t :=
  fun x p hp => (b x p hp).mono le

lemma solve_bounded (ind : Goal k d (c+1)) (hm : gentle → m = 1)
    (dim : X.DimLE d) (v : L.Valid F c)
    (b : L.Bounded F c w r) : L.Solved gentle := by
  induction r generalizing X w with
  | zero => exact solve_stop ind hm dim v (b.mono (Nat.zero_le _))
  | succ r ih =>
    by_cases low : r+1 ≤ stop gentle
    · exact solve_stop ind hm dim v (b.mono low)
    let a : ℕ+ := ⟨r+1, Nat.succ_pos r⟩
    change L.Bounded F c w a at b
    have hr (hg : gentle) : 2 ≤ (a:ℕ) := by
      rw [stop_one hg] at low
      exact not_le.mp low
    have solv := solve_simple ind dim (v.companion b) False.elim (simple_companion b)
    exact Solved.of_companion solv hr rfl ih dim v b (fun _ p hp => ⟨p,hp,rfl⟩)

end Family

end OAI.NumberTheory.Transcendence.Resolution
