module

public import OAI.NumberTheory.Transcendence.Geo.Resolution.Problem
import OAI.NumberTheory.Transcendence.Geo.Resolution.Geom
import OAI.NumberTheory.Transcendence.Geo.Ideal.Map
import OAI.NumberTheory.Transcendence.Geo.Ideal.Point

section
-- merged from OAI.NumberTheory.Transcendence.Geo.Resolution.Probe

/-!
# Probing a problem

This file and `Axis` implement the Hironaka trick: a similarity
forces equality of orders on the cosupport, at least when dimensions
and marks agree. We isolate the two geometric inputs as `Probes`.

Here we analyze the terminal phase of the probe: testing order
along a wall, in units of the mark. In `Axis` we build up a wall
of sufficiently high order.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {s : Move P Q}
  {H C I T : Ideal P.A} {c n : ℕ}

/-- Adding a variable with zero section T. -/
structure Move.Line (s : Move P Q) (T : Ideal Q.A) : Prop where
  passive : s.C = ⊤
  clean : ∀ ⦃H c⦄, Clean H c → Clean (H.map s.φ ⊔ T) (c+1)
  reflects : ∀ (H : Ideal P.A), (H.map s.φ ⊔ T).comap s.φ ≤ H

/-- Blowing up along C and observing at the strict transform of H.
Here C has codimension one more than H. -/
structure Move.Watch (s : Move P Q) (H C : Ideal P.A) : Prop where
  center : s.C = C
  reflects : (s.strict H ⊔ s.E).comap s.φ ≤ C

structure Probes (k : Type) [Field k] [CharZero k] : Prop where
  line : ∀ P : Place k, ∃ Q, ∃ s : Move P Q, ∃ T, s.Line T
  watch : ∀ {P : Place k} {H C T : Ideal P.A}, Clean T 1 → C = H ⊔ T →
    Neat H → Cuts H T → Neat C → C ≠ ⊤ →
    ∃ Q, ∃ s : Move P Q, s.Watch H C


lemma proper_of_reflects (φ : P.A →+* Q.A) {C' : Ideal Q.A}
    (href : C'.comap φ ≤ C) (ne : C ≠ ⊤) : C' ≠ ⊤ := by
  intro he
  rw [he, Ideal.comap_top] at href
  exact ne (top_unique href)

lemma fil_sup : fil H (H ⊔ T) n = H ⊔ T^n :=
  ((Same.add_left (H := H) (I := T)).symm).pow _

namespace Move

/-- Nonincrease through level n at a center, if the new testing ideal
contracts into the old one. -/
lemma order_le_center (s : Move P Q) (h : Flag H C) (le : H ≤ s.C)
    (hi : I ≤ fil H s.C n)
    {C' : Ideal Q.A} (h' : Flag (s.strict H) C')
    (href : C'.comap s.φ ≤ C)
    (ho : s.ctrl H n I ≤ fil (s.strict H) C' (n+1)) :
    I ≤ fil H C (n+1) := by
  rw [h.detect_order]
  apply le_trans _ href
  apply Ideal.map_le_iff_le_comap.mp
  exact s.map_le_ctrl.trans
    ((s.ctrl_jets_le h.left le hi le_rfl).trans (h'.detect_order.mp ho))

lemma Watch.proper (w : s.Watch H C) (ne : C ≠ ⊤) : s.strict H ⊔ s.E ≠ ⊤ :=
  proper_of_reflects s.φ w.reflects ne

lemma Watch.strict_proper (w : s.Watch H C) (ne : C ≠ ⊤) : s.strict H ≠ ⊤ :=
  proper_of_le le_sup_left (w.proper ne)

lemma Watch.exceptional (w : s.Watch H C) (ne : C ≠ ⊤) (e : C = H ⊔ T) :
    T.map s.φ = s.E := by
  have eq : s.C = H ⊔ T := w.center.trans e
  have ht : T ≤ s.C := le_sup_right.trans eq.ge
  have st : s.strict T = ⊤ := by
    by_contra hn
    apply sup_proper (w.strict_proper ne) hn
    rw [← s.strict_sup (le_sup_left.trans eq.ge) ht, ← eq, s.strict_center]
  rw [s.map_eq ht, st, Ideal.mul_top]

lemma Watch.recover (w : s.Watch H C) (h : Neat H) (ne : C ≠ ⊤)
    (t : Clean T 1) (e : C = H ⊔ T) :
    (s.strict H ⊔ s.E^n).comap s.φ ≤ H ⊔ T^n := by
  obtain ⟨a, rfl⟩ := t.exists_generator
  have le : H ≤ s.C := le_sup_left.trans (w.center.trans e).ge
  have eg : van (s.φ a) = s.E := (map_van ..).symm.trans (w.exceptional ne e)
  induction n with
  | zero => rw [pow_zero, pow_zero, Ideal.one_eq_top, Ideal.one_eq_top, sup_top_eq, sup_top_eq]; exact le_top
  | succ n ih =>
    intro f hf
    have h0 : f ∈ H ⊔ van a := e.le (w.reflects ((Ideal.comap_mono
      (sup_le_sup le_rfl (Ideal.pow_le_self (Nat.succ_ne_zero _)))) hf))
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp h0
    obtain ⟨y,rfl⟩ := mem_van_iff.mp hy
    have hfx : s.φ x ∈ s.strict H := s.map_le_strict (Ideal.mem_map_of_mem _ hx)
    rw [Ideal.mem_comap, map_add, map_mul,
      Ideal.add_mem_iff_right _ (Submodule.mem_sup_left hfx), pow_succ',
      (s.cuts_strict h le).mul_mem_iff eg, ← Ideal.mem_comap] at hf
    obtain ⟨z,hz,b,hb,rfl⟩ := Submodule.mem_sup.mp (ih hf)
    rw [mul_add, ← add_assoc, pow_succ']
    exact Ideal.add_mem _ (Submodule.mem_sup_left (H.add_mem hx (H.mul_mem_left _ hz)))
      (Submodule.mem_sup_right (Ideal.mul_mem_mul (mem_van _) hb))

/-- At this observation point, the order along C drops by
the marking. -/
lemma Watch.drop (w : s.Watch H C) (h : Neat H) (ne : C ≠ ⊤)
    (t : Clean T 1) (e : C = H ⊔ T)
    {m : ℕ} (hi : I ≤ fil H C m) (r : ℕ) :
    s.ctrl H m I ≤ fil (s.strict H) (s.strict H ⊔ s.E) r ↔
    I ≤ fil H C (m+r) := by
  have hi' : I ≤ fil H s.C m := by rwa [w.center]
  have carries := (s.carries_ctrl hi').same
  have cut := (s.cuts_strict h (le_sup_left.trans (w.center.trans e).ge)).pow m
  rw [fil_sup]
  constructor
  · intro hq
    rw [e, fil_sup]
    apply le_trans _ (w.recover h ne t e)
    apply Ideal.map_le_iff_le_comap.mp
    rw [carries.le_iff le_sup_left]
    refine (Ideal.mul_mono le_rfl hq).trans ?_
    rw [pow_add, Ideal.mul_sup]
    exact sup_le_sup Ideal.mul_le_right le_rfl
  · intro ho
    apply cut.cancel_le
    rw [← carries.le_iff le_sup_left, ← pow_add]
    apply (Ideal.map_mono ho).trans
    rw [← w.center, fil, Ideal.map_sup, Ideal.map_pow]
    exact sup_le_sup s.map_le_strict le_rfl

end Move

namespace Similar

variable {B : Border P} {F : Finset ℕ} {i : ℕ} {m : ℕ+} {p q : Problem P m}

/-- At a nonfrozen wall: if the restriction of the wall to one
space is an accepted center, it agrees with the restriction to
the other space. -/
lemma wall_eq (sim : Similar B p q)
    (hp : Fits B F p.H c) (hq : Fits B F q.H c)
    (hi : i ∉ F) (eq : C = p.H ⊔ B.wall i)
    (ne : C ≠ ⊤) (a : p.Accept C) :
    q.Accept C ∧ C = q.H ⊔ B.wall i := by
  subst C
  have old := B.old (proper_of_le le_sup_right ne)
  have wf := hp.wall old hi
  have b := (sim.accept (S := insert i F) ⟨_, wf⟩).mp a
  exact ⟨b, ((hq.wall old hi).clean.eq_of_le wf.clean
    (sup_le b.le le_sup_right) ne).symm⟩

/-- Reading orders in units of the marking by blowing up
repeatedly along a wall. -/
lemma peel (probes : Probes k)
    (sim : Similar B p q)
    (hp : Fits B F p.H c) (hq : Fits B F q.H c)
    (hi : i ∉ F) (eq : C = p.H ⊔ B.wall i) (ne : C ≠ ⊤)
    (r : ℕ) (ho : p.I ≤ fil p.H C ((r+1) * (m : ℕ))) :
    C = q.H ⊔ B.wall i ∧ q.I ≤ fil q.H C ((r+1) * (m : ℕ)) := by
  induction r generalizing P i with
  | zero =>
    rw [zero_add, one_mul] at ho ⊢
    obtain ⟨b,e⟩ := sim.wall_eq hp hq hi eq ne ⟨le_sup_left.trans eq.ge, ho⟩
    exact ⟨e, b.order⟩
  | succ r ih =>
    rw [add_mul, one_mul, add_comm _ (m : ℕ)] at ho ⊢
    have a : p.Accept C :=
      ⟨le_sup_left.trans eq.ge, ho.trans (fil_anti (Nat.le_add_right ..))⟩
    obtain ⟨b,e⟩ := sim.wall_eq hp hq hi eq ne a
    have old := B.old (proper_of_le (le_sup_right.trans eq.ge) ne)
    have wf : Fits B (insert i F) C (c+1) := eq ▸ hp.wall old hi
    obtain ⟨Q,s,w⟩ := probes.watch (B.clean_wall i) eq hp.neat (hp.meets.cuts hi) wf.neat ne
    have center : B.Center (insert i F) s.C := ⟨_, w.center ▸ wf⟩
    obtain ⟨B', x⟩ := center.exists_cross
    have a' := w.center.symm ▸ a
    have b' := w.center.symm ▸ b
    have fresh : B.n ∉ F := fun hn => lt_irrefl _ (B.mem_labels.mp (hp.labels hn))
    obtain ⟨e', hq'⟩ := ih (sim.turn x a')
      (Problem.fit_turn hp x a') (Problem.fit_turn hq x b')
      fresh (by rw [x.new]; rfl) (w.proper ne)
      ((w.drop hp.neat ne (B.clean_wall i) eq a.order _).mpr ho)
    -- Thus the very same observation point works to read q.
    rw [x.new] at e'
    change _ = s.strict q.H ⊔ s.E at e'
    have wq : s.Watch q.H C := ⟨w.center, by rw [← e']; exact w.reflects⟩
    rw [e'] at hq'
    exact ⟨e, (wq.drop hq.neat ne (B.clean_wall i) e b.order _).mp hq'⟩

end Similar

end OAI.NumberTheory.Transcendence.Resolution
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Geo.Resolution.Axis

/-!
# Probing along an axis

We prove invariance of order under similarity, by adding a line
and repeatedly blowing up along the zero point on the axis.
Everything works also starting with a permissible center
instead of the closed point of the germ: order along the
center is invariant too.

Here is the count. Suppose p has order at least r+1, while
q has order at least r, with r at least the mark m.
After N blows there is a wall with p in order at least
N(r+1-m), a multiple of m if N was. Thus q is also in that
order by peeling the wall. This forces q's residual (after
removing a factor of degree N(r-m)) into order at least r+1
if N was chosen large. Working back down, control of derivative
ideals now gives order at least r+1 for q itself.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q} {s : Move P Q}
  {L C T I J : Ideal P.A} {F S : Finset ℕ} {c l d n : ℕ}
  {m : ℕ+} {p q : Problem P m}

namespace Axis

/-- p in residual order at least m+d after n steps. L is
the axis, T the transverse wall ideal (initially the zero section),
I the residual ideal. -/
structure Along (p : Problem P m) (L T I : Ideal P.A) (d n : ℕ) : Prop where
  le : p.H ≤ L
  factor : Same p.H p.I (T ^ (n*d) * I)
  order : I ≤ fil p.H L ((m:ℕ)+d)


namespace Along

lemma accept (a : Along p L T I d n) : p.Accept L :=
  ⟨a.le, a.factor.fil_iff.mpr (Ideal.mul_le_right.trans
    (a.order.trans (fil_anti (Nat.le_add_right ..))))⟩

lemma wall (a : Along p L T I d n) :
    p.I ≤ fil p.H (p.H ⊔ T) (n*d) := by
  rw [fil_sup, a.factor.le_iff le_sup_left]
  exact Ideal.mul_le_left.trans le_sup_right

lemma next (a : Along p L T I d n) (h : Neat p.H) (le : L ≤ s.C)
    (e : T.map s.φ = s.E) :
    Along (p.turn s) (s.strict L) s.E (s.ctrl p.H ((m:ℕ)+d) I) d (n+1) := by
  have lc := a.le.trans le
  refine ⟨s.strict_mono a.le, ?_, s.ctrl_le_fil h lc le a.order⟩
  let I' := s.ctrl p.H ((m:ℕ)+d) I
  change Same (s.strict p.H) (s.ctrl p.H m p.I) (s.E ^ ((n+1)*d) * I')
  have ct : s.Carries p.H 0 (T ^ (n*d)) (s.E ^ (n*d)) := by
    simpa only [Ideal.map_pow, e] using
      (s.carries_map (H := p.H) (I := T ^ (n*d)))
  have ci : s.Carries p.H m I (s.E ^ d * I') := by
    simpa only [Nat.add_sub_cancel_left] using
      (s.carries_ctrl (a.order.trans (fil_mono le_rfl le))).drop (Nat.le_add_right ..)
  have cm := (ct.mul ci).change a.factor.symm Same.refl
  rw [zero_add, ← mul_assoc, ← pow_add, ← Nat.succ_mul] at cm
  rw [cm.ctrl_eq h lc]
  exact Same.add_left.symm

end Along

private lemma terminal (probes : Probes k) (sim : Similar B p q)
    (hp : Fits B F p.H c) (hq : Fits B F q.H c)
    (hc : Neat (L ⊔ T)) (ne : L ⊔ T ≠ ⊤)
    (wall : ∃ i, i ∉ F ∧ T = B.wall i)
    (a : Along p L T I (d+1) n) (b : Along q L T J d n)
    (count : n = ((m:ℕ)+d+1) * (m:ℕ)) :
    J ≤ fil q.H (L ⊔ T) ((m:ℕ)+d+1) := by
  obtain ⟨i, hi, rfl⟩ := wall
  obtain ⟨r, er⟩ : ∃ r, n*(d+1) = (r+1) * (m:ℕ) :=
    ⟨((m:ℕ)+d+1)*d + ((m:ℕ)+d), by rw [count]; ring⟩
  have le := sup_le_sup a.le (le_refl (B.wall i))
  have ho := a.wall
  rw [er] at ho
  have hpq := (sim.peel probes hp hq hi rfl (proper_of_le le ne) r ho).2
  rw [← er, mul_add, mul_one] at hpq
  have ho' := hpq.trans (fil_mono le_rfl le)
  have lc : q.H ≤ L ⊔ B.wall i := b.le.trans le_sup_left
  have hz : Flag q.H (L ⊔ B.wall i) := ⟨hq.neat, hc, lc⟩
  have g := (hq.meets.grade hi lc ne le_sup_right).pow hz (n*d)
  rw [mul_one] at g
  rw [b.factor.fil_iff, g.mul_le_iff hz, Nat.add_sub_cancel_left] at ho'
  refine ho'.trans (fil_anti ?_)
  nth_rw 1 [count]
  exact Nat.le_mul_of_pos_right _ m.pos

private lemma iterate (probes : Probes k) (N : ℕ)
    (sim : Similar B p q)
    (hp : Fits B F p.H c) (hq : Fits B F q.H c)
    (hl : Fits B S L l) (ht : Clean T 1)
    {A : Finset ℕ} (hc : Fits B A (L ⊔ T) (l+1))
    (ne : L ⊔ T ≠ ⊤)
    (wall : 0 < n → ∃ i, i ∉ F ∧ T = B.wall i)
    (a : Along p L T I (d+1) n) (b : Along q L T J d n)
    (count : n + N = ((m:ℕ)+d+1) * (m:ℕ)) :
    J ≤ fil q.H (L ⊔ T) ((m:ℕ)+d+1) := by
  induction N generalizing P n A with
  | zero =>
    rw [add_zero] at count
    exact terminal probes sim hp hq hc.neat ne
      (wall (by rw [count]; exact Nat.mul_pos (Nat.succ_pos _) m.pos)) a b count
  | succ N ih =>
    obtain ⟨Q, s, w⟩ := probes.watch ht rfl hl.neat
      (hl.clean.cuts ht hc.clean) hc.neat ne
    have center : B.Center A s.C := ⟨_, w.center ▸ hc⟩
    obtain ⟨B', x⟩ := center.exists_cross
    have le : L ≤ s.C := le_sup_left.trans w.center.ge
    have ex := w.exceptional ne rfl
    have ap := a.accept.mono le
    have bq := b.accept.mono le
    have hl' := x.fits hl le
    have hq' := Problem.fit_turn hq x bq
    have hc' : Fits B' (insert B.n S) (s.strict L ⊔ s.E) (l+1) := by
      rw [← x.new]
      exact hl'.wall (B'.mem_labels.mpr (by rw [x.next]; exact Nat.lt_succ_self _))
        (fun hn => lt_irrefl _ (B.mem_labels.mp (hl.labels hn)))
    have result := ih (sim.turn x ap)
      (Problem.fit_turn hp x ap) hq' hl' s.clean_E hc' (w.proper ne)
      (fun _ => ⟨B.n, fun hn => lt_irrefl _ (B.mem_labels.mp (hp.labels hn)), x.new.symm⟩)
      (a.next hp.neat le ex) (b.next hq.neat le ex) (by omega)
    exact s.order_le_center ⟨hq.neat, hc.neat, b.le.trans le_sup_left⟩ bq.le
      (b.order.trans (fil_mono le_rfl le))
      ⟨hq'.neat, hc'.neat, (s.strict_mono b.le).trans le_sup_left⟩ w.reflects result

variable {U : Ideal Q.A}

private lemma along_line (line : s.Line U) (le : p.H ≤ C)
    (hi : p.I ≤ fil p.H C ((m:ℕ)+d)) :
    Along (p.turn s) (s.strict C) U (s.ctrl p.H ((m:ℕ)+d) p.I) d 0 := by
  refine ⟨s.strict_mono le, ?_, ?_⟩
  · change Same _ (s.ctrl _ _ _) _
    rw [zero_mul, pow_zero, one_mul, s.ctrl_passive line.passive p.le,
      s.ctrl_passive line.passive p.le]
  · change _ ≤ fil (s.strict p.H) _ _
    rw [s.ctrl_passive line.passive p.le, s.strict_passive line.passive,
      s.strict_passive line.passive, ← map_fil]
    exact Ideal.map_mono hi

private lemma fits_line (line : s.Line U) (x : Cross B B' s ∅)
    (hc : Fits B S C l) :
    Fits B' S (s.strict C ⊔ U) (l+1) := by
  have h := x.fits hc (by rw [line.passive]; exact le_top)
  refine ⟨h.labels, h.le.trans le_sup_left, fun T hd => ?_⟩
  have eq : B'.zone T = (B.zone T).map s.φ := by
    simp only [Border.zone, Finset.sup_eq_iSup, Ideal.map_iSup, x.map_passive line.passive]
  rw [sup_right_comm, eq, s.strict_passive line.passive,
    ← Ideal.map_sup, Nat.add_right_comm l 1]
  exact line.clean (hc.meets T hd)

lemma step (probes : Probes k)
    (sim : Similar B p q)
    (hp : Fits B F p.H c) (hq : Fits B F q.H c)
    (center : B.Center S C) (ne : C ≠ ⊤)
    (ple : p.H ≤ C) (qle : q.H ≤ C)
    (hp' : p.I ≤ fil p.H C ((m:ℕ)+d+1))
    (hq' : q.I ≤ fil q.H C ((m:ℕ)+d)) :
    q.I ≤ fil q.H C ((m:ℕ)+d+1) := by
  obtain ⟨l,hc⟩ := center
  obtain ⟨Q,s,U,line⟩ := probes.line P
  have ctr : B.Center ∅ s.C := line.passive ▸ Border.center_top (Finset.empty_subset _)
  obtain ⟨B', x⟩ := ctr.exists_cross
  have le : C ≤ s.C := line.passive ▸ le_top
  have ap : p.Accept s.C := line.passive ▸ p.accepts_top
  have bq : q.Accept s.C := line.passive ▸ q.accepts_top
  have hc' := fits_line line x hc
  have hq'' := Problem.fit_turn hq x bq
  have ht : Clean U 1 := by
    simpa only [Ideal.map_bot, bot_sup_eq] using line.clean clean_bot
  have ref : (s.strict C ⊔ U).comap s.φ ≤ C := by
    rw [s.strict_passive line.passive]; exact line.reflects C
  have result := iterate (d := d) probes _ (sim.turn x ap)
    (Problem.fit_turn hp x ap) hq'' (x.fits hc le) ht hc' (proper_of_reflects _ ref ne)
    (fun hn => ((Nat.lt_irrefl _) hn).elim)
    (along_line line ple (by rwa [← add_assoc]))
    (along_line line qle hq') (zero_add _)
  exact s.order_le_center ⟨hq.neat,hc.neat,qle⟩ bq.le
    (hq'.trans (fil_mono le_rfl le))
    ⟨hq''.neat,hc'.neat,(s.strict_mono qle).trans le_sup_left⟩ ref result

end Axis

lemma Similar.order_of_probes (probes : Probes k)
    (sim : Similar B p q)
    (hp : Fits B F p.H c) (hq : Fits B F q.H c)
    (center : B.Center S C) (a : p.Accept C)
    (ho : p.I ≤ fil p.H C n) :
    q.I ≤ fil q.H C n := by
  by_cases ne : C = ⊤
  · rw [ne, fil_top_right]; exact le_top
  have b := (sim.accept center).mp a
  rcases le_total n (m:ℕ) with h|h
  · exact b.order.trans (fil_anti h)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact b.order
  | succ d ih =>
    exact Axis.step probes sim hp hq center ne a.le b.le ho
      (ih (ho.trans (fil_anti (Nat.le_succ _))))

end OAI.NumberTheory.Transcendence.Resolution
end
end

end

/-!
# Order detected by similarity

Complete the Hironaka trick by providing the probes for
places of schemes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData

variable {X Y : Scheme.{0}} {π : X ⟶ Sp k} {f : Y ⟶ X}
  {x : X} {y : Y} {P : Place k}

private lemma extend_ideal (C : Ideal P.A) :
    ∃ I : P.X.IdealSheafData, I.stalk P.x = C := by
  let f : Sp P.A ⟶ P.X := (P.X.ptOs P.x).hom
  have : IsPreimmersion f := inferInstanceAs (IsPreimmersion (P.X.fromSpecStalk P.x))
  let I := (Sp.ideal C).map f
  refine ⟨I, Sp.ideal_injective ?_⟩
  rw [← eval_ptOs, ideal_eval]
  exact comap_map (Sp.ideal C) f

omit [CharZero k] in
private lemma fg_here (hx : π.SmoothAt x) (I : X.IdealSheafData) :
    FGAt x I.stalk := by
  obtain ⟨U,hxU,h⟩ := hx.nhds
  have := LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ π)
  exact (fgAt_comap_iff I U.ι ⟨x,hxU⟩).mp ((I.comap U.ι).fg.fgAt _)

private lemma principal {R : Type} [CommRing R] {H T : Ideal R} (h : Cuts H T) :
    PrincipalCartier ((H ⊔ T).map (Ideal.Quotient.mk H)) := by
  obtain ⟨a, rfl⟩ := h.exists_generator
  rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, map_van]
  refine ⟨_, mem_nonZeroDivisors_iff_left.mpr ?_, rfl⟩
  intro b
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem]
  exact h.cancel_mem rfl

private lemma cuts_bot {R : Type} [CommRing R] {I : Ideal R}
    (h : PrincipalCartier I) : Cuts ⊥ I := by
  obtain ⟨a,ha,rfl⟩ := h
  exact Cuts.of_van (mem_nonZeroDivisors_iff_left.mp ha)

private lemma move_reflects {Q : Place k} (s : Move P Q)
    {H : Ideal P.A} (le : H ≤ s.C)
    (pc : PrincipalCartier (s.C.map (Ideal.Quotient.mk H)))
    (g : Q.A →+* P.A ⧸ H) (e : g.comp s.φ = Ideal.Quotient.mk H) :
    (s.strict H ⊔ s.E).comap s.φ ≤ s.C := by
  have ee : s.E.map g = s.C.map (Ideal.Quotient.mk H) := by
    rw [Move.E, Ideal.map_map, e]
  have eh : (s.strict H).map g = ⊥ := by
    apply (cuts_bot pc).cancel_eq
    rw [← ee, ← Ideal.map_mul, ← s.map_eq le, Ideal.map_map, e, Ideal.map_quotient_self]
    simp
  refine le_trans (Ideal.comap_mono (Ideal.le_comap_map (f := g))) ?_
  rw [Ideal.map_sup, ee, eh, bot_sup_eq, Ideal.comap_comap, e, Ideal.comap_map_mk le]

private lemma support_retract {R : Type} [CommRing R] [IsLocalRing R]
    (q : X.Os x →+* R) [IsLocalHom q]
    (a : Y.pt R) (ea : f.pt a = (X.ptOs x).map q) :
    ∃ h : f a.support = x, a.evalOs.comp (f.mapOs' _ _ h) = q := by
  have h : f a.support = x := by
    rw [← pt.support_pt, ea, pt.support_map, pt.support_ptOs]
  refine ⟨h, (pt.evalOs'_pt f a _ _ rfl h).symm.trans ?_⟩
  apply ptOs_map_injective x
  erw [pt.ptOs_map_evalOs']
  exact ea

private lemma exists_lift {R : Type} [CommRing R] [IsLocalRing R]
    (q : X.Os x →+* R) [IsLocalHom q] {I : X.IdealSheafData} (b : I.IsBlowup f)
    (pc : PrincipalCartier ((I.stalk x).map q)) :
    ∃ (y : Y) (h : f y = x) (g : Y.Os y →+* R), g.comp (f.mapOs' _ _ h) = q := by
  have : (I.comap ((X.ptOs x).map q).hom).IsCartier := by
    rw [← ideal_eval, eval_map, eval_ptOs]
    exact Sp.isCartier_ideal _ pc
  let a : Y.pt R := ⟨b.lift _ this⟩
  obtain ⟨h,e⟩ := support_retract q a (f := f) (pt.ext (b.lift_fac _ this))
  exact ⟨_,h,_,e⟩

private lemma watch (hx : π.SmoothAt x) (H C : Ideal (X.Os x)) (le : H ≤ C)
    (hc : Neat (P := site hx) C) (ne : C ≠ ⊤)
    (pc : PrincipalCartier (C.map (Ideal.Quotient.mk H))) :
    ∃ Q, ∃ s : Move (site hx) Q, s.Watch H C := by
  obtain ⟨I, eq⟩ := extend_ideal (P := site hx) C
  change X.IdealSheafData at I
  change I.stalk x = C at eq
  subst C
  obtain ⟨Y,f,b⟩ := I.exists_isBlowup
  obtain ⟨y,e,g,w⟩ : ∃ (y : Y) (h : f y = x) (g : Y.Os y →+* X.Os x ⧸ H),
      g.comp (f.mapOs' _ _ h) = Ideal.Quotient.mk H := by
    have : Nontrivial (X.Os x ⧸ H) := Ideal.Quotient.nontrivial_iff.mpr (proper_of_le le ne)
    have : IsLocalRing (X.Os x ⧸ H) := .of_surjective' _ Ideal.Quotient.mk_surjective
    have : IsLocalHom (Ideal.Quotient.mk H) := .of_surjective _ Ideal.Quotient.mk_surjective
    exact exists_lift _ b pc
  subst x
  have fg := fg_here hx I
  have hy := blow_smooth hx b fg hc
  let s := blowMove hx hy rfl b fg hc
  exact ⟨_,s,rfl,move_reflects s le pc g w⟩

private lemma line_of_retract (hx : π.SmoothAt x)
    (h : f y = x) (w : Unit → Y.Os y) (hw : f.Coord y w)
    (g : Y.Os y →+* X.Os x) (e : g.comp (f.mapOs' _ _ h) = RingHom.id _)
    (gw : ∀ i, g (w i) = 0) :
    ∃ Q, ∃ s : Move (site hx) Q, ∃ T, s.Line T := by
  subst x
  let Q := site (hw.smoothAt.comp hx)
  let s : Move (site hx) Q := {
    C := ⊤
    neat := neat_top
    φ := f.mapOs y
    scalar := site_scalar ..
    passive := fun _ _ _ _ hz => Hom.Coord.precomp hz hw.smoothAt
    isLocal := fun hh => (hh rfl).elim
    changeCoord := fun hh => (hh rfl).elim }
  refine ⟨Q,s,gen w,rfl,?_,?_⟩
  · intro H c hc
    by_cases ne : H = ⊤
    · rw [ne, Ideal.map_top, top_sup_eq]; exact clean_top
    obtain ⟨z,hz,rfl⟩ := hc ne
    have hzw : Q.Coord (Sum.elim (s.φ ∘ z) w) := hw.comp hz
    erw [map_gen, ← gen_elim]
    simpa only [Nat.card_sum, Nat.card_fin, Nat.card_unique] using hzw.clean
  · intro H
    change Q.A →+* (site hx).A at g
    change g.comp s.φ = RingHom.id _ at e
    refine le_trans (Ideal.comap_mono (Ideal.le_comap_map (f := g))) ?_
    erw [Ideal.map_sup, Ideal.map_map, Ideal.comap_comap, e,
      Ideal.comap_id, Ideal.map_id, map_gen, sup_le_iff]
    refine ⟨le_rfl, gen_le.mpr fun i => ?_⟩
    have : (g ∘ w) i = 0 := gw i
    exact this.symm ▸ H.zero_mem

private lemma line (hx : π.SmoothAt x) :
    ∃ Q, ∃ s : Move (site hx) Q, ∃ T, s.Line T := by
  obtain ⟨a,e,h⟩ := AffineSpace.exists_pt_raw (X.ptOs x) (fun _ : Unit => 0)
  obtain ⟨he,eq⟩ := support_retract (RingHom.id (X.Os x)) a (e.trans (pt.map_id _).symm)
  exact line_of_retract hx he _ (AffineSpace.chart _).coord _ eq h

lemma has_probes : Probes k where
  line P := line P.smooth
  watch {P H C T} _ e _ cut hc ne := by
    subst C
    exact watch P.smooth H _ le_sup_left hc ne (principal cut)

/-- Orders along accepted centers are intrinsic under similarity. -/
lemma Similar.order_iff {B : Border P} {C : Ideal P.A} {F S : Finset ℕ}
    {c : ℕ} {m : ℕ+} {p q : Problem P m}
    (sim : Similar B p q)
    (hp : Fits B F p.H c) (hq : Fits B F q.H c)
    (center : B.Center S C) (a : p.Accept C) (n : ℕ) :
    p.I ≤ fil p.H C n ↔ q.I ≤ fil q.H C n :=
  ⟨sim.order_of_probes has_probes hp hq center a,
    sim.symm.order_of_probes has_probes hq hp center ((sim.accept center).mp a)⟩

end OAI.NumberTheory.Transcendence.Resolution
