module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.RingTheory.Ideal.GoingUp
public import OAI.NumberTheory.Transcendence.Arith.Artin.ScalarAction
public import OAI.NumberTheory.Transcendence.Arith.Artin.Open
public import OAI.NumberTheory.Transcendence.Arith.Artin.Decompose
public import OAI.NumberTheory.Transcendence.Arith.Artin.Additive

section
-- merged from OAI.NumberTheory.Transcendence.Arith.Artin.BrauerGroup

/-!
# Group lemmas for Brauer induction

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin.Brauer

variable {G : Type} [Group G]


open scoped IsMulCommutative in
lemma nil_of_comm [IsMulCommutative G] : Group.IsNilpotent G :=
  inferInstanceAs (Group.IsNilpotent G)

lemma nil_sup_center (H : Subgroup G) [Group.IsNilpotent H] :
    Group.IsNilpotent ↥(H ⊔ Subgroup.center G) := by
  let Z := Subgroup.center G
  have : Group.IsNilpotent Z := nil_of_comm
  let f : H × Z →* ↥(H ⊔ Z) := {
    toFun := fun x => ⟨x.1.val * x.2.val, Subgroup.mem_sup_of_normal_right.mpr
      ⟨_,x.1.prop,_,x.2.prop,rfl⟩⟩
    map_one' := Subtype.ext (one_mul _)
    map_mul' := fun x y => Subtype.ext (by
      change (x.1.val * y.1.val) * (x.2.val * y.2.val) =
        (x.1.val * x.2.val) * (y.1.val * y.2.val)
      rw [mul_assoc, ← mul_assoc y.1.val, Subgroup.mem_center_iff.mp x.2.prop y.1.val,
        mul_assoc, mul_assoc]) }
  apply Group.nilpotent_of_surjective f
  intro x
  obtain ⟨y,hy,z,hz,e⟩ := Subgroup.mem_sup_of_normal_right.mp x.prop
  exact ⟨(⟨y,hy⟩,⟨z,hz⟩),Subtype.ext e⟩

variable [Finite G]

/-- High p-power projection. -/
lemma exists_projection (p : ℕ) :
    ∃ k : ℕ, (∀ g : G, (g ^ (p^k)) ^ (p^k) = g ^ (p^k)) ∧
      (∀ g : G, (∃ i : ℕ, g ^ (p^i) = 1) → g ^ (p^k) = 1) := by
  let f (i : ℕ) (g : G) := g ^ (p ^ (2 ^ i))
  obtain ⟨i,j,hij,he⟩ : ∃ i j, i < j ∧ f i = f j := by
    obtain ⟨i,j,h,h'⟩ := Finite.exists_ne_map_eq_of_infinite f
    exact h.lt_or_gt.elim (fun e => ⟨_,_,e,h'⟩) (fun e => ⟨_,_,e,h'.symm⟩)
  have hij' : 2^i * 2 ≤ (2 : ℕ)^j := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) hij
  let k := 2^j - 2^i
  have hk : 0 < k := by have := Nat.lt_two_pow_self (n := i); omega
  have hs (g : G) : (g ^ (p^k)) ^ (p^k) = g ^ (p^k) := by
    rw [← pow_mul, ← pow_add]
    let t := k - 2^i
    have e1 : k+k = 2^j + t := by omega
    have e2 : k = 2^i + t := by omega
    rw [e1, e2, pow_add, pow_add, pow_mul, pow_mul]
    exact congrArg (· ^ (p ^ t)) (congrFun he.symm g)
  refine ⟨k,hs,?_⟩
  rintro g ⟨n,hn⟩
  induction n generalizing g with
  | zero =>
    rw [pow_zero, pow_one] at hn
    rw [hn, one_pow]
  | succ n ih =>
    rw [← hs]
    apply ih
    rw [← pow_mul, ← pow_add, show k+n = n.succ + (k-1) by omega, pow_add, pow_mul, hn, one_pow]

set_option maxHeartbeats 1000000 in
lemma sylow_fixed_count {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    {g : G} {n : ℕ} (h : g ^ (p^n) = 1) :
    ¬p ∣ Nat.card {t : G ⧸ (P : Subgroup G) // g • t = t} := by
  classical
  let X := G ⧸ (P : Subgroup G)
  let := Fintype.ofFinite X
  let f := MulAction.toEndHom (M := G) (α := X)
  have hf : f g ^ (p ^ n) = 1 := by rw [← map_pow, h, map_one]
  have hm : Nat.card X ≡ Nat.card (Function.fixedPoints (f g)) [MOD p] := by
    simpa only [← Nat.card_eq_fintype_card] using
      Equiv.Perm.card_fixedPoints_modEq (f := f g) (p := p) (n := n) hf
  exact fun hd => P.not_dvd_index (Nat.modEq_zero_iff_dvd.mp (hm.trans (Nat.modEq_zero_iff_dvd.mpr hd)))

end Artin.Brauer

end OAI.NumberTheory.Transcendence
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Arith.Artin.BrauerInterpolate

/-!
# Interpolation with integral coefficients

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {k : Type} [Field k]

namespace Artin.Brauer

/-- Unit criterion. An additive subgroup closed under products contains 1
if for each prime p one can manufacture a natural number prime to p
as a finite linear combination with integral (over ℤ) coefficients. -/
theorem one_mem_of_relations (T : AddSubgroup k)
    (hT : ∀ a ∈ T, ∀ b ∈ T, a * b ∈ T)
    (h : ∀ p : ℕ, p.Prime →
      ∃ (c : ℕ) (ι : Type) (_ : Fintype ι) (r t : ι → k),
        ¬p ∣ c ∧ (∀ i, IsIntegral ℤ (r i)) ∧ (∀ i, t i ∈ T) ∧
        (c : k) = ∑ i, r i * t i) : 1 ∈ T := by
  by_contra hn
  let R : Subring k := {
    carrier := {x | ∀ t ∈ T, x * t ∈ T}
    zero_mem' t _ := by rw [zero_mul]; exact T.zero_mem
    one_mem' t ht := by rwa [one_mul]
    add_mem' ha hb t ht := by rw [add_mul]; exact T.add_mem (ha _ ht) (hb _ ht)
    neg_mem' ha t ht := by rw [neg_mul]; exact T.neg_mem (ha _ ht)
    mul_mem' ha hb t ht := by rw [mul_assoc]; exact ha _ (hb _ ht) }
  let I : Ideal R := {
    carrier := {a | (a:k) ∈ T}
    zero_mem' := T.zero_mem
    add_mem' := T.add_mem
    smul_mem' x y hy := x.prop _ hy }
  obtain ⟨M,hM,hle⟩ := I.exists_le_maximal (mt (I.eq_top_iff_one).mp hn)
  let B := integralClosure R k
  obtain ⟨Q,hQ,e⟩ := M.exists_ideal_over_maximal_of_isIntegral (S := B)
    (by
      intro x hx
      have he : x = 0 := Subtype.ext (congrArg B.val (show algebraMap R B x = 0 from hx))
      exact he.symm ▸ M.zero_mem)
  rw [← e] at hle
  obtain ⟨p,hp,hd⟩ : ∃ p : ℕ, p.Prime ∧ ∀ c : ℕ, (c : B ⧸ Q) = 0 → p ∣ c := by
    rcases CharP.exists' (B ⧸ Q) with hc|⟨p,hp,hc⟩
    · exact ⟨2,Nat.prime_two,fun _ he => (Nat.cast_eq_zero.mp he).symm ▸ dvd_zero _⟩
    · exact ⟨p,hp.out,fun c => (CharP.cast_eq_zero_iff _ p c).mp⟩
  obtain ⟨c,ι,_,r,t,hc,hr,ht,hct⟩ := h p hp
  apply hc (hd c _)
  rw [← map_natCast (Ideal.Quotient.mk Q), Ideal.Quotient.eq_zero_iff_mem]
  let r' (i : ι) : B := ⟨r i, (hr i).tower_top⟩
  let t' (i : ι) : R := ⟨t i, hT _ (ht i)⟩
  have eq : (c : B) = ∑ i, r' i * algebraMap R B (t' i) := by
    apply (show Function.Injective B.val from Subtype.val_injective)
    rw [map_natCast, map_sum]
    exact hct
  rw [eq]
  exact Q.sum_mem fun i _ => Q.mul_mem_left _ (hle (show t' i ∈ I from ht i))

theorem one_mem_of_eval {G : Type} [Finite G] (S : AddSubgroup (G → k))
    (hS : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S)
    (h : ∀ g, 1 ∈ S.map (Pi.evalAddMonoidHom _ g)) : 1 ∈ S := by
  classical
  have aux (s : Finset G) : ∃ a ∈ S, ∀ g ∈ s, a g = 1 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,S.zero_mem,by simp⟩
    | insert g _ _ ih =>
      obtain ⟨a,ha,e⟩ := ih
      obtain ⟨b,hb,hb1⟩ := h g
      change b g = 1 at hb1
      refine ⟨a + b - a * b, S.sub_mem (S.add_mem ha hb) (hS a ha b hb), fun x hx => ?_⟩
      change a x + b x - a x * b x = 1
      rcases Finset.mem_insert.mp hx with rfl|h'
      · rw [hb1, mul_one, add_sub_cancel_left]
      · rw [e _ h', one_mul, add_sub_cancel_right]
  let := Fintype.ofFinite G
  obtain ⟨a,ha,e⟩ := aux Finset.univ
  exact (show a = 1 from funext fun g => e g (Finset.mem_univ _)) ▸ ha

end Artin.Brauer

end OAI.NumberTheory.Transcendence
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Arith.Artin.BrauerPush

/-!
# Push and pull of representations of finite groups

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin

variable {k : Type} [Field k]
  {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
  {G' : Type} [Group G'] [TopologicalSpace G'] [DiscreteTopology G'] [Finite G']
  {G'' : Type} [Group G''] [TopologicalSpace G''] [DiscreteTopology G''] [Finite G'']
  (A : Artin k G) (B : Artin k G') (f : G →* G')

abbrev pull (B : Artin k G') (f : G →* G') : Artin k G :=
  B.comp f continuous_of_discreteTopology

abbrev push (A : Artin k G) (f : G →* G') : Artin k G' :=
  A.coind f (fun _ _ => isOpen_discrete _)

abbrev pushSub {H : Subgroup G} (W : Artin k H) : Artin k G :=
  W.fromOpen (isOpen_discrete _)


omit [Finite G] [DiscreteTopology G'] [Finite G'] in
theorem irred_pull (hf : Function.Surjective f) :
    (B.pull f).Irred ↔ B.Irred :=
  B.irred_comp _ _ hf

omit [DiscreteTopology G] [Finite G] in
theorem Acts.push {A : Artin k G} {x : G} {c : k} (h : A.Acts x c)
    (hc : f x ∈ Subgroup.center G') : (A.push f).Acts (f x) c := by
  rw [acts_iff]
  intro v
  refine Subtype.ext (funext fun t => ?_)
  change v.val (t * f x) = c • v.val t
  rw [Subgroup.mem_center_iff.mp hc t, v.prop, h.apply]

variable [CharZero k]

theorem pair_push_left : (A.push f).pair B = A.pair (B.pull f) :=
  pair_coind ..

omit [CharZero k] [Finite G] in
theorem pair_push_right : B.pair (A.push f) = (B.pull f).pair A :=
  pair_coind_right ..

omit [Finite G] in
theorem character_push_push (f' : G' →* G'') :
    ((A.push f).push f').character = (A.push (f'.comp f)).character :=
  character_coind_trans _ _ _ continuous_of_discreteTopology _ _ continuous_of_discreteTopology

omit [Finite G] in
theorem character_pull_push (hf : Function.Surjective f) :
    ((B.pull f).push f).character = B.character :=
  character_coind_comp_of_surjective _ _ _ _ hf

theorem isAdditive_character_push :
    IsAdditive (fun A : Artin k G => (A.push f).character) :=
  isAdditive_character_coind _ _ continuous_of_discreteTopology

theorem character_push_congr {A A' : Artin k G} (h : A.character = A'.character) :
    (A.push f).character = (A'.push f).character :=
  (isAdditive_character_push f).congr h

omit [Finite G] in
/-- Induction factors through any subgroup containing the image. -/
theorem exists_pushSub (H : Subgroup G') (hf : f.range ≤ H) :
    ∃ W : Artin k H, (A.push f).character = W.pushSub.character := by
  let f' := f.codRestrict H (fun x => hf ⟨x,rfl⟩)
  exact ⟨A.push f', (A.character_push_push f' H.subtype).symm⟩

omit [Finite G] in
theorem character_through (f' : G' →* G'') (g : G →* G'')
    (he : ∀ x, f' (f x) = g x) (hf : Function.Surjective f) :
    ((B.pull f).push g).character = (B.push f').character := by
  rw [← show f'.comp f = g from MonoidHom.ext he, ← character_push_push]
  exact character_push_congr _ (character_pull_push _ _ hf)


variable {M : Type*} [AddCommMonoid M]

omit [Finite G] [Finite G'] [CharZero k] in
private theorem IsAdditive.compose {d : Artin k G' → M} (hd : IsAdditive d)
    {F : Artin k G → Artin k G'} (hF : IsAdditive (fun A => (F A).character)) :
    IsAdditive (fun A => d (F A)) where
  base := by
    rw [← hd.base]
    exact hd.congr (hF.base.trans character_null.symm)
  congr e := hd.congr (hF.congr e)
  prod A A' := by
    rw [← hd.prod]
    exact hd.congr ((hF.prod ..).trans (character_prod ..).symm)

theorem IsAdditive.compPush {d : Artin k G' → M} (hd : IsAdditive d) :
    IsAdditive (fun A => d (A.push f)) :=
  hd.compose (isAdditive_character_push f)

omit [Finite G] [Finite G'] [CharZero k] in
theorem IsAdditive.compPull {d : Artin k G → M} (hd : IsAdditive d) :
    IsAdditive (fun B => d (B.pull f)) where
  base := hd.base
  congr e := hd.congr (funext fun _ => congrFun e _)
  prod B B' := hd.prod (B.pull f) (B'.pull f)

end Artin

end OAI.NumberTheory.Transcendence
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Arith.Artin.BrauerRelation

/-!
# A local-prime relation for Brauer induction

Fix g and p. Write g = z*gₚ with z = g^(p^k) using an idempotent
power map. In the centralizer C of z, consider the permutation
character ψ on cosets of a Sylow p-subgroup P. Then ψ(gₚ) is
a natural number prime to p (fixed points modulo p).

The translate x ↦ ψ(z⁻¹*x) can be made as an integral-coefficient
combination of characters induced from nilpotent subgroups. Indeed,
induce via P·Z(C) and use the scalar action of z on its irreducibles.
Coefficients are algebraic integers (roots of unity times natural numbers).
Induce on to G; the value at g is just ψ(gₚ), since among conjugates
t⁻¹*g*t, the support needs (t⁻¹*g*t)^(p^k)=z, or t ∈ C.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin.Brauer

variable {k : Type} [Field k]
  {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
  [CharZero k] [IsAlgClosed k]

def FromNil (A : Artin k G) : Prop :=
  ∃ (H : Subgroup G) (_ : Group.IsNilpotent H) (W : Artin k H),
    A.character = W.pushSub.character


omit [IsAlgClosed k] in
lemma FromNil.push {A : Artin k G} (h : FromNil A)
    {G' : Type} [Group G'] [TopologicalSpace G'] [DiscreteTopology G'] [Finite G']
    (f : G →* G') : FromNil (A.push f) := by
  obtain ⟨H,_,W,h⟩ := h
  let u := f.comp H.subtype
  refine ⟨u.range, Group.nilpotent_of_surjective _ u.rangeRestrict_surjective, ?_⟩
  rw [character_push_congr f h]
  obtain ⟨V,e⟩ := W.exists_pushSub u u.range le_rfl
  exact ⟨V, (W.character_push_push H.subtype f).trans e⟩

omit [DiscreteTopology G] [CharZero k] [IsAlgClosed k] in
lemma integral_of_acts (i : Irr k G) {g : G} {c : k} (h : i.rep.Acts g c) :
    IsIntegral ℤ c := by
  have := i.irred.nontrivial
  apply IsIntegral.of_pow (Nat.card_pos (α := G))
  have h' : algebraMap k (Module.End k i.rep.V) c = i.rep.ρ g := h.symm
  have : c ^ Nat.card G = 1 := by
    apply (algebraMap k (Module.End k i.rep.V)).injective
    rw [map_pow, h', ← map_pow, pow_card_eq_one', map_one, map_one]
  rw [this]
  exact isIntegral_one

variable (k) in
private lemma translate {z : G} (hz : z ∈ Subgroup.center G)
    (H : Subgroup G) [Group.IsNilpotent H] (W : Artin k H) :
    ∃ (ι : Type) (_ : Fintype ι) (r : ι → k) (A : ι → Artin k G),
      (∀ i, IsIntegral ℤ (r i)) ∧ (∀ i, FromNil (A i)) ∧
      ∀ x, ∑ i, r i * (A i).character x = W.pushSub.character (z*x) := by
  let E := H ⊔ Subgroup.center G
  obtain ⟨V,e⟩ := W.exists_pushSub H.subtype E (by rw [Subgroup.range_subtype]; exact le_sup_left)
  change W.pushSub.character = (V.push E.subtype).character at e
  let y : E := ⟨z, (show Subgroup.center G ≤ E from le_sup_right) hz⟩
  have hy : y ∈ Subgroup.center E :=
    Subgroup.mem_center_iff.mpr fun g => Subtype.ext (Subgroup.mem_center_iff.mp hz g)
  choose c hc using fun i : Irr k E => i.irred.exists_acts_center hy
  let := Fintype.ofFinite (Irr k E)
  refine ⟨Irr k E,inferInstance,fun i => (V.mult i : k) * c i,fun i => i.rep.push E.subtype,
    fun i => (isIntegral_natCast _).mul (integral_of_acts i (hc i)),
    fun i => ⟨E,nil_sup_center H,i.rep,rfl⟩,fun x => ?_⟩
  have d := (isAdditive_character_push E.subtype).decomp V _ (Finset.subset_univ _)
  beta_reduce at d
  rw [e, d, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ha : (i.rep.push E.subtype).Acts z (c i) := (hc i).push _ hz
  rw [mul_assoc, Pi.smul_apply, nsmul_eq_mul, ha.mul_character]

omit [CharZero k] [IsAlgClosed k] in
private lemma induced_single (C : Subgroup G) {g : G} (hg : g ∈ C)
    {ι : Type} [Fintype ι] (A : ι → Artin k C) (r : ι → k)
    (hs : ∀ (t : G) (ht : t⁻¹*g*t ∈ C), t ∉ C →
      ∑ i, r i * (A i).character ⟨_,ht⟩ = 0) :
    ∑ i, r i * (A i).pushSub.character g = ∑ i, r i * (A i).character ⟨g,hg⟩ := by
  classical
  let := Fintype.ofFinite (G ⧸ C)
  simp_rw [pushSub, character_fromOpen, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_eq_single (QuotientGroup.mk (1 : G) : G ⧸ C)]
  · let t : G ⧸ C := QuotientGroup.mk (1 : G)
    have hmt : t.out ∈ C := by simpa using QuotientGroup.eq.mp t.out_eq.symm
    have ht : t.out⁻¹*g*t.out ∈ C := C.mul_mem (C.mul_mem (C.inv_mem hmt) hg) hmt
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dite_eq_left ht]
    let u : C := ⟨t.out⁻¹,C.inv_mem hmt⟩
    rw [show (⟨_,ht⟩ : C) = u * ⟨g,hg⟩ * u⁻¹ from Subtype.ext (by simp [u]), character_conj]
  · intro t _ hne
    split_ifs with h
    · apply hs
      intro hmt
      apply hne
      exact t.out_eq.symm.trans (Eq.symm (QuotientGroup.eq.mpr (by simpa using hmt)))
    · simp
  · simp

omit [CharZero k] [IsAlgClosed k] in
private lemma perm_zero {p : ℕ} (P : Sylow p G) (g : G)
    (hg : ∀ n : ℕ, g ^ (p ^ n) ≠ 1) :
    (triv k (P : Subgroup G)).pushSub.character g = 0 := by
  classical
  let := Fintype.ofFinite (G ⧸ (P : Subgroup G))
  rw [pushSub, character_fromOpen]
  refine Finset.sum_eq_zero fun t _ => dite_eq_right ?_
  intro ht
  obtain ⟨n,hn⟩ := P.isPGroup' ⟨_,ht⟩
  have h : (MulAut.conj t.out⁻¹ g) ^ (p ^ n) = 1 := by
    rw [MulAut.conj_apply, inv_inv]
    exact congrArg Subtype.val hn
  rw [← map_pow, map_eq_one_iff _ (MulAut.conj _).injective] at h
  exact hg n h


variable (k) in
lemma relation (g : G) (p : ℕ) (hp : p.Prime) :
    ∃ (c : ℕ) (ι : Type) (_ : Fintype ι) (r : ι → k) (A : ι → Artin k G),
      ¬p ∣ c ∧ (∀ i, IsIntegral ℤ (r i)) ∧ (∀ i, FromNil (A i)) ∧
      (c : k) = ∑ i, r i * (A i).character g := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨d,hs,hkill⟩ := exists_projection (G := G) p
  let n := p ^ d
  let C := Subgroup.centralizer ({g ^ n} : Set G)
  have hg : g ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr ((Commute.refl g).pow_right n)
  let x : C := ⟨g,hg⟩
  let z := x ^ n
  have hz' : z⁻¹ ∈ Subgroup.center C := inv_mem <| Subgroup.mem_center_iff.mpr fun y =>
    Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp y.prop)
  have test (y : C) : (z⁻¹ * y) ^ n = 1 ↔ y ^ n = z := by
    rw [Commute.mul_pow (Subgroup.mem_center_iff.mp hz' y).symm, inv_pow,
      (Subtype.ext (hs g) : z ^ n = z), inv_mul_eq_one, eq_comm]
  let P : Sylow p C := Classical.ofNonempty
  have := P.isPGroup.isNilpotent
  obtain ⟨ι,_,r,A,hr,hA,e⟩ := translate k hz' P (triv k _)
  refine ⟨_,ι,inferInstance,r,fun i => (A i).pushSub,
    sylow_fixed_count P ((test x).mpr rfl), hr, fun i => (hA i).push _, ?_⟩
  rw [induced_single C hg _ _ fun t ht hnt => (e _).trans (perm_zero _ _ fun i hi => hnt ?_), e]
  · exact (character_perm ..).symm
  have hm : (t⁻¹*g*t)^n = g^n := congrArg Subtype.val ((test _).mp
    (Subtype.ext (hkill _ ⟨i, congrArg Subtype.val hi⟩)))
  rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, eq_comm, ← inv_mul_eq_iff_eq_mul,
    ← mul_assoc]
  simpa [hm] using map_pow (MulAut.conj t⁻¹) g n

end Artin.Brauer

end OAI.NumberTheory.Transcendence
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Arith.Artin.Span

/-!
# Integral character span

A property has two-of-three if it's defined on characters, and
any two of A,B,A⊕B imply the third. Then the property propagates
from generators to integral character span. The `On`-style use
case ("on odd representations...") works simply by declaring the
property false for disallowed representations.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

variable [IsTopologicalGroup G] {P Q : Artin k G → Prop}

structure TwoOfThree (P : Artin k G → Prop) : Prop where
  base : P (null k G)
  congr {A B : Artin k G} : A.character = B.character → (P A ↔ P B)
  iff_right {A B : Artin k G} : P A → (P (A.prod B) ↔ P B)

omit [IsTopologicalGroup G] in
def charSpan (P : Artin k G → Prop) : AddSubgroup (G → k) :=
  AddSubgroup.closure (character '' {A | P A})

variable {A B C}

omit [IsTopologicalGroup G] in
lemma mem_charSpan (h : P A) : A.character ∈ charSpan P :=
  AddSubgroup.subset_closure ⟨A,h,rfl⟩

omit [IsTopologicalGroup G] in
lemma charSpan_le {S : AddSubgroup (G → k)} :
    charSpan P ≤ S ↔ ∀ A, P A → A.character ∈ S := by
  rw [charSpan, AddSubgroup.closure_le, Set.image_subset_iff]
  exact Iff.rfl

omit [IsTopologicalGroup G] in
lemma charSpan_mono (h : ∀ A, P A → Q A) : charSpan P ≤ charSpan Q :=
  charSpan_le.mpr fun A ha => mem_charSpan (h A ha)


namespace TwoOfThree

variable (h : TwoOfThree P)
include h

lemma prod (ha : P A) (hb : P B) : P (A.prod B) := (h.iff_right ha).mpr hb

lemma diff {x} (hx : x ∈ charSpan P) :
    ∃ A B, P A ∧ P B ∧ x = A.character - B.character := by
  induction hx using AddSubgroup.closure_induction with
  | mem _ hm =>
    obtain ⟨A,ha,rfl⟩ := hm
    exact ⟨A,_,ha,h.base,by rw [character_null, sub_zero]⟩
  | zero => exact ⟨_,_,h.base,h.base,(sub_self _).symm⟩
  | neg _ _ ih =>
    obtain ⟨A,B,ha,hb,rfl⟩ := ih
    exact ⟨B,A,hb,ha,neg_sub ..⟩
  | add _ _ _ _ i j =>
    obtain ⟨A,B,ha,hb,rfl⟩ := i
    obtain ⟨C,D,hc,hd,rfl⟩ := j
    exact ⟨_,_,h.prod ha hc,h.prod hb hd, by rw [character_prod, character_prod, sub_add_sub_comm]⟩

lemma mem_span : A.character ∈ charSpan P ↔ P A := by
  refine ⟨fun ha => ?_, mem_charSpan⟩
  obtain ⟨C,B,hc,hb,e⟩ := h.diff ha
  rw [← h.iff_right hb]
  exact (h.congr (A := B.prod A) (B := C) (by rw [character_prod, e, add_sub_cancel])).mpr hc

lemma of_span (ha : A.character ∈ charSpan Q) (hq : ∀ B, Q B → P B) : P A :=
  h.mem_span.mp (charSpan_mono hq ha)

end TwoOfThree

@[to_additive (dont_translate := k G)]
lemma IsMultiplicative.twoOfThree {M : Type*} [CommMonoid M] {f : Artin k G → M}
    (hf : IsMultiplicative f) :
    TwoOfThree (fun A => f A = 1) where
  base := hf.base
  congr e := by rw [hf.congr e]
  iff_right h := by rw [hf.prod, h, one_mul]

@[to_additive (dont_translate := k G)]
lemma IsMultiplicative.of_span {M : Type*} [CommMonoid M] {f : Artin k G → M}
    (hf : IsMultiplicative f)
    (ha : A.character ∈ charSpan P)
    (h : ∀ B, P B → f B = 1) : f A = 1 :=
  hf.twoOfThree.of_span ha h

end Artin

end OAI.NumberTheory.Transcendence
end
end

end

/-!
# Integral Brauer induction from nilpotent subgroups

By `Interpolate`, to show 1 is in the character span it suffices,
for each g and p, to give some linear combination with algebraic
integer coefficients whose value at g is a natural number prime to p.
This is exactly `relation`; the relevant multiplicative closure
comes from the projection formula.

As usual once 1 is in the span so is every character, again by
projection formula.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin.Brauer

variable {k : Type} [Field k]
  {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
  [CharZero k]

abbrev nilSpan (k : Type) [Field k]
    (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G] :
    AddSubgroup (G → k) :=
  charSpan FromNil

lemma FromNil.tensor {A : Artin k G} (h : FromNil A) (B : Artin k G) :
    FromNil (A.tensor B) := by
  obtain ⟨H,hH,W,e⟩ := h
  refine ⟨H,hH,W.tensor (B.restrict H),?_⟩
  rw [character_tensor, e, ← character_tensor]
  exact (W.character_tensor_coind B _ _ _).symm

lemma nil_mul_char {x} (hx : x ∈ nilSpan k G) (A : Artin k G) :
    x * A.character ∈ nilSpan k G := by
  let S := (nilSpan k G).comap (AddMonoidHom.mulRight A.character)
  refine (charSpan_le (S := S)).mpr ?_ hx
  intro B h
  change B.character * A.character ∈ nilSpan k G
  rw [← character_tensor]
  exact mem_charSpan (h.tensor A)


lemma nil_mul {x y} (hx : x ∈ nilSpan k G) (hy : y ∈ nilSpan k G) :
    x * y ∈ nilSpan k G :=
  (charSpan_le (S := (nilSpan k G).comap (AddMonoidHom.mulLeft x))).mpr
    (fun _ _ => nil_mul_char hx _) hy

variable [IsAlgClosed k]

variable (k G) in
lemma one_mem_nilSpan : 1 ∈ nilSpan k G := by
  refine one_mem_of_eval _ (fun _ hx _ hy => nil_mul hx hy) fun g =>
    one_mem_of_relations _ ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ⟨x*y,nil_mul hx hy,rfl⟩
  · intro p hp
    obtain ⟨c,ι,_,r,A,hc,hr,hA,e⟩ := relation k g p hp
    exact ⟨c,ι,inferInstance,r,fun i => (A i).character g,hc,hr,
      fun i => ⟨_,mem_charSpan (hA i),rfl⟩,e⟩

theorem mem_nilSpan (A : Artin k G) : A.character ∈ nilSpan k G := by
  simpa only [one_mul] using nil_mul_char (one_mem_nilSpan k G) A

theorem vanishes_of_nilpotent {M : Type*} [AddCommMonoid M] {f : Artin k G → M}
    (hf : IsAdditive f)
    (h : ∀ (H : Subgroup G) [Group.IsNilpotent H] (W : Artin k H), f W.pushSub = 0)
    (A : Artin k G) : f A = 0 := by
  apply hf.of_span (mem_nilSpan A)
  rintro B ⟨H,hH,W,e⟩
  rw [hf.congr e]
  exact h H W

end Artin.Brauer

end OAI.NumberTheory.Transcendence
