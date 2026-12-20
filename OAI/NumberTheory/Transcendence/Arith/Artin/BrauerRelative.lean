module

public import OAI.NumberTheory.Transcendence.Arith.Artin.Open
public import OAI.NumberTheory.Transcendence.Arith.Artin.BrauerNilpotent
public import OAI.NumberTheory.Transcendence.Arith.Artin.Line

section
-- merged from OAI.NumberTheory.Transcendence.Arith.Artin.Inflation

/-!
# Inflation of inductions

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin

variable {k : Type} [Field k] [CharZero k]
  {G Q : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]

omit [IsTopologicalGroup G] in
lemma character_coindInflate (A : Artin k G) (b : G →* Q)
    (hb : Function.Surjective b) (bc : Continuous b) (bo : IsOpenMap b)
    (hk : b.ker ≤ A.ρ.ker) :
    ((A.coind b bo).comp b bc).character = A.character := by
  let B := A.descend b hb bo hk
  have h : B.comp b bc = A := descend_comp ..
  rw [← h]
  ext
  rw [character_comp, character_comp, character_coind_comp_of_surjective _ _ _ _ hb]


variable [CompactSpace G]
  {H P : Type} [Group H] [TopologicalSpace H]
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]

/-- A base change identity. Given a commutative square
```
       a
    H --> P
  f |     | g
    G --> Q
       b
```
of suitable groups, if a,b are surjective and f maps ker(a) onto ker(b),
then induction along g pulls back to induction along f.
-/
theorem character_inflation (W : Artin k P) (f : H →* G) (g : P →* Q)
    (a : H →* P) (b : G →* Q)
    (fc : Continuous f) (fo : IsOpenMap f)
    (gc : Continuous g) (go : IsOpenMap g)
    (ac : Continuous a) (ao : IsOpenMap a)
    (bc : Continuous b) (bo : IsOpenMap b)
    (ha : Function.Surjective a) (hb : Function.Surjective b)
    (he : b.comp f = g.comp a) (hk : b.ker ≤ a.ker.map f) :
    ((W.comp a ac).coind f fo).character =
      ((W.coind g go).comp b bc).character := by
  let A := (W.comp a ac).coind f fo
  have h : b.ker ≤ A.ρ.ker := by
    apply le_ker_coind
    refine hk.trans (Subgroup.map_mono ?_)
    intro t ht
    change W.ρ (a t) = 1
    rw [show a t = 1 from ht, map_one]
  change A.character = _
  rw [← character_coindInflate A b hb bc bo h]
  have eq : (A.coind b bo).character = (W.coind g go).character := by
    rw [← character_coind_congr g go gc
      (character_coind_comp_of_surjective W a ao ac ha)]
    unfold A
    rw [character_coind_trans _ _ _ fc _ _ bc, character_coind_trans _ _ _ ac _ _ gc]
    congr 2
  exact funext fun x => congrFun eq _

end Artin

end OAI.NumberTheory.Transcendence
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Arith.Artin.BrauerSupport

/-!
# Support through a quotient

Consider an additive invariant of representations of a finite group.
`Supported` means it vanishes on irreps nontrivial on a given subgroup.
For support on ker(f), pushing along f detects vanishing at zero.
Moreover if the invariant vanishes on pushforwards along e,
it vanishes everywhere provided f∘e has range equal to f's.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin

variable {k : Type} [Field k]
  {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G] [CharZero k]
  {Q : Type} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q] [Finite Q]
  {M : Type*} [AddCommMonoid M]

def Supported (N : Subgroup G) (d : Artin k G → M) : Prop :=
  ∀ A : Artin k G, A.Irred → ¬ N ≤ A.ρ.ker → d A = 0

variable {A : Artin k G} (f : G →* Q) {d : Artin k G → M}

theorem Irred.dim_push_zero (h : A.Irred) (hk : ¬ f.ker ≤ A.ρ.ker) :
    (A.push f).dim = 0 := by
  by_contra hp
  have hp' := (A.push f).pair_self_pos (Nat.pos_of_ne_zero hp)
  rw [pair_push_left] at hp'
  obtain ⟨w,hw⟩ := h.pair_pos_iff.mp hp'
  apply hk
  refine le_trans ?_ (ker_le_of_injective w hw)
  intro g hg
  change (A.push f).ρ (f g) = 1
  rw [show f g = 1 from hg, map_one]

theorem IsAdditive.supported_push {d : Artin k Q → M} (hd : IsAdditive d) :
    Supported f.ker (fun A => d (A.push f)) :=
  fun _ h hk => hd.all.of_dim_zero (h.dim_push_zero f hk)

theorem IsAdditive.eq_of_irred {d' : Artin k G → M}
    (hd : IsAdditive d) (hd' : IsAdditive d')
    (he : ∀ A : Artin k G, A.Irred → d A = d' A) (A : Artin k G) : d A = d' A := by
  induction A using induction_on with
  | zero => rw [hd.base, hd'.base]
  | irred A h => exact he _ h
  | prod _ _ i j => rw [hd.prod, hd'.prod, i, j]
  | iso A B e i => rwa [← hd.congr e.character, ← hd'.congr e.character]

namespace Supported

omit [Finite G] [DiscreteTopology G] [CharZero k] in
lemma mono {N N' : Subgroup G} (h : Supported N d) (he : N' ≤ N) :
    Supported N' d :=
  fun A ha hk => h A ha (fun hn => hk (he.trans hn))

variable (h : Supported f.ker d) (hd : IsAdditive d)
include h hd

/-- A supported invariant factors through pushforward. -/
theorem projects (hf : Function.Surjective f) (A : Artin k G) :
    d A = d ((A.push f).pull f) := by
  refine hd.eq_of_irred ((hd.compPull f).compPush f) ?_ A
  intro B hb
  by_cases hk : f.ker ≤ B.ρ.ker
  · exact hd.congr (B.character_coindInflate f hf _ _ hk).symm
  rw [h B hb hk]
  exact ((hd.compPull f).supported_push f B hb hk).symm

lemma projects_range (A : Artin k G) :
    d A = d ((A.push f.rangeRestrict).pull f.rangeRestrict) :=
  projects f.rangeRestrict (by rwa [MonoidHom.ker_rangeRestrict]) hd f.rangeRestrict_surjective A

/-- If the pushforward vanishes, so does the invariant. -/
theorem zero_of_dim_push_zero (ha : (A.push f).dim = 0) : d A = 0 := by
  rw [h.projects_range f hd]
  apply (hd.compPull f.rangeRestrict).all.of_dim_zero
  have he : (A.push f.rangeRestrict).pushSub.character = (A.push f).character :=
    character_push_push ..
  rw [← dim_eq_of_character_eq _ _ he, pushSub, dim_fromOpen] at ha
  exact (mul_eq_zero.mp ha).resolve_left Subgroup.FiniteIndex.index_ne_zero

variable {H : Type} [Group H] [TopologicalSpace H] [DiscreteTopology H]

/-- Ascent of vanishing through subgroups with same image. -/
theorem ascend (e : H →* G)
    (he : ∀ x : G, ∃ y : H, f (e y) = f x)
    (hz : ∀ B : Artin k H, d (B.push e) = 0) (A : Artin k G) :
    d A = 0 := by
  let q := f.rangeRestrict
  have hep : Function.Surjective (q.comp e) := by
    rintro ⟨_,x,rfl⟩
    obtain ⟨y,hy⟩ := he x
    exact ⟨y,Subtype.ext hy⟩
  let B := (A.push q).pull (q.comp e)
  rw [← hz B, h.projects_range f hd A, h.projects_range f hd (B.push e)]
  refine (hd.compPull q).congr ?_
  rw [character_push_push]
  exact (character_pull_push _ _ hep).symm

end Supported

end Artin

end OAI.NumberTheory.Transcendence
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Arith.Artin.BrauerGlue

/-!
# Gluing support from proper subgroups

Suppose for every proper subgroup H containing the center, our additive
invariant composed with induction from H is supported through q
(i.e. on irreps, vanishes except on those factoring through q).
Two criteria for deducing global support, assuming the group is
not nilpotent:
* kernel of q central;
* a connectivity property on proper subgroups.

Both use determination from proper subgroups containing the center
(by Brauer induction from nilpotent subgroups).

In the connectivity case, choose a proper subgroup hitting the quotient,
subtract off an invariant factoring through the quotient so as to have
complete vanishing on induction from that subgroup; propagate such
vanishing down along inclusions, up along inclusions preserving image
in the quotient, and by conjugation.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin

variable {k : Type} [Field k]
  {G Q : Type} [Group G] [Group Q]
  {M : Type*} [AddCommGroup M]

namespace Brauer

/-- Rules for propagating vanishing. -/
structure Propagation (q : G →* Q) (P : Subgroup G → Prop) : Prop where
  down {H K} : H ≤ K → P K → P H
  twist {H K} (g : G) : (∀ x ∈ H, g*x*g⁻¹ ∈ K) → P K → P H
  up {H K} : H ≤ K → Subgroup.center G ≤ K → K ≠ ⊤ →
    K.map q ≤ H.map q → P H → P K

/-- Connectivity criterion. -/
def Glues (q : G →* Q) : Prop :=
  ∃ B : Subgroup G, Subgroup.center G ≤ B ∧ B ≠ ⊤ ∧ B.map q = ⊤ ∧
    ∀ P, Propagation q P → P B →
      ∀ H, Subgroup.center G ≤ H → H ≠ ⊤ → P H

end Brauer


variable [TopologicalSpace G] [DiscreteTopology G] [Finite G] [CharZero k]

lemma character_push_conj (A : Artin k G) (g : G) :
    (A.push (MulAut.conj g).toMonoidHom).character = A.character := by
  rw [character_eq_iff]
  intro i
  rw [mult, pair_push_right]
  exact pair_congr_left _ (funext fun t => i.rep.character_conj g t)

def VanishesFrom (d : Artin k G → M) (H : Subgroup G) : Prop :=
  ∀ W : Artin k H, d W.pushSub = 0

def LocalSupport (q : G →* Q) (d : Artin k G → M) : Prop :=
  ∀ H : Subgroup G, Subgroup.center G ≤ H → H ≠ ⊤ →
    Supported (q.comp H.subtype).ker (fun W : Artin k H => d W.pushSub)

variable {d d' : Artin k G → M}

lemma VanishesFrom.down (hd : IsAdditive d) {H K : Subgroup G} (e : H ≤ K)
    (h : VanishesFrom d K) : VanishesFrom d H := by
  intro W
  obtain ⟨V,he⟩ := W.exists_pushSub H.subtype K (by rwa [Subgroup.range_subtype])
  exact (hd.congr he).trans (h V)


lemma VanishesFrom.twist (hd : IsAdditive d) {H K : Subgroup G} (g : G)
    (e : ∀ x ∈ H, g*x*g⁻¹ ∈ K)
    (h : VanishesFrom d K) : VanishesFrom d H := by
  intro W
  obtain ⟨V,hv⟩ := W.exists_pushSub ((MulAut.conj g).toMonoidHom.comp H.subtype) K (by
    rintro _ ⟨x,rfl⟩
    exact e _ x.prop)
  rw [← character_push_push, character_push_conj] at hv
  exact (hd.congr hv).trans (h V)

omit [CharZero k] [Finite G] in
private theorem IsAdditive.sub (hd : IsAdditive d) (hd' : IsAdditive d') :
    IsAdditive (fun A => d A - d' A) where
  base := by rw [hd.base, hd'.base, sub_zero]
  congr e := by rw [hd.congr e, hd'.congr e]
  prod _ _ := by rw [hd.prod, hd'.prod, add_sub_add_comm]

lemma eq_of_proper [IsAlgClosed k] (hn : ¬ Group.IsNilpotent G)
    (hd : IsAdditive d) (hd' : IsAdditive d')
    (h : ∀ H, Subgroup.center G ≤ H → H ≠ ⊤ →
      VanishesFrom (fun A => d A - d' A) H) :
    d = d' := by
  funext A
  rw [← sub_eq_zero]
  apply Brauer.vanishes_of_nilpotent (hd.sub hd')
  intro H hH
  apply VanishesFrom.down (hd.sub hd') le_sup_left (h (H ⊔ Subgroup.center G) le_sup_right ?_)
  intro he
  have := Brauer.nil_sup_center H
  rw [he, Group.isNilpotent_top] at this
  exact hn this


namespace LocalSupport

variable {q : G →* Q} (h : LocalSupport q d) (hd : IsAdditive d)
include h

omit [CharZero k] in
lemma mono {Q' : Type} [Group Q'] (q' : G →* Q') (hk : q'.ker ≤ q.ker) :
    LocalSupport q' d :=
  fun H hZ hne => (h H hZ hne).mono (fun t ht => hk (show H.subtype t ∈ q'.ker from ht))

variable [TopologicalSpace Q] [DiscreteTopology Q] [Finite Q]

lemma sub_push {b : Artin k Q → M} (hb : IsAdditive b) :
    LocalSupport q (fun A => d A - b (A.push q)) := by
  intro H hZ hne W hw hk
  exact sub_eq_zero.mpr ((h H hZ hne W hw hk).trans
    ((hb.congr (W.character_push_push H.subtype q)).trans
      (hb.supported_push _ W hw hk)).symm)

include hd

lemma propagates : Brauer.Propagation q (VanishesFrom d) where
  down := VanishesFrom.down hd
  twist := VanishesFrom.twist hd
  up {H K} e hZ hne hi hH W :=
    (h K hZ hne).ascend _ (hd.compPush K.subtype) (Subgroup.inclusion e)
      (fun x => by
        obtain ⟨y,hy,he⟩ := hi ⟨_,x.prop,rfl⟩
        exact ⟨⟨y,hy⟩,he⟩)
      (fun V => (hd.congr (V.character_push_push _ K.subtype)).trans (hH V)) W

/-- Primitive obstruction. -/
lemma zero_of_induced {A : Artin k G} (ha : A.Irred) (hk : ¬q.ker ≤ A.ρ.ker)
    (H : Subgroup G) (hZ : Subgroup.center G ≤ H) (hne : H ≠ ⊤)
    (W : Artin k H) (e : A.character = W.pushSub.character) :
    d A = 0 := by
  rw [hd.congr e]
  apply (h H hZ hne).zero_of_dim_push_zero _ (hd.compPush H.subtype)
  rw [← ha.dim_push_zero q hk]
  exact dim_eq_of_character_eq _ _
    ((W.character_push_push H.subtype q).symm.trans (character_push_congr q e.symm))

variable [IsAlgClosed k]

theorem of_glues (hn : ¬Group.IsNilpotent G) (hg : Brauer.Glues q) :
    Supported q.ker d := by
  obtain ⟨B,hZ,hne,hB,prop⟩ := hg
  let u := q.comp B.subtype
  have hu : Function.Surjective u := by
    intro x
    obtain ⟨y,hy,e⟩ := show x ∈ B.map q by rw [hB]; trivial
    exact ⟨⟨y,hy⟩,e⟩
  let b := fun V : Artin k Q => d ((V.pull u).pushSub)
  have hb : IsAdditive b := (hd.compPush B.subtype).compPull u
  suffices d = (fun A => b (A.push q)) by
    rw [this]
    exact hb.supported_push q
  refine eq_of_proper hn hd (hb.compPush q)
    (prop _ ((h.sub_push hb).propagates (hd.sub (hb.compPush q))) ?_)
  intro W
  apply sub_eq_zero.mpr
  exact ((h B hZ hne).projects u (hd.compPush B.subtype) hu W).trans
    (hb.congr (W.character_push_push B.subtype q).symm)

theorem of_central (hn : ¬Group.IsNilpotent G) (hq : Function.Surjective q)
    (hk : q.ker ≤ Subgroup.center G) :
    Supported q.ker d := by
  let b := fun V : Artin k Q => d (V.pull q)
  have hb : IsAdditive b := hd.compPull q
  suffices d = (fun A => b (A.push q)) by
    rw [this]
    exact hb.supported_push q
  refine eq_of_proper hn hd (hb.compPush q) ?_
  intro H hZ hne W
  apply sub_eq_zero.mpr
  refine ((h H hZ hne).projects_range _ (hd.compPush H.subtype) W).trans ?_
  let u := q.comp H.subtype
  let V := W.push u.rangeRestrict
  have hker : q.ker ≤ u.rangeRestrict.ker.map H.subtype := by
    rw [MonoidHom.ker_rangeRestrict]
    exact fun g hg => ⟨⟨g,hZ (hk hg)⟩,hg,rfl⟩
  have sq : ((V.pull u.rangeRestrict).push H.subtype).character =
      ((V.push u.range.subtype).pull q).character :=
    V.character_inflation H.subtype u.range.subtype u.rangeRestrict q
      continuous_of_discreteTopology _ continuous_of_discreteTopology _ _
      (fun _ _ => isOpen_discrete _) _ (fun _ _ => isOpen_discrete _)
      u.rangeRestrict_surjective hq rfl hker
  exact (hd.congr sq).trans (hb.congr ((W.character_push_push u.rangeRestrict u.range.subtype).trans
    (W.character_push_push H.subtype q).symm))

end LocalSupport

end Artin

end OAI.NumberTheory.Transcendence
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Arith.Artin.BrauerSylow

/-!
# Subgroup connectivity via Sylow normalizers

Inspired by Lemke Oliver and Smith (arXiv:2405.08383 §2).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin.Brauer
open Subgroup

variable {G Q : Type} [Group G] [Group Q]
  {q : G →* Q} {P : Subgroup G → Prop} (r : Propagation q P)
  {p : ℕ} [Fact p.Prime]


include r in
/-- Propagate to non-full subgroups by enlarging. -/
lemma Propagation.nonfull (B : Subgroup G) (hB : B.map q = ⊤) (hb : P B)
    (H : Subgroup G) (hz : center G ≤ H) (h : H.map q ≠ ⊤) : P H := by
  let K := (H.map q).comap q
  have hk : H ≤ K := le_comap_map q H
  have hk' : K ≠ ⊤ := by
    intro e
    exact h (top_le_iff.mp ((le_of_eq hB.symm).trans ((Subgroup.map_mono
      (show B ≤ K from e.symm ▸ le_top)).trans (map_comap_le _ _))))
  refine r.down hk (r.up inf_le_right (hz.trans hk) hk' ?_ (r.down inf_le_left hb))
  intro x hx
  obtain ⟨b,hb,rfl⟩ := show x ∈ B.map q by rw [hB]; trivial
  exact ⟨b,⟨hb,show q b ∈ H.map q from map_comap_le _ _ hx⟩,rfl⟩


variable [Finite G] [IsMulCommutative Q]

open scoped IsMulCommutative in
/-- Frattini: Sylow normalizers hit abelian quotients. -/
lemma normalizer_map (q : G →* Q) (S : Sylow p G) :
    q.range ≤ (normalizer S).map q := by
  let N := (S.map q).comap q
  rw [q.range_eq_map, ← S.normalizer_sup_eq_top' (show S ≤ N from le_comap_map _ _),
    Subgroup.map_sup]
  exact sup_le le_rfl ((map_comap_le _ _).trans (Subgroup.map_mono le_normalizer))


include r in
lemma Propagation.via_normalizer
    (H : Subgroup G) (hz : center G ≤ H) (hne : H ≠ ⊤)
    (S : Sylow p H) (h : P (normalizer (S.map H.subtype))) : P H := by
  refine r.up (map_subtype_le (normalizer S)) hz hne ?_
    (r.down (le_normalizer_map _) h)
  rw [map_map]
  simpa only [MonoidHom.range_comp,range_subtype] using normalizer_map (q.comp H.subtype) S

include r in
omit [IsMulCommutative Q] in
lemma Propagation.conjugacy (S : Sylow p G) (h : P (normalizer S)) (S' : Sylow p G) :
    P (normalizer S') := by
  obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq G S' S
  exact r.twist g (fun x hx => (le_normalizer_map (H := S') (MulAut.conj g).toMonoidHom)
    ⟨_,hx,rfl⟩) h


include r in
lemma Propagation.of_sylow
    (hc : ∀ T : Subgroup G, T.Normal → IsPGroup p T → T ≤ center G)
    (S : Sylow p G) (h : P (normalizer S))
    (T : Subgroup G) (ht : IsPGroup p T) (hz : ¬ T ≤ center G) :
    P (normalizer T) := by
  revert T
  refine fun T => wellFounded_gt.induction
    (C := fun T : Subgroup G => IsPGroup p T → ¬ T ≤ center G → P (normalizer T)) T ?_
  · intro T ih ht hz
    let H : Subgroup G := normalizer T
    have hH : H ≠ ⊤ := fun e => hz (hc T (normalizer_eq_top_iff.mp e) ht)
    obtain ⟨U,hu⟩ := (ht.comap_of_injective H.subtype H.subtype_injective).exists_le_sylow
    have e : (T.comap H.subtype).map H.subtype = T :=
      (subgroupOf_map_subtype _ _).trans (inf_of_le_left le_normalizer)
    rcases (le_trans (le_of_eq e.symm) (Subgroup.map_mono hu)).eq_or_lt with eq|lt
    · suffices hn : ¬ p ∣ T.index from r.conjugacy S h (ht.toSylow hn)
      obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp ht
      have m : (T.comap H.subtype).index ≡ T.index [MOD p] :=
        Sylow.card_quotient_normalizer_modEq_card_quotient hn
      rw [map_subtype_inj.mp (e.trans eq)] at m
      exact fun hd => U.not_dvd_index ((m.dvd_iff dvd_rfl).mpr hd)
    · exact r.via_normalizer H (center_le_normalizer _) hH U
        (ih _ lt (U.isPGroup'.map _) (fun he => hz (lt.le.trans he)))


theorem glues_of_central
    (hq : Function.Surjective q) (hz : center G ≠ ⊤)
    (hc : ∀ p : ℕ, p.Prime → ∀ T : Subgroup G, T.Normal → IsPGroup p T → T ≤ center G) :
    Glues q := by
  by_cases hz' : (center G).map q = ⊤
  · refine ⟨center G,le_rfl,hz,hz',?_⟩
    intro P r hb H h h'
    exact r.up h h h' (by rw [hz']; exact le_top) hb
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (index_eq_one.not.mpr hz')
  have : Fact p.Prime := ⟨hp⟩
  let S : Sylow p G := Classical.ofNonempty
  have hs : (normalizer S).map q = ⊤ :=
    top_le_iff.mp ((q.range_eq_top_of_surjective hq).symm.le.trans (normalizer_map q S))
  refine ⟨normalizer S,center_le_normalizer _,?_,hs,?_⟩
  · intro e
    have h := hc p hp _ (normalizer_eq_top_iff.mp e) S.isPGroup'
    exact S.not_dvd_index (hd.trans ((index_dvd_of_le (Subgroup.map_mono h)).trans
      (index_map_dvd _ hq)))
  intro P r hb H h hne
  by_cases hf : H.map q = ⊤
  · let U : Sylow p H := Classical.ofNonempty
    refine r.via_normalizer H h hne U (r.of_sylow (hc p hp) S hb _ (U.isPGroup'.map _) ?_)
    intro he
    apply U.not_dvd_index
    refine hd.trans ((index_dvd_of_le (Subgroup.map_mono he)).trans ?_)
    rw [map_map]
    exact index_map_dvd _ (MonoidHom.range_eq_top.mp (by rwa [MonoidHom.range_comp,range_subtype]))

  · exact r.nonfull _ hs hb H h hf

/-- Condition coming from a faithful primitive representation. -/
def Centrality (G : Type) [Group G] : Prop :=
  ∀ H : Subgroup G, H.Normal → IsMulCommutative H → H ≤ center G

omit [Finite G] in
lemma Centrality.not_nil (h : Centrality G) (hz : center G ≠ ⊤) :
    ¬Group.IsNilpotent G := by
  intro hn
  have := QuotientGroup.nontrivial_iff.mpr hz
  refine Group.IsNilpotent.center_ne_bot (G ⧸ center G) (bot_unique ?_)
  let q := QuotientGroup.mk' (center G)
  intro x hx
  let T := zpowers x
  have : T.Normal := ⟨fun y hy z => by
    rw [mem_center_iff.mp (zpowers_le.mpr hx hy) z, mul_inv_cancel_right]
    exact hy⟩
  let H := T.comap q
  let f := (q.comp H.subtype).codRestrict T (fun g => g.prop)
  have hf : f.ker ≤ center H := by
    intro g hg
    have hg' : g.val ∈ center G := QuotientGroup.eq_one_iff _ |>.mp
      (congrArg Subtype.val (show f g = 1 from hg))
    exact mem_center_iff.mpr fun t => Subtype.ext (mem_center_iff.mp hg' t.val)
  have he := h H inferInstance (f.isMulCommutative_of_isCyclic_of_ker_le_center hf)
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (center G) x
  exact QuotientGroup.eq_one_iff _ |>.mpr (he (show q g ∈ T from mem_zpowers _))


open scoped IsMulCommutative in
lemma Centrality.glues (h : Centrality G) (hz : center G ≠ ⊤)
    (hq : Function.Surjective q) (hd : center G ⊓ q.ker = ⊥) :
    Glues q := by
  refine glues_of_central hq hz ?_
  intro p hp T ht hpt
  have : Fact p.Prime := ⟨hp⟩
  let H := T ⊓ q.ker
  have hn : H = ⊥ := by
    have : Group.IsNilpotent H := hpt.to_inf_left.isNilpotent
    have hc := h ((center H).map H.subtype) inferInstance inferInstance
    by_contra hne
    have := H.nontrivial_iff_ne_bot.mpr hne
    refine Group.IsNilpotent.center_ne_bot H (bot_unique fun g hg => ?_)
    exact Subtype.ext (show g.val ∈ (⊥ : Subgroup G) by
      rw [← hd]; exact ⟨hc ⟨_,hg,rfl⟩,g.prop.2⟩)
  let f := q.comp T.subtype
  have hf : Function.Injective f := (injective_iff_map_eq_one f).mpr fun g hg =>
    Subtype.ext (show g.val ∈ (⊥ : Subgroup G) by rw [← hn]; exact ⟨g.prop,hg⟩)
  exact h T ht ⟨⟨fun x y => hf (by rw [map_mul,map_mul,mul_comm])⟩⟩

end Artin.Brauer

end OAI.NumberTheory.Transcendence
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Arith.Artin.BrauerClifford

/-!
# Clifford theory of weights

A primitive irreducible representation restricts to scalars
on any abelian normal subgroup.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin
open Arith Subgroup Representation

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
  (A : Artin qbar G)
  (N : Subgroup G) [N.Normal] (χ : CFT.Char N)

def Primitive : Prop :=
  ∀ H : Subgroup G, center G ≤ H → ∀ W : Artin qbar H,
    A.character = W.pushSub.character → H = ⊤

namespace Clifford

local instance action : MulAction G (CFT.Char N) where
  smul g ψ := ψ.comp (MulAut.conjNormal g⁻¹).toMonoidHom continuous_of_discreteTopology
  one_smul ψ := DFunLike.ext _ _ fun x =>
    congrArg ψ (by change (MulAut.conjNormal (1:G)⁻¹) x = x; rw [inv_one,map_one]; rfl)
  mul_smul g t ψ := DFunLike.ext _ _ fun x =>
    congrArg ψ (by
      change (MulAut.conjNormal (g*t)⁻¹) x = _
      rw [mul_inv_rev,map_mul]
      rfl)


omit [Finite G] in
lemma center_le : center G ≤ MulAction.stabilizer G χ := by
  intro g hg
  exact DFunLike.ext _ _ fun x => congrArg χ (Subtype.ext (by
    change g⁻¹ * x.val * g⁻¹⁻¹ = _
    rw [inv_inv,mul_assoc,mem_center_iff.mp hg,inv_mul_cancel_left]))

omit [Finite G] in
lemma translate (g : G) (x : A.V) (hx : x ∈ (A.restrict N).weight χ) :
    A.ρ g x ∈ (A.restrict N).weight (g • χ) := by
  intro t
  let u := MulAut.conjNormal g⁻¹ t
  have e : A.ρ u.val x = χ u • x := hx u
  change A.ρ t.val (A.ρ g x) = χ u • A.ρ g x
  rw [← map_smul, ← e]
  change (A.ρ t.val * A.ρ g) x = (A.ρ g * A.ρ (g⁻¹*t.val*g⁻¹⁻¹)) x
  rw [← map_mul, ← map_mul, inv_inv, ← mul_assoc g, mul_inv_cancel_left]


lemma dim_ge :
    (MulAction.stabilizer G χ).index * Module.finrank qbar ((A.restrict N).weight χ) ≤ A.dim := by
  let I := G ⧸ MulAction.stabilizer G χ
  let := Fintype.ofFinite I
  let W := (A.restrict N).weight χ
  let t (i : I) (f : I → W) := A.ρ i.out (f i).val
  let L : (I → W) →ₗ[qbar] A.V := {
    toFun f := ∑ i, t i f
    map_add' x y := (Finset.sum_congr rfl fun i _ => map_add (A.ρ i.out) _ _).trans
      Finset.sum_add_distrib
    map_smul' c x := (Finset.sum_congr rfl fun i _ => (A.ρ i.out).map_smul c _).trans
      (Finset.smul_sum ..).symm
  }
  have h : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr fun f hf => funext fun i => Subtype.ext ?_
    have e := (A.restrict N).weight_independent _
      (MulAction.injective_ofQuotientStabilizer G χ) (fun j => t j f) Finset.univ
      (fun j _ => by
        have he : j.out • χ = MulAction.ofQuotientStabilizer G χ j :=
          congrArg (MulAction.ofQuotientStabilizer G χ) j.out_eq
        rw [← he]
        exact translate A N χ j.out _ (f j).prop)
      hf i (Finset.mem_univ i)
    calc
      _ = (A.ρ i.out⁻¹ * A.ρ i.out) (f i).val := by rw [← map_mul, inv_mul_cancel, map_one]; rfl
      _ = A.ρ i.out⁻¹ 0 := congrArg (A.ρ i.out⁻¹) e
      _ = _ := map_zero _

  rw [index_eq_card,Nat.card_eq_fintype_card]
  simpa only [Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,smul_eq_mul]
    using! L.finrank_le_finrank_of_injective h

set_option backward.isDefEq.respectTransparency false in
theorem scalar (h : A.Irred) (hp : A.Primitive) (hχ : 0 < χ.toArtin.pair (A.restrict N))
    (g : N) : A.Acts g (χ g) := by
  let H := MulAction.stabilizer G χ
  let W : Subrepresentation (A.restrict H).ρ :=
    ⟨(A.restrict N).weight χ, fun t x hx => by
      have := translate A N χ t x hx
      rw [show t.val • χ = χ from t.prop] at this
      exact this⟩
  let B := (A.restrict H).subrep W
  have he : (B.pushSub).dim = H.index * Module.finrank qbar ((A.restrict N).weight χ) := by
    rw [pushSub, fromOpen, dim_coind _ _ _ H.subtype_injective, range_subtype]
    rfl
  have hm : A.mult ≤ B.pushSub.mult := by
    rw [mult_le_iff, ← h.pair_pos_iff, pair_comm, pushSub, pair_push_left]
    rw [pair_char] at hχ
    exact pair_pos_of_injective B (A.restrict H) hχ _ ((A.restrict H).incl_injective W)
  have ha : A.character = B.pushSub.character :=
    (iso_iff ..).mp (iso_of_mult_le _ _ hm (he.le.trans (dim_ge A N χ)))
  have hh := hp H (center_le N χ) B ha
  have hw : (A.restrict N).weight χ = ⊤ := by
    have e := (dim_eq_of_character_eq _ _ ha).trans he
    rw [index_eq_one.mpr hh,one_mul] at e
    exact Submodule.eq_top_of_finrank_eq e.symm
  exact LinearMap.ext fun x => (show x ∈ (A.restrict N).weight χ from hw.symm ▸ Submodule.mem_top) g

end Clifford

theorem Primitive.centrality (hp : A.Primitive) (h : A.Irred) (hk : Function.Injective A.ρ) :
    Brauer.Centrality G := by
  intro T ht hc
  obtain ⟨χ,hχ⟩ := (A.restrict T).exists_pair_char_pos h.dim_pos
  intro g hg
  have e := Clifford.scalar A T χ h hp hχ ⟨g,hg⟩
  exact mem_center_iff.mpr fun t => hk (by
    change A.ρ g = _ at e
    rw [map_mul,map_mul,e,mul_smul_comm,smul_mul_assoc,one_mul,mul_one])

end Artin

end OAI.NumberTheory.Transcendence
end
end

end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin.Brauer
open Arith

variable {G : Type} [Group G] [TopologicalSpace G]
  {Q : Type} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q] [Finite Q]
  {M : Type*} [AddCommGroup M]

/-- Inflate an induction of a character. -/
lemma inflate [IsTopologicalGroup G] [CompactSpace G]
    (q : G →* Q) (qc : Continuous q) (hq : Function.Surjective q)
    (K : Subgroup Q) (χ : CFT.Char K)
    {H : Type} [Group H] [TopologicalSpace H]
    (f : H →* G) (fc : Continuous f) (fo : IsOpenMap f) (hf : f.range = K.comap q) :
    ∃ ψ : CFT.Char H,
      (∀ t (x : K), q (f t) = x → ψ t = χ x) ∧
      (ψ.toArtin.coind f fo).character = (χ.toArtin.pushSub.comp q qc).character := by
  have hu (t : H) : f t ∈ K.comap q := hf ▸ ⟨_,rfl⟩
  let a := (q.comp f).codRestrict K hu
  have ac : Continuous a := (qc.comp fc).subtype_mk _
  refine ⟨χ.comp a ac,fun t x e => congrArg χ (Subtype.ext e),
    χ.toArtin.character_inflation f K.subtype a q fc _ continuous_subtype_val _ ac
      (fun _ _ => isOpen_discrete _) _ (fun _ _ => isOpen_discrete _) ?_ hq rfl ?_⟩
  · intro x
    obtain ⟨g,he⟩ := hq x
    obtain ⟨t,rfl⟩ := show g ∈ f.range by rw [hf, Subgroup.mem_comap, he]; exact x.prop
    exact ⟨t,Subtype.ext he⟩
  · intro g hg
    have e : q g = 1 := hg
    obtain ⟨t,rfl⟩ := show g ∈ f.range by rw [hf, Subgroup.mem_comap, e]; exact K.one_mem
    exact ⟨t,Subtype.ext e,rfl⟩

variable [DiscreteTopology G] [Finite G]

def Test (N : Subgroup G) (d : Artin qbar G → M) : Prop :=
  ∀ (H : Subgroup G), Subgroup.center G ≤ H → ∀ χ : CFT.Char H,
    (∃ t : H, t.val ∈ N ∧ χ t ≠ 1) → d χ.toArtin.pushSub = 0

namespace Test

variable {N : Subgroup G} {d : Artin qbar G → M}
  (h : Test N d) (hd : IsAdditive d)
include h hd

lemma quotient (q : G →* Q) (hq : Function.Surjective q) :
    Test (N.map q) (fun V => d (V.pull q)) := by
  rintro K hK χ ⟨x,⟨g,hg,e⟩,hne⟩
  let H := K.comap q
  obtain ⟨ψ,hψ,he⟩ := inflate q continuous_of_discreteTopology hq K χ H.subtype
    continuous_subtype_val (fun _ _ => isOpen_discrete _) H.range_subtype
  have hg' : g ∈ H := by rw [show H = K.comap q from rfl, Subgroup.mem_comap, e]; exact x.prop
  refine (hd.congr he.symm).trans (h H ?_ ψ ⟨⟨g,hg'⟩,hg, (hψ ⟨g,hg'⟩ x e).symm ▸ hne⟩)
  intro z hz
  change q z ∈ K
  refine hK (Subgroup.mem_center_iff.mpr fun y => ?_)
  obtain ⟨y,rfl⟩ := hq y
  rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz]

lemma push (f : Q →* G) (hi : Function.Injective f)
    (hz : Subgroup.center G ≤ f.range)
    (χ : CFT.Char Q) (x : Q) (hx : f x ∈ N) (hne : χ x ≠ 1) :
    d (χ.toArtin.push f) = 0 := by
  let e := MonoidHom.ofInjective hi
  let u := e.symm.toMonoidHom
  have hu (y) : f (u y) = f.range.subtype y :=
    congrArg Subtype.val (e.apply_symm_apply y)
  let ψ := χ.comp u continuous_of_discreteTopology
  refine (hd.congr (χ.toArtin.character_through u f f.range.subtype hu e.symm.surjective).symm).trans
    (h f.range hz ψ ⟨e x,hx,?_⟩)
  change χ (e.symm (e x)) ≠ 1
  rwa [e.symm_apply_apply]


lemma subgroup (H : Subgroup G) (hz : Subgroup.center G ≤ H) :
    Test (N.comap H.subtype) (fun V => d V.pushSub) := by
  rintro K hK χ ⟨x,hx,hne⟩
  refine (hd.congr (χ.toArtin.character_push_push K.subtype H.subtype)).trans
    (h.push hd (H.subtype.comp K.subtype) (H.subtype_injective.comp K.subtype_injective) ?_ χ x hx hne)
  intro g hg
  have : (⟨g,hz hg⟩ : H) ∈ K := hK (Subgroup.mem_center_iff.mpr fun y =>
    Subtype.ext (Subgroup.mem_center_iff.mp hg y.val))
  exact ⟨⟨_,this⟩,rfl⟩

lemma line (A : Artin qbar G) (ha : A.dim = 1) (hk : ¬ N ≤ A.ρ.ker) : d A = 0 := by
  obtain ⟨χ,e⟩ := A.exists_toArtin ha
  rw [hd.congr e, ← hd.congr χ.toArtin.character_coind_id]
  obtain ⟨x,hx,hne⟩ : ∃ x ∈ N, x ∉ A.ρ.ker := by
    by_contra! h
    exact hk h
  refine h.push hd (.id G) Function.injective_id (fun _ _ => ⟨_,rfl⟩) χ x hx ?_
  intro he
  exact hne (by rw [ker_congr e, ← acts_one, ← he]; exact χ.acts x)

end Test


omit [TopologicalSpace G] [DiscreteTopology G] [Finite G]
    [TopologicalSpace Q] [DiscreteTopology Q] [Finite Q] in
lemma comm_le_map (f : G →* Q) (hf : Function.Surjective f)
    (N : Subgroup G) (hn : commutator G ≤ N) :
    commutator Q ≤ N.map f :=
  calc
    _ = (commutator G).map f := by
      rw [map_commutator_eq, f.range_eq_top_of_surjective hf]; rfl
    _ ≤ _ := Subgroup.map_mono hn

def Below (M : Type*) [AddCommGroup M] (n : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G],
    Nat.card G < n → ∀ N, commutator G ≤ N → ∀ d : Artin qbar G → M,
      IsAdditive d → Test N d → Supported N d

variable (ih : Below M (Nat.card G)) (N : Subgroup G) (hn : commutator G ≤ N)
  (d : Artin qbar G → M) (hd : IsAdditive d) (ht : Test N d)

include ih hn hd ht

private lemma faithful (A : Artin qbar G) (ha : A.Irred) (hk : ¬N ≤ A.ρ.ker)
    (hne : d A ≠ 0) :
    Function.Injective A.ρ := by
  rw [← MonoidHom.ker_eq_bot_iff]
  by_contra h
  let K := A.ρ.ker
  let q := QuotientGroup.mk' K
  have hq := QuotientGroup.mk'_surjective K
  let B := A.quotient K le_rfl
  have e : B.pull q = A := quotient_comp ..
  have hn' : Nat.card (G ⧸ K) < Nat.card G := by
    simpa only [← K.card_eq_card_quotient_mul_card_subgroup] using
      lt_mul_of_one_lt_right (Nat.card_pos (α := G ⧸ K)) (K.one_lt_card_iff_ne_bot.mpr h)
  rw [← e] at ha hk hne
  exact hne (ih _ hn' _ (comm_le_map q hq N hn) _
    (hd.compPull q) (ht.quotient hd q hq) B ((irred_pull B q hq).mp ha)
    (fun h => hk (Subgroup.map_le_iff_le_comap.mp h :)))


private lemma loc [N.Normal] : LocalSupport (QuotientGroup.mk' N) d := by
  intro H hz hne
  have hn' : Nat.card H < Nat.card G := by
    have := QuotientGroup.nontrivial_iff.mpr hne
    simpa only [← H.card_eq_card_quotient_mul_card_subgroup] using
      lt_mul_of_one_lt_left (Nat.card_pos (α := H)) (Finite.one_lt_card (α := G ⧸ H))
  change Supported ((QuotientGroup.mk' N).ker.comap H.subtype) _
  rw [QuotientGroup.ker_mk']
  refine ih _ hn' _ ?_ _ (hd.compPush H.subtype) (ht.subgroup hd H hz)
  rw [← Subgroup.map_le_iff_le_comap, map_commutator_eq]
  exact (Subgroup.commutator_mono le_top le_top).trans hn


private lemma step : Supported N d := by
  intro A ha hk
  by_contra hne
  have hf := faithful ih N hn d hd ht A ha hk hne
  have hz : Subgroup.center G ≠ ⊤ := by
    intro h
    have := Subgroup.center_eq_top_iff.mp h
    exact hne (ht.line hd A ha.dim_of_comm hk)
  have := Subgroup.Normal.of_commutator_le G hn
  have := Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hn
  have hl := loc ih N hn d hd ht
  let q := QuotientGroup.mk' N
  have hk' : ¬q.ker ≤ A.ρ.ker := by rwa [QuotientGroup.ker_mk']
  have hp : A.Primitive := fun H hH W e => by
    by_contra hc; exact hne (hl.zero_of_induced hd ha hk' H hH hc W e)
  have hc := hp.centrality A ha hf
  have hn' := hc.not_nil hz
  have hg : Glues q := by
    refine hc.glues hz (QuotientGroup.mk'_surjective N) ?_
    let C := Subgroup.center G ⊓ q.ker
    let f := QuotientGroup.mk' C
    have hs := (hl.mono f ((QuotientGroup.ker_mk' C).le.trans inf_le_right)).of_central
      hd hn' (QuotientGroup.mk'_surjective C)
      ((QuotientGroup.ker_mk' C).le.trans inf_le_left)
    have le : f.ker ≤ A.ρ.ker := by
      by_contra e; exact hne (hs A ha e)
    rw [QuotientGroup.ker_mk', (MonoidHom.ker_eq_bot_iff _).mpr hf] at le
    exact bot_unique le
  exact hne (hl.of_glues hd hn' hg A ha hk')


omit ih

theorem relative : Supported N d := by
  suffices ∀ n, Below M n from this _ _ (Nat.lt_succ_self _) _ hn _ hd ht
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ _ _ hlt
    exact fun N hn d hd ht => step (ih _ hlt) N hn d hd ht

end Artin.Brauer

end OAI.NumberTheory.Transcendence
