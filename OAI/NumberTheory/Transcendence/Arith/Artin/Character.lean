module

public import OAI.NumberTheory.Transcendence.Arith.Artin.Defs
public import OAI.NumberTheory.Transcendence.Arith.Artin.Quotient
public import OAI.NumberTheory.Transcendence.Shared.FilterAverage
public import Mathlib.RepresentationTheory.Maschke

section
-- merged from OAI.NumberTheory.Transcendence.Arith.Artin.BaseChange

/-! Scalar extension and permutation actions as Artin representations. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Artin
open TensorProduct Filter Topology

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Artin k G)

section

variable (L : Type) [Field L] [Algebra k L]

/-- Extend scalars to L. -/
@[implicit_reducible] def baseChange : Artin L G where
  V := L ⊗[k] A.V
  ρ :=
    { toFun := fun g => LinearMap.baseChange L (A.ρ g)
      map_one' := by rw [map_one, LinearMap.baseChange_one]
      map_mul' := fun g h => by rw [map_mul, LinearMap.baseChange_mul] }
  isOpen_ker := by
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    filter_upwards [A.eventually_one] with g hg
    change LinearMap.baseChange L (A.ρ g) = 1
    rw [hg, LinearMap.baseChange_one]

lemma baseChange_ρ (g : G) :
    (A.baseChange L).ρ g = LinearMap.baseChange L (A.ρ g) := rfl

@[simp] lemma character_baseChange (g : G) :
    (A.baseChange L).character g = algebraMap k L (A.character g) :=
  LinearMap.trace_baseChange _ _

end

@[implicit_reducible] def onSubmodule (W : Submodule k A.V)
    (hW : ∀ g, W ≤ W.comap (A.ρ g)) : Artin k G where
  V := W
  ρ := A.ρ.subrepresentation W hW
  isOpen_ker := by
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    filter_upwards [A.eventually_one] with g hg
    change _ = (1 : Module.End k W)
    refine LinearMap.ext fun x => Subtype.ext ?_
    change A.ρ g x.val = x.val
    rw [hg]; rfl

end OAI.NumberTheory.Transcendence.Artin
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Arith.Artin.Hom

/-!
# Artin equivariant Hom API

A few constructions not already directly supplied by
`Representation.IntertwiningMap`, and wrappers for convenience.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

section
variable {A B C}

variable (A) in
/-- Postcomposition. -/
abbrev post :
    B.Hom C →ₗ[k] A.Hom B →ₗ[k] A.Hom C :=
  IntertwiningMap.llcomp A.ρ B.ρ C.ρ

variable (C) in
/-- Precomposition. -/
abbrev pre :
    A.Hom B →ₗ[k] B.Hom C →ₗ[k] A.Hom C :=
  (post (B := B) (C := C) A).flip

variable (A) in
def postIso (e : B.Iso C) :
    A.Hom B ≃ₗ[k] A.Hom C :=
  LinearEquiv.ofLinearMap (post A e.toIntertwiningMap) (post A e.symm.toIntertwiningMap)
    (LinearMap.ext fun f => DFunLike.ext _ _ fun v => e.apply_symm_apply (f v))
    (LinearMap.ext fun f => DFunLike.ext _ _ fun v => e.symm_apply_apply (f v))

variable (C) in
def preIso (e : A.Iso B) :
    B.Hom C ≃ₗ[k] A.Hom C :=
  LinearEquiv.ofLinearMap (pre C e.toIntertwiningMap) (pre C e.symm.toIntertwiningMap)
    (LinearMap.ext fun f => DFunLike.ext _ _ fun v => congrArg f (e.symm_apply_apply v))
    (LinearMap.ext fun f => DFunLike.ext _ _ fun v => congrArg f (e.apply_symm_apply v))

theorem pair_iso_left (C : Artin k G) (e : A.Iso B) : A.pair C = B.pair C :=
  (preIso C e).finrank_eq.symm

theorem pair_iso_right (C : Artin k G) (e : A.Iso B) : C.pair A = C.pair B :=
  (postIso C e).finrank_eq

theorem mult_iso (e : A.Iso B) : A.mult = B.mult :=
  funext fun _ => pair_iso_right _ e

theorem post_injective (A : Artin k G) {f : B.Hom C} (hf : Function.Injective f) :
    Function.Injective (post A f) :=
  fun _ _ h => DFunLike.ext _ _ fun v => hf (DFunLike.congr_fun h v)

theorem pair_le_post (A : Artin k G) (f : B.Hom C) (hf : Function.Injective f) :
    A.pair B ≤ A.pair C :=
  LinearMap.finrank_le_finrank_of_injective (post_injective A hf)

theorem mult_le_of_injective (f : A.Hom B) (hf : Function.Injective f) (i : Irr k G) :
    A.mult i ≤ B.mult i :=
  pair_le_post _ f hf

theorem dim_le_of_injective (f : A.Hom B) (hf : Function.Injective f) :
    A.dim ≤ B.dim :=
  LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap) hf

theorem ker_le_of_injective (f : A.Hom B) (hf : Function.Injective f) :
    B.ρ.ker ≤ A.ρ.ker := by
  intro g hg
  change B.ρ g = 1 at hg
  exact LinearMap.ext fun v => hf (by rw [f.map_rho, hg]; rfl)

theorem ker_iso (e : A.Iso B) : A.ρ.ker = B.ρ.ker :=
  le_antisymm
    (ker_le_of_injective e.symm.toIntertwiningMap (EquivLike.injective e.symm))
    (ker_le_of_injective e.toIntertwiningMap (EquivLike.injective e))

end

variable [IsTopologicalGroup G]


def fst : (A.prod B).Hom A := IntertwiningMap.fst k A.ρ B.ρ
def snd : (A.prod B).Hom B := IntertwiningMap.snd k A.ρ B.ρ
def inl : A.Hom (A.prod B) := IntertwiningMap.inl k A.ρ B.ρ
def inr : B.Hom (A.prod B) := IntertwiningMap.inr k A.ρ B.ρ

theorem inl_injective : Function.Injective (A.inl B) :=
  Function.LeftInverse.injective (g := A.fst B) (fun _ => rfl)
theorem inr_injective : Function.Injective (A.inr B) :=
  Function.LeftInverse.injective (g := A.snd B) (fun _ => rfl)
theorem inl_add_inr (x : A.V) (y : B.V) :
    A.inl B x + A.inr B y = (x,y) :=
  Prod.ext (add_zero x) (zero_add y)


def homProdRight : A.Hom (B.prod C) ≃ₗ[k] A.Hom B × A.Hom C where
  __ := (post A (fst B C)).prod (post A (snd B C))
  invFun p := p.1.prod p.2
  left_inv _ := rfl
  right_inv _ := rfl

variable {A B C} in
def Hom.coprod (f : A.Hom C) (g : B.Hom C) : (A.prod B).Hom C :=
  f.comp (fst A B) + g.comp (snd A B)

def homProdLeft : (A.prod B).Hom C ≃ₗ[k] A.Hom C × B.Hom C where
  __ := (pre C (inl A B)).prod (pre C (inr A B))
  invFun p := p.1.coprod p.2
  left_inv f := DFunLike.ext _ _ fun x => by
    change f (inl A B x.1) + f (inr A B x.2) = f x
    rw [← map_add, inl_add_inr]
    rfl
  right_inv p := Prod.ext
    (DFunLike.ext _ _ fun x => show p.1 x + p.2 0 = p.1 x by simp)
    (DFunLike.ext _ _ fun x => show p.1 0 + p.2 x = p.2 x by simp)


@[simp] theorem pair_prod_left :
    (A.prod B).pair C = A.pair C + B.pair C :=
  (homProdLeft A B C).finrank_eq.trans Module.finrank_prod

@[simp] theorem pair_prod_right :
    A.pair (B.prod C) = A.pair B + A.pair C :=
  (homProdRight A B C).finrank_eq.trans Module.finrank_prod

@[simp] theorem mult_prod (i : Irr k G) :
    (A.prod B).mult i = A.mult i + B.mult i :=
  pair_prod_right _ A B

end Artin

end OAI.NumberTheory.Transcendence
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Arith.Artin.Pairing

/-!
# Character pairing of Artin representations

We extend normalized summation to the infinite compact-group setting;
the extension only needs to be meaningful on characters of these
representations. The pairing has its finite-group formula in terms of
the averaging functional; in particular it is bilinear in characters.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

variable [CharZero k]

theorem pair_eq_sum [Fintype G] :
    (A.pair B : k) = (Nat.card G : k)⁻¹ *
      ∑ g : G, B.character g * A.character g⁻¹ := by
  let : Invertible (Nat.card G : k) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  exact (A.ρ.card_inv_mul_sum_char_mul_char_eq_finrank B.ρ).symm


theorem pair_comm_finite [Finite G] : A.pair B = B.pair A := by
  let := Fintype.ofFinite G
  apply Nat.cast_injective (R := k)
  rw [pair_eq_sum, pair_eq_sum]
  congr 1
  exact Fintype.sum_equiv (_root_.Equiv.inv G) _ _ (fun g => by simp [mul_comm])

variable [IsTopologicalGroup G]

omit [CharZero k] in
@[simp] theorem pair_quotient (N : Subgroup G) [N.Normal]
    (ha : N ≤ A.ρ.ker) (hb : N ≤ B.ρ.ker) :
    (A.quotient N ha).pair (B.quotient N hb) = A.pair B := by
  rw [← pair_comp _ _ (QuotientGroup.mk' N) QuotientGroup.continuous_mk
      (QuotientGroup.mk'_surjective N), quotient_comp, quotient_comp]

variable [CompactSpace G]

theorem pair_comm : A.pair B = B.pair A := by
  let N := (A.kernel ⊓ B.kernel).toSubgroup
  erw [← A.pair_quotient B N inf_le_left inf_le_right, pair_comm_finite, pair_quotient]


open Filter

/-- Sample average over coset representatives. -/
def sampleMean (U : OpenNormalSubgroup G) : (G → k) →ₗ[k] k :=
  letI := Fintype.ofFinite (G ⧸ U.toSubgroup)
  (Nat.card (G ⧸ U.toSubgroup) : k)⁻¹ •
    ∑ t : G ⧸ U.toSubgroup, LinearMap.proj (t.out : G)

variable (k G) in
/-- Average functional, to apply to functions such as characters.
Use a linear extension of eventual-value; do not expect a canonical
average on arbitrary functions. -/
def average : (G → k) →ₗ[k] k :=
  have : Nonempty (OpenNormalSubgroup G) := ⟨(triv k G).kernel⟩
  (filterAverage atBot k).comp (LinearMap.pi sampleMean)

theorem pair_eq_average :
    (A.pair B : k) = average k G (fun g => B.character g * A.character g⁻¹) := by
  symm
  rw [average, LinearMap.comp_apply]
  have : Nonempty (OpenNormalSubgroup G) := ⟨A.kernel⟩
  apply filterAverage_eq
  filter_upwards [eventually_le_atBot A.kernel, eventually_le_atBot B.kernel]
    with U ha hb
  change U.toSubgroup ≤ A.ρ.ker at ha
  change U.toSubgroup ≤ B.ρ.ker at hb
  change sampleMean U _ = _
  let := Fintype.ofFinite (G ⧸ U.toSubgroup)
  rw [← A.pair_quotient B U.toSubgroup ha hb, pair_eq_sum, sampleMean,
    LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  change B.character t.out * A.character t.out⁻¹ = _
  rw [← B.character_quotient U.toSubgroup hb, ← A.character_quotient U.toSubgroup ha,
    QuotientGroup.mk_inv, show (t.out : G ⧸ U.toSubgroup) = t from t.out_eq]


/-- `A.pairing` is the linear functional recovering multiplicities for A. -/
def pairing : (G → k) →ₗ[k] k :=
  (average k G).comp (LinearMap.mulRight k (fun g => A.character g⁻¹))

@[simp] theorem pairing_character : A.pairing B.character = A.pair B :=
  A.pair_eq_average B |>.symm

theorem pair_congr_right {B C : Artin k G} (h : B.character = C.character) :
    A.pair B = A.pair C := by
  apply Nat.cast_injective (R := k)
  rw [← pairing_character, h, pairing_character]

theorem pair_congr_left {A B : Artin k G} (C : Artin k G)
    (h : A.character = B.character) :
    A.pair C = B.pair C := by
  rw [pair_comm, pair_comm B, C.pair_congr_right h]

theorem mult_congr {A B : Artin k G} (h : A.character = B.character) :
    A.mult = B.mult :=
  funext fun _ => pair_congr_right _ h


theorem pair_tensor :
    (A.tensor B).pair C = A.pair (B.dual.tensor C) := by
  apply Nat.cast_injective (R := k)
  rw [pair_eq_average, pair_eq_average]
  congr 1
  funext g
  rw [character_tensor, character_tensor, Pi.mul_apply, Pi.mul_apply, character_dual]
  ac_rfl


end Artin

end OAI.NumberTheory.Transcendence
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Arith.Artin.Semisimple

/-!
# Semisimplicity of Artin representations

Over compact groups in characteristic zero. We work with
subrepresentations, complements, and resulting splittings.
We also give some useful proof principles: finding a
constituent, peeling off a summand, and induction on
representations.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

variable [IsTopologicalGroup G]

section Subrep
variable (W : Subrepresentation A.ρ)

@[implicit_reducible]
def subrep : Artin k G :=
  A.onSubmodule W.toSubmodule (fun g _ h => W.apply_mem_toSubmodule g h)

def incl : (A.subrep W).Hom A :=
  ⟨W.toSubmodule.subtype, fun _ => rfl⟩

theorem incl_injective : Function.Injective (A.incl W) := Subtype.val_injective

end Subrep

/-- A nonzero representation has a simple subrepresentation. -/
theorem exists_irred (h : 0 < A.dim) :
    ∃ B : Artin k G, B.Irred ∧ ∃ f : B.Hom A, Function.Injective f := by
  induction A using (measure dim).wf.induction with
  | h A ih =>
    by_cases hi : A.Irred
    · exact ⟨A,hi,.id _,Function.injective_id⟩
    rw [A.irred_iff] at hi
    push Not at hi
    obtain ⟨W,hb,ht⟩ := hi h
    obtain ⟨B,hB,f,hf⟩ := ih (A.subrep W)
      (Submodule.finrank_lt ht) (Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hb))
    exact ⟨B,hB,(A.incl W).comp f,(A.incl_injective W).comp hf⟩

variable [CompactSpace G] [CharZero k]

/-- Semisimplicity via Maschke on a finite quotient. -/
theorem semisimple : IsSemisimpleRepresentation A.ρ := by
  let N := A.kernel.toSubgroup
  let B := A.quotient N le_rfl
  have hb : IsSemisimpleRepresentation B.ρ := inferInstance
  rw [← A.quotient_comp N le_rfl]
  exact (B.subrepComp (QuotientGroup.mk' N) QuotientGroup.continuous_mk
    (QuotientGroup.mk'_surjective N)).complementedLattice_iff.mp hb

theorem exists_complement (W : Subrepresentation A.ρ) :
    ∃ W' : Subrepresentation A.ρ, IsCompl W.toSubmodule W'.toSubmodule := by
  have := A.semisimple
  obtain ⟨W',h⟩ := exists_isCompl W
  exact ⟨W', disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule h.inf_eq_bot),
    codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule h.sup_eq_top)⟩


section
variable {A B}

theorem split_injection (f : A.Hom B) (hf : Function.Injective f) :
    ∃ (C : Artin k G) (e : (A.prod C).Iso B), ∀ x, e (x,0) = f x := by
  obtain ⟨W,h⟩ := B.exists_complement f.range
  have hd : Disjoint f.toLinearMap.range W.toSubmodule.subtype.range := by
    rw [Submodule.range_subtype]
    exact h.disjoint
  have hb : Function.Bijective (f.coprod (B.incl W)) := by
    change Function.Bijective (f.toLinearMap.coprod W.toSubmodule.subtype)
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_coprod_of_disjoint_range _ _ hd,
        Submodule.ker_subtype, LinearMap.ker_eq_bot.mpr (show Function.Injective f.toLinearMap from hf),
        Submodule.prod_bot]
    · rw [← LinearMap.range_eq_top, LinearMap.range_coprod, Submodule.range_subtype]
      exact h.sup_eq_top

  refine ⟨_, IntertwiningMap.ofBijective _ hb, fun x => ?_⟩
  change f x + B.incl W 0 = f x
  rw [map_zero, add_zero]

theorem Irred.split (h : A.Irred) (hp : 0 < A.pair B) :
    ∃ C, Nonempty ((A.prod C).Iso B) := by
  obtain ⟨f,hf⟩ := h.pair_pos_iff.mp hp
  obtain ⟨C,e,-⟩ := split_injection f hf
  exact ⟨C,⟨e⟩⟩

end

theorem split_irred (h : 0 < A.dim) :
    ∃ B C : Artin k G, B.Irred ∧ Nonempty ((B.prod C).Iso A) := by
  obtain ⟨B,hB,f,hf⟩ := A.exists_irred h
  obtain ⟨C,e,-⟩ := split_injection f hf
  exact ⟨B,C,hB,⟨e⟩⟩

/-- Peel off irreducible summands. -/
@[elab_as_elim] theorem peel {motive : Artin k G → Prop} (A : Artin k G)
    (zero : ∀ A : Artin k G, A.dim = 0 → motive A)
    (step : ∀ (A B C : Artin k G), B.Irred → (B.prod C).Iso A →
      motive C → motive A) :
    motive A := by
  induction A using (measure dim).wf.induction with
  | h A ih =>
    rcases Nat.eq_zero_or_pos A.dim with h | h
    · exact zero A h
    · obtain ⟨B,C,hB,⟨e⟩⟩ := A.split_irred h
      refine step A B C hB e (ih C ?_)
      change C.dim < A.dim
      rw [← dim_iso _ _ e, dim_prod]
      exact Nat.lt_add_of_pos_left hB.dim_pos


/-- A property stable under isomorphism and direct sum, true
for zero and for irreducibles, is true for all. -/
@[elab_as_elim] theorem induction_on {motive : Artin k G → Prop} (A : Artin k G)
    (zero : motive (null k G))
    (irred : ∀ A : Artin k G, A.Irred → motive A)
    (prod : ∀ A B, motive A → motive B → motive (A.prod B))
    (iso : ∀ (A B : Artin k G), A.Iso B → motive A → motive B) :
    motive A := by
  induction A using peel with
  | zero A h =>
    obtain ⟨e⟩ := iso_of_dim_zero _ A dim_null h
    exact iso _ _ e zero
  | step A B C hB e h =>
    exact iso _ _ e (prod _ _ (irred B hB) h)


/-- If there are only scalar endomorphisms the representation is irreducible. -/
theorem irred_of_pair_self (h : A.pair A = 1) : A.Irred := by
  have hd : 0 < A.dim := A.pair_self_pos_iff.mp (by omega)
  refine A.irred_iff.mpr ⟨hd, fun W => ?_⟩
  by_cases hb : W.toSubmodule = ⊥
  · exact .inl hb
  obtain ⟨C,e,-⟩ := split_injection _ (A.incl_injective W)
  rw [← pair_iso_left _ e, ← pair_iso_right _ e, pair_prod_left, pair_prod_right,
    pair_prod_right] at h
  have := (A.subrep W).pair_self_pos
    (Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hb))
  have hc : C.dim = 0 := by
    by_contra! hn
    have := C.pair_self_pos (Nat.pos_of_ne_zero hn)
    omega
  have hd' := dim_iso _ _ e
  rw [dim_prod,hc,add_zero] at hd'
  exact .inr (Submodule.eq_top_of_finrank_eq hd')

end Artin

end OAI.NumberTheory.Transcendence
end
end

end

/-!
# Characters classify Artin representations

Character equality iff isomorphism. Constituents and their
multiplicities. Linear independence. In `Irr` we retain
the character itself and arbitrarily choose its model `rep`.

For general characteristic-zero k, `mult` is an isotypic
multiplicity weighted by endomorphism-algebra dimension;
over algebraically closed k it is ordinary multiplicity.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)


variable [IsTopologicalGroup G] [CompactSpace G] [CharZero k]

@[simp] theorem mult_ofRep (h : A.Irred) :
    B.mult (Irr.ofRep A h) = A.pair B :=
  pair_congr_left _ (Irr.character_rep _)

theorem mult_eq_zero_iff : A.mult = 0 ↔ A.dim = 0 := by
  constructor
  · intro h
    by_contra! hp
    obtain ⟨B,hB,f,hf⟩ := A.exists_irred (Nat.pos_of_ne_zero hp)
    have hp := hB.pair_pos_iff.mpr ⟨f,hf⟩
    rw [← mult_ofRep _ _ hB,h] at hp
    exact (Nat.lt_irrefl 0) hp
  · exact fun h => funext fun _ => pair_of_dim_zero_right _ A h

/-- Embedding criterion. -/
theorem mult_le_iff : A.mult ≤ B.mult ↔ ∃ f : A.Hom B, Function.Injective f := by
  refine ⟨fun h => ?_, fun ⟨f,hf⟩ => mult_le_of_injective f hf⟩
  induction A using peel generalizing B with
  | zero A ha =>
    have := A.dim_eq_zero_iff.mp ha
    exact ⟨0,fun _ _ _ => Subsingleton.elim ..⟩
  | step A I C hi e ih =>
    rw [← mult_iso e] at h
    have hp : 0 < I.pair B := by
      rw [← mult_ofRep _ _ hi]
      apply lt_of_lt_of_le _ (h _)
      rw [mult_ofRep, pair_prod_right]
      exact Nat.add_pos_left (I.pair_self_pos hi.dim_pos) _
    obtain ⟨D,⟨p⟩⟩ := hi.split hp
    rw [← mult_iso p] at h
    obtain ⟨f,hf⟩ := ih D (fun i => by simpa only [mult_prod, add_le_add_iff_left] using h i)
    let g : (I.prod C).Hom (I.prod D) :=
      (I.fst C).prod (f.comp (I.snd C))
    have hg : Function.Injective g := fun _ _ d =>
      let a := congrArg Prod.fst d
      let b := congrArg Prod.snd d
      Prod.ext a (hf b)
    exact ⟨p.toIntertwiningMap.comp (g.comp e.symm.toIntertwiningMap),
      (EquivLike.injective p).comp (hg.comp (EquivLike.injective e.symm))⟩


theorem dim_le_of_mult_le (h : A.mult ≤ B.mult) : A.dim ≤ B.dim := by
  obtain ⟨f,hf⟩ := (A.mult_le_iff B).mp h
  exact dim_le_of_injective f hf

theorem iso_of_mult_le (h : A.mult ≤ B.mult) (hd : B.dim ≤ A.dim) : Nonempty (A.Iso B) := by
  obtain ⟨f,hf⟩ := (A.mult_le_iff B).mp h
  exact ⟨f.ofBijective ⟨hf,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap)
      (le_antisymm (dim_le_of_injective f hf) hd :)).mp hf⟩⟩

theorem iso_iff_mult_eq : Nonempty (A.Iso B) ↔ A.mult = B.mult :=
  ⟨fun ⟨e⟩ => mult_iso e,
   fun h => iso_of_mult_le A B h.le (dim_le_of_mult_le B A h.ge)⟩

/-- Character criterion. -/
theorem iso_iff : Nonempty (A.Iso B) ↔ A.character = B.character :=
  ⟨fun ⟨e⟩ => e.character,
   fun h => (iso_iff_mult_eq A B).mpr (mult_congr h)⟩

theorem character_eq_iff : A.character = B.character ↔ ∀ i, A.mult i = B.mult i := by
  rw [← iso_iff, iso_iff_mult_eq, funext_iff]

variable {A B} in
def isoOfCharacter (h : A.character = B.character) : A.Iso B :=
  Classical.choice ((iso_iff ..).mpr h)


namespace Irr

variable (i j : Irr k G)

omit [IsTopologicalGroup G] [CompactSpace G] [CharZero k] in
@[simp] theorem character_inj : i.character = j.character ↔ i = j :=
  ⟨fun h => Irr.ext h, congrArg Irr.character⟩

@[simp] theorem iso_rep_iff : Nonempty (i.rep.Iso j.rep) ↔ i = j := by
  rw [iso_iff, character_rep, character_rep, character_inj]

theorem mult_rep_pos : 0 < i.rep.mult j ↔ j = i :=
  (j.irred.pair_pos_iff_iso i.irred).trans (iso_rep_iff ..)

theorem mult_rep_self_pos : 0 < i.rep.mult i :=
  (i.mult_rep_pos _).mpr rfl

@[simp] theorem pairing_character :
    A.pairing i.character = A.pair i.rep := by
  rw [← i.character_rep, Artin.pairing_character]

variable (k G) in
theorem linearIndependent :
    LinearIndependent k (Irr.character (k := k) (G := G)) := by
  rw [linearIndependent_iff']

  intro s f h i hi
  have e := congrArg i.rep.pairing h
  simp only [map_sum, map_smul, pairing_character, smul_eq_mul, map_zero] at e
  rw [Finset.sum_eq_single_of_mem i hi] at e
  · exact (mul_eq_zero.mp e).resolve_right (Nat.cast_ne_zero.mpr i.mult_rep_self_pos.ne')
  · intro j _ hn
    have d : i.rep.pair j.rep = 0 :=
      Nat.eq_zero_of_not_pos (mt (j.mult_rep_pos i).mp (Ne.symm hn))
    rw [d, Nat.cast_zero, mul_zero]

instance [Finite G] : Finite (Irr k G) :=
  (linearIndependent k G).finite

end Irr

variable {A B} in
theorem Irred.pair_pos_iff_character (ha : A.Irred) (hb : B.Irred) :
    0 < A.pair B ↔ A.character = B.character :=
  (ha.pair_pos_iff_iso hb).trans (iso_iff ..)

variable {A} in
theorem Irred.mult_pos_iff (ha : A.Irred) (i : Irr k G) :
    0 < A.mult i ↔ i.character = A.character := by
  rw [← i.character_rep]
  exact i.irred.pair_pos_iff_character ha


theorem finite_support_mult : (Function.support A.mult).Finite := by
  induction A using peel with
  | zero A ha => rw [A.mult_eq_zero_iff.mpr ha]; simp
  | step A B C h e ih =>
    rw [← mult_iso e]
    refine (ih.insert (Irr.ofRep B h)).subset ?_
    intro i hi
    by_cases hc : C.mult i = 0
    · have := Nat.pos_of_ne_zero hi
      rw [mult_prod, hc, add_zero] at this
      exact .inl (Irr.ext ((h.mult_pos_iff i).mp this))
    · exact .inr hc

/-- Irreducible constituents. -/
def constituents : Finset (Irr k G) :=
  A.finite_support_mult.toFinset

@[simp] theorem mem_constituents (i : Irr k G) :
    i ∈ A.constituents ↔ 0 < A.mult i := by
  simp [constituents, Nat.pos_iff_ne_zero]

variable {A B} in
theorem constituents_congr (h : A.character = B.character) :
    A.constituents = B.constituents := by
  ext; rw [mem_constituents, mem_constituents, mult_congr h]

variable [IsAlgClosed k]

open scoped Classical in
variable {A B} in
theorem Irred.pair_eq (ha : A.Irred) (hb : B.Irred) :
    A.pair B = if A.character = B.character then 1 else 0 := by
  split
  next h => rw [pair_congr_left _ h, hb.pair_self]
  next h => exact Nat.eq_zero_of_not_pos (mt (ha.pair_pos_iff_character hb).mp h)

theorem Irr.mult_rep [DecidableEq (Irr k G)] (i j : Irr k G) :
    i.rep.mult j = if j = i then 1 else 0 := by
  rw [mult, j.irred.pair_eq i.irred]
  simp


end Artin

end OAI.NumberTheory.Transcendence
