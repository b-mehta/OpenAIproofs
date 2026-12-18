module

public import OAI.NumberTheory.Transcendence.Arith.Artin.Defs

section
-- merged from OAI.NumberTheory.Transcendence.Arith.Artin.Basic

/-!
# Elementary Artin representation lemmas

Here we include dimensions, irreducibles, equivariant maps,
the unit representation, and invariants. No compactness or
semisimplicity assumptions here.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

variable {A B} in
lemma Hom.map_rho (f : A.Hom B) (g : G) (x : A.V) :
    f (A.ρ g x) = B.ρ g (f x) :=
  f.isIntertwining _ _ g x

variable {A B} in
lemma Iso.character (f : A.Iso B) : A.character = B.character :=
  character_iso A B f

theorem character_apply (g : G) :
    A.character g = LinearMap.trace k A.V (A.ρ g) := rfl

@[simp] theorem character_conj (g h : G) :
    A.character (g * h * g⁻¹) = A.character h :=
  A.ρ.char_conj ..

theorem dim_pos_iff : 0 < A.dim ↔ Nontrivial A.V :=
  Module.finrank_pos_iff

theorem dim_eq_zero_iff : A.dim = 0 ↔ Subsingleton A.V :=
  Module.finrank_zero_iff

theorem dim_iso (e : A.Iso B) : A.dim = B.dim :=
  e.toLinearEquiv.finrank_eq

@[simp] theorem dim_prod [IsTopologicalGroup G] :
    (A.prod B).dim = A.dim + B.dim := Module.finrank_prod

lemma rho_mul_apply (g h : G) (x : A.V) :
    A.ρ (g * h) x = A.ρ g (A.ρ h x) := by
  rw [map_mul]
  rfl

theorem pair_pos_iff :
    0 < A.pair B ↔ ∃ f : A.Hom B, f ≠ 0 :=
  Module.finrank_pos_iff.trans (nontrivial_iff_exists_ne 0)

lemma Irred.nontrivial {A : Artin k G} (h : A.Irred) : Nontrivial A.V := by
  contrapose! h
  intro hA
  refine bot_ne_top (α := Subrepresentation A.ρ)
    (Subrepresentation.toSubmodule_injective ?_)
  exact Subsingleton.elim _ _

lemma Irred.dim_pos {A : Artin k G} (h : A.Irred) : 0 < A.dim :=
  A.dim_pos_iff.mpr h.nontrivial


lemma irred_iff : A.Irred ↔
    0 < A.dim ∧ ∀ W : Subrepresentation A.ρ,
      W.toSubmodule = ⊥ ∨ W.toSubmodule = ⊤ := by
  constructor
  · intro h
    refine ⟨h.dim_pos, fun W => ?_⟩
    obtain rfl | rfl := eq_bot_or_eq_top W
    · exact .inl rfl
    · exact .inr rfl
  · rintro ⟨hp,h⟩
    have := A.dim_pos_iff.mp hp
    refine (isSimpleOrder_iff _).mpr ⟨⟨⊥, ⊤, fun e => ?_⟩, fun W => ?_⟩
    · exact bot_ne_top (α := Submodule k A.V) (congrArg Subrepresentation.toSubmodule e)
    · obtain hh | hh := h W
      · exact .inl (Subrepresentation.toSubmodule_injective hh)
      · exact .inr (Subrepresentation.toSubmodule_injective hh)

theorem irred_of_dim_one (h : A.dim = 1) : A.Irred := by
  refine A.irred_iff.mpr ⟨by omega, fun W => ?_⟩
  by_cases e : Module.finrank k W.toSubmodule = 0
  · exact .inl (Submodule.finrank_eq_zero.mp e)
  · refine .inr (Submodule.eq_top_of_finrank_eq ?_)
    have := W.toSubmodule.finrank_le
    unfold dim at h
    omega

variable {A B} in
theorem Irred.injective (h : A.Irred) (f : A.Hom B) (hf : f ≠ 0) :
    Function.Injective f :=
  (IsIrreducible.injective_or_eq_zero f).resolve_right hf


variable {A B} in
theorem Irred.surjective (h : B.Irred) (f : A.Hom B) (hf : f ≠ 0) :
    Function.Surjective f := by
  obtain e|e := (B.irred_iff.mp h).2 f.range
  · exfalso
    refine hf (IntertwiningMap.ext ?_)
    exact LinearMap.range_eq_bot.mp e
  · exact LinearMap.range_eq_top.mp e

theorem pair_pos_of_injective (ha : 0 < A.dim) (f : A.Hom B) (hf : Function.Injective f) :
    0 < A.pair B := by
  have := A.dim_pos_iff.mp ha
  obtain ⟨x,y,hxy⟩ := exists_pair_ne A.V
  exact (pair_pos_iff ..).mpr ⟨f, fun e => hxy (hf (by rw [e]; rfl))⟩

theorem pair_self_pos (ha : 0 < A.dim) : 0 < A.pair A :=
  pair_pos_of_injective A A ha (.id _) Function.injective_id

variable {A B} in
theorem Irred.pair_pos_iff (h : A.Irred) :
    0 < A.pair B ↔ ∃ f : A.Hom B, Function.Injective f :=
  ⟨fun hp => let ⟨f,hf⟩ := (A.pair_pos_iff B).mp hp; ⟨f,h.injective f hf⟩,
   fun ⟨f,hf⟩ => pair_pos_of_injective A B h.dim_pos f hf⟩


variable {A B} in
theorem Irred.pair_pos_iff_iso (ha : A.Irred) (hb : B.Irred) :
    0 < A.pair B ↔ Nonempty (A.Iso B) := by
  constructor
  · intro h
    obtain ⟨f,hf⟩ := (A.pair_pos_iff B).mp h
    exact ⟨f.ofBijective ⟨ha.injective f hf, hb.surjective f hf⟩⟩
  · rintro ⟨e⟩
    exact ha.pair_pos_iff.mpr ⟨e.toIntertwiningMap, EquivLike.injective e⟩

theorem mult_pos_iff (i : Irr k G) :
    0 < A.mult i ↔ ∃ f : i.rep.Hom A, Function.Injective f :=
  i.irred.pair_pos_iff

section
variable {A} [IsAlgClosed k]

theorem Irred.pair_self (h : A.Irred) : A.pair A = 1 :=
  IsIrreducible.finrank_intertwiningMap_self _

theorem Irred.scalar (h : A.Irred) (f : A.Hom A) : ∃ c : k, f = c • 1 := by
  obtain ⟨c,hc⟩ :=
    IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.surjective f
  exact ⟨c,hc.symm⟩

theorem Irred.dim_of_comm [IsMulCommutative G] (h : A.Irred) : A.dim = 1 :=
  IsIrreducible.finrank_eq_one_of_isMulCommutative A.ρ

end


variable (k G) in
@[implicit_reducible] def inert (V : Type) [AddCommGroup V] [Module k V]
    [Module.Finite k V] : Artin k G where
  V := V
  ρ := trivial k G V
  isOpen_ker := by
    convert isOpen_univ using 1
    exact Set.eq_univ_of_forall (fun _ => rfl)

variable (k G) in
/-- Unit representation. -/
abbrev triv := inert k G k

@[simp] theorem dim_triv : (triv k G).dim = 1 := Module.finrank_self _

@[simp] theorem character_triv : (triv k G).character = 1 := by
  funext g
  exact ((triv k G).character_one.trans (by rw [dim_triv, Nat.cast_one]; rfl))

/-- Equivariant maps from the unit representation give invariants. -/
def homTriv : (triv k G).Hom A ≃ₗ[k] A.ρ.invariants where
  toFun f := ⟨f (1 : k), fun g => (f.map_rho g (1 : k)).symm⟩
  invFun x := ⟨LinearMap.toSpanSingleton k A.V x.val, fun g =>
    LinearMap.ext fun c => by
      change k at c
      change c • x.val = A.ρ g (c • x.val)
      rw [map_smul, x.prop g]⟩
  left_inv f := DFunLike.ext _ _ fun c => by
    change k at c
    change c • f (1 : k) = f c
    rw [← map_smul]
    exact congrArg (fun x : k => f x) (mul_one c)
  right_inv x := Subtype.ext (one_smul k x.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pair_triv :
    (triv k G).pair A = Module.finrank k A.ρ.invariants :=
  A.homTriv.finrank_eq

section Zero

variable (k G) in
/-- Zero representation. -/
abbrev null := inert k G (Fin 0 → k)

@[simp] theorem dim_null : (null k G).dim = 0 :=
  (null k G).dim_eq_zero_iff.mpr (inferInstanceAs (Subsingleton (Fin 0 → k)))

theorem character_of_dim_zero (h : A.dim = 0) : A.character = 0 := by
  have := A.dim_eq_zero_iff.mp h
  funext g
  rw [character_apply, show A.ρ g = 0 by exact Subsingleton.elim .., map_zero]
  rfl

@[simp] theorem character_null : (null k G).character = 0 :=
  character_of_dim_zero _ dim_null

theorem dim_eq_of_character_eq [CharZero k] (h : A.character = B.character) :
    A.dim = B.dim := by
  simpa using congrFun h 1

@[simp] theorem character_eq_zero_iff [CharZero k] :
    A.character = 0 ↔ A.dim = 0 :=
  ⟨fun h => by simpa using congrFun h 1,
   A.character_of_dim_zero⟩

theorem pair_of_dim_zero_left (h : A.dim = 0) : A.pair B = 0 := by
  have := A.dim_eq_zero_iff.mp h
  apply Module.finrank_zero_iff.mpr
  exact ⟨fun f g => IntertwiningMap.ext (Subsingleton.elim ..)⟩

theorem pair_of_dim_zero_right (h : B.dim = 0) : A.pair B = 0 := by
  have := B.dim_eq_zero_iff.mp h
  apply Module.finrank_zero_iff.mpr
  exact ⟨fun f g => IntertwiningMap.ext (Subsingleton.elim ..)⟩

theorem pair_self_pos_iff : 0 < A.pair A ↔ 0 < A.dim :=
  ⟨fun h => Nat.pos_of_ne_zero fun e => h.ne' (pair_of_dim_zero_left A A e),
    A.pair_self_pos⟩

theorem iso_of_dim_zero (ha : A.dim = 0) (hb : B.dim = 0) : Nonempty (A.Iso B) := by
  have := A.dim_eq_zero_iff.mp ha
  have := B.dim_eq_zero_iff.mp hb
  exact ⟨IntertwiningMap.ofBijective 0
    ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0,Subsingleton.elim ..⟩⟩⟩

@[simp] theorem pair_null_right : A.pair (null k G) = 0 :=
  pair_of_dim_zero_right _ _ dim_null

end Zero

end Artin

end OAI.NumberTheory.Transcendence
end
end

end

/-!
# Restriction and quotients of Artin representations

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

variable {H : Type} [Group H] [TopologicalSpace H]

section
variable (f : H →* G) (hf : Continuous f)

def homComp : A.Hom B →ₗ[k] (A.comp f hf).Hom (B.comp f hf) where
  toFun x := ⟨x.toLinearMap, fun h => x.isIntertwining' (f h)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def homCompEquiv (hs : Function.Surjective f) :
    A.Hom B ≃ₗ[k] (A.comp f hf).Hom (B.comp f hf) where
  __ := A.homComp B f hf
  invFun x := ⟨x.toLinearMap, hs.forall.mpr x.isIntertwining'⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem pair_comp (hs : Function.Surjective f) :
    (A.comp f hf).pair (B.comp f hf) = A.pair B :=
  (A.homCompEquiv B f hf hs).finrank_eq.symm


def subrepComp (hs : Function.Surjective f) :
    Subrepresentation A.ρ ≃o Subrepresentation (A.comp f hf).ρ where
  toFun W := ⟨W.toSubmodule, fun h => W.apply_mem_toSubmodule (f h)⟩
  invFun W := ⟨W.toSubmodule, hs.forall.mpr W.apply_mem_toSubmodule⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem irred_comp (hs : Function.Surjective f) :
    (A.comp f hf).Irred ↔ A.Irred :=
  (A.subrepComp f hf hs).isSimpleOrder_iff.symm

end


section
variable (f : G →* H) (hs : Function.Surjective f)
  (ho : IsOpenMap f) (ha : f.ker ≤ A.ρ.ker)

def descended (hs : Function.Surjective f) (ha : f.ker ≤ A.ρ.ker) :
    Representation k H A.V :=
  (QuotientGroup.lift _ A.ρ ha).comp
    (QuotientGroup.quotientKerEquivOfSurjective f hs).symm.toMonoidHom

omit [TopologicalSpace H] in
lemma descended_apply (g : G) : A.descended f hs ha (f g) = A.ρ g := by
  let e := QuotientGroup.quotientKerEquivOfSurjective f hs
  change (QuotientGroup.lift _ A.ρ ha) (e.symm (e ↑g)) = _
  rw [e.symm_apply_apply]
  rfl

/-- Pass through an epimorphism. -/
@[implicit_reducible] def descend (hs : Function.Surjective f)
    (ho : IsOpenMap f) (ha : f.ker ≤ A.ρ.ker) : Artin k H where
  V := A.V
  ρ := A.descended f hs ha
  isOpen_ker := by
    rw [← Set.image_preimage_eq ((A.descended f hs ha).ker : Set H) hs]
    apply ho
    convert A.isOpen_ker using 1
    ext g
    change A.descended f hs ha (f g) = 1 ↔ A.ρ g = 1
    rw [descended_apply]

@[simp] theorem descend_apply (g : G) : (A.descend f hs ho ha).ρ (f g) = A.ρ g :=
  descended_apply ..


@[simp] theorem descend_comp (hf : Continuous f) : (A.descend f hs ho ha).comp f hf = A := by
  cases A
  dsimp only [comp, descend]
  congr 1
  apply MonoidHom.ext
  intro g
  rw [MonoidHom.comp_apply, descended_apply]

@[simp] theorem character_descend (g : G) :
    (A.descend f hs ho ha).character (f g) = A.character g := by
  rw [character_apply,descend_apply]
  rfl

end


def kernel : OpenNormalSubgroup G where
  toSubgroup := A.ρ.ker
  isOpen' := A.isOpen_ker
  isNormal' := MonoidHom.normal_ker _

section
variable [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]

/-- As a representation of a quotient group. -/
@[implicit_reducible]
def quotient (h : N ≤ A.ρ.ker) : Artin k (G ⧸ N) :=
  A.descend (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
    QuotientGroup.isOpenMap_coe (by rwa [QuotientGroup.ker_mk'])

variable (h : N ≤ A.ρ.ker)

@[simp] theorem character_quotient (g : G) :
    (A.quotient N h).character (g : G ⧸ N) = A.character g :=
  A.character_descend ..

@[simp] theorem quotient_comp :
    (A.quotient N h).comp (QuotientGroup.mk' N) QuotientGroup.continuous_mk = A :=
  A.descend_comp ..

end


variable [IsTopologicalGroup G] [CompactSpace G]

theorem uniform_order : ∃ n : ℕ, 0 < n ∧ ∀ g, A.ρ g ^ n = 1 := by
  let N := A.kernel.toSubgroup
  refine ⟨Nat.card (G ⧸ N), Nat.card_pos, fun g => ?_⟩
  rw [← map_pow]
  change _ ∈ N
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, pow_card_eq_one']

end Artin

end OAI.NumberTheory.Transcendence
