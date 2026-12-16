module

public import OAI.NumberTheory.Transcendence.Arith.Artin.ScalarAction
public import OAI.NumberTheory.Transcendence.Arith.Artin.Galois

/-!
# Lines and eigenspaces

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation Arith

variable {G : Type} [Group G] [TopologicalSpace G]

namespace Artin

variable (A : Artin qbar G) (χ : CFT.Char G)

/-- One-dimensional representations are characters. -/
theorem exists_char (h : A.dim = 1) : ∃ χ : CFT.Char G, A.character = χ := by
  let χ : G →* qbar := {
    toFun := A.character
    map_one' := by rw [character_one, h, Nat.cast_one]
    map_mul' := fun g t => (A.acts_of_dim_one h g).mul_character t
  }
  refine ⟨⟨χ, ?_⟩, rfl⟩
  convert A.isOpen_ker using 1
  ext g
  change A.character g = 1 ↔ g ∈ A.ρ.ker
  rw [← acts_one]
  exact ⟨fun he => he ▸ A.acts_of_dim_one h g,
    fun he => by rw [he.character, h, Nat.cast_one, one_mul]⟩

theorem exists_toArtin (h : A.dim = 1) :
    ∃ χ : CFT.Char G, A.character = χ.toArtin.character := by
  simpa only [CFT.Char.toArtin_character] using A.exists_char h


/-- Space of vectors transforming by a character. -/
def weight : Submodule qbar A.V where
  carrier := {x | ∀ g, A.ρ g x = χ g • x}
  zero_mem' g := by rw [map_zero, smul_zero]
  add_mem' hx hy g := by rw [map_add, hx, hy, smul_add]
  smul_mem' c x hx g := by rw [map_smul, hx, smul_comm]

/-- Maps from a character pick out vectors of that weight. -/
def homWeight : χ.toArtin.Hom A ≃ₗ[qbar] A.weight χ where
  toFun f := ⟨f (1 : qbar), fun g => by rw [← f.map_rho, ← map_smul]; rfl⟩
  invFun x := ⟨LinearMap.toSpanSingleton qbar A.V x.val, fun g =>
    LinearMap.ext fun c => by
      change qbar at c
      change (χ g * c) • x.val = A.ρ g (c • x.val)
      rw [map_smul, x.prop g, smul_smul, mul_comm]⟩
  left_inv f := DFunLike.ext _ _ fun c => by
    change qbar at c
    change c • f (1 : qbar) = f c
    rw [← map_smul]
    exact congrArg f (mul_one c)
  right_inv x := Subtype.ext (one_smul qbar x.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl


theorem pair_char :
    χ.toArtin.pair A = Module.finrank qbar (A.weight χ) :=
  (A.homWeight χ).finrank_eq

theorem weight_independent {ι : Type*} (c : ι → CFT.Char G) (hc : Function.Injective c)
    (x : ι → A.V) (s : Finset ι) (hx : ∀ i ∈ s, x i ∈ A.weight (c i))
    (he : ∑ i ∈ s, x i = 0) : ∀ i ∈ s, x i = 0 := by
  have hl : LinearIndependent qbar (fun i => (c i : G → qbar)) :=
    (linearIndependent_monoidHom G qbar).comp (CFT.Char.toMonoidHom ∘ c)
      (CFT.Char.injective_toMonoidHom.comp hc)
  intro i hi
  refine (Module.forall_dual_apply_eq_zero_iff qbar _).mp fun f =>
    linearIndependent_iff'.mp hl s (fun j => f (x j)) ?_ i hi
  funext g
  rw [Finset.sum_apply, Pi.zero_apply]
  calc
    _ = ∑ j ∈ s, f (A.ρ g (x j)) := Finset.sum_congr rfl fun j hj => by
      rw [hx j hj g, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
    _ = 0 := by rw [← map_sum, ← map_sum, he, map_zero, map_zero]

end Artin

namespace Arith.CFT.Char

variable (χ ψ : CFT.Char G)

theorem acts (g : G) : χ.toArtin.Acts g (χ g) := rfl

instance toArtin_irred : χ.toArtin.Irred :=
  Artin.irred_of_dim_one _ χ.toArtin_dim

@[simp] theorem character_toArtin_inj :
    χ.toArtin.character = ψ.toArtin.character ↔ χ = ψ := by
  rw [toArtin_character, toArtin_character, DFunLike.coe_fn_eq]


end Arith.CFT.Char

namespace Artin

variable [IsTopologicalGroup G] [CompactSpace G] (A : Artin qbar G)

theorem exists_pair_char_pos [IsMulCommutative G] (hp : 0 < A.dim) :
    ∃ χ : CFT.Char G, 0 < χ.toArtin.pair A := by
  obtain ⟨B,h,f,hf⟩ := A.exists_irred hp
  obtain ⟨χ,hχ⟩ := B.exists_toArtin h.dim_of_comm
  exact ⟨χ, by rw [← pair_congr_left A hχ]; exact h.pair_pos_iff.mpr ⟨f,hf⟩⟩

end Artin

end OAI.NumberTheory.Transcendence
