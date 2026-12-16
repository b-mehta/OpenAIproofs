module

public import OAI.NumberTheory.Transcendence.Arith.Artin.Additive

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
