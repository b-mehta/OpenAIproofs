module

public import OAI.NumberTheory.EffectiveVojta.CutSolver.Properness
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.Arithmetic
public import OAI.NumberTheory.EffectiveVojta.FiniteTuples
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.SearchCriterion
public import OAI.NumberTheory.EffectiveVojta.ExceptionalEquationTransfer
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.AlgebraicClosure

section
-- merged from OAI.NumberTheory.EffectiveVojta.CutSolver.Specification

/-!
# Search for an exceptional equation and bound

The input specifies a number field, a list of patches and auxiliary data.
Acceptance implies validity and rules out counterexamples with sufficient
slack on the indicated principal open. A condition at a generic point of
one nonempty patch suffices to guarantee termination.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta.CutSolver

/-- The list of patches and payloads. -/
abbrev Instance (L G : Type) := (Coeff × List (EqPatch × L)) × G

/-- A cut and a bound. -/
abbrev Answer := (ℕ × Poly) × ℕ

universe u
variable {C : Type u}

/-- Client data for the search problem. -/
structure Ctx (L G : Type) (F : Fam C) where
  β : ∀ c, F c
  xs : ∀ c, List (F c)
  slack : C → ℕ
  Bad : C → L → G → Prop

namespace Ctx

variable {L G : Type} {F : Fam C} (D : Ctx L G F)

section

variable [∀ c, Field (F c)]

/-- Guarantee about an answer, in standard semantics. -/
def Accepts (i : Instance L G) (a : Answer) : Prop :=
  ∃ q l, i.1.2[a.1.1]? = some (q, l) ∧ Valid i.1.1 q a.1.2 ∧
    ∀ c, Off i.1.1 q a.1.2 (D.β c) (D.xs c) → a.2 ≤ D.slack c →
      ¬ D.Bad c l i.2

/-- Search test (candidate is bad in a particular context). -/
def Reject (c : C) (i : Instance L G) (a : Answer) : Prop :=
  ¬ ∃ q l, i.1.2[a.1.1]? = some (q, l) ∧ Valid i.1.1 q a.1.2 ∧
    (Off i.1.1 q a.1.2 (D.β c) (D.xs c) → a.2 ≤ D.slack c → ¬ D.Bad c l i.2)

/-- Solver postcondition follows from no rejection. -/
theorem accepts [Nonempty C] (i : Instance L G) (a : Answer)
    (h : ∀ c, ¬D.Reject c i a) : D.Accepts i a := by
  simp only [Reject, not_not] at h
  obtain ⟨q, l, e, hv, -⟩ := h (Classical.arbitrary C)
  refine ⟨q, l, e, hv, fun c => ?_⟩
  obtain ⟨_, _, e', -, hc⟩ := h c
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans e'))
  exact hc

end

def iBeta (M : ManySortedModel C) : M.ty F :=
  M.fn F (tag% "CutSolver.beta") D.β

def iXs (M : ManySortedModel C) : M.ty F.list :=
  M.fn F.list (tag% "CutSolver.xs") D.xs

def iSlack (M : ManySortedModel C) : M.N :=
  M.fn .nat (tag% "CutSolver.slack") D.slack

variable [Nonempty L] [Nonempty G] [Named L] [Named G]

def iBad (M : ManySortedModel C) (l : M.ty (.quote L)) (g : M.ty (.quote G)) : Prop :=
  M.fn (.quote L ⟶ₛ .quote G ⟶ₛ .prop) (tag% "CutSolver.Bad") D.Bad l g

variable [Primcodable L] [Primcodable G] [∀ c, Field (F c)]

/-- A sufficient condition to guarantee termination. -/
def Promise (W : ManySortedModel C → Prop) (i : Instance L G) : Prop :=
  ∃ q l, (q, l) ∈ i.1.2 ∧
  ∃ (K : Type) (_ : Field K) (_ : NumberField K)
    (X : Scheme.{0}) (_ : IrreducibleSpace X)
    (π : X ⟶ Sp K) (_ : LocallyOfFiniteType π)
    (P : Patch π) (α : K),
    i.1.1.Represents α ∧ q.Encodes α P ∧ (P.U : Set X).Nonempty ∧
    ∀ (M : ManySortedModel C) [M.Basic] [M.FieldLaws F], W M →
    ∀ [Algebra K (M.ty F)] (x : X.pt (M.ty F)),
      π.pt x = Sp.pt (algebraMap K (M.ty F)) →
      x.support = genericPoint X → x.support ∈ P.U →
      algebraMap K (M.ty F) α = D.iBeta M →
      M.list (P.coord x) = D.iXs M →
      (∀ n : ℕ, (n : M.N) ≤ D.iSlack M) →
      ¬ D.iBad M (M.quote l) (M.quote i.2)

/-- Target for request preparation, given an event for `W` (and suitable sorts). -/
abbrev Ready (W : ManySortedModel C → Prop) :=
  ManySortedModel.Request (D.Promise W) D.Reject

end Ctx

end OAI.NumberTheory.EffectiveVojta.CutSolver
end

end

section
-- merged from OAI.NumberTheory.EffectiveVojta.CutSolver.Feasibility

/-!
# Rejection of feasible exceptional equations

Suppose a patch contains a point outside the proposed zero locus over every
algebraically closed extension of ℚ. Transfer to the interpreted algebraic closure
then establishes validity of the equation internally. Rejection therefore yields
a counterexample with the required slack, uniformly in the input codes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx
open ManySortedModel

universe u
variable {C : Type u}

/-- Hypothesis ensuring shadows see this cut as valid. -/
def Feasible (k : Coeff) (q : EqPatch) (p : Poly) : Prop :=
  ∀ (T : Type) [Field T] [CharZero T] [IsAlgClosed T],
    ∃ β : T, ∃ xs, Off k q p β xs

/-- Indexing a quoted list at a standard index. -/
def quotedRow (A : Type) [Primcodable A] [Nonempty A] [Named A] [ValidCode C A] :
    Event fun M : ManySortedModel C =>
      ∀ [M.Basic] (rows : List A) (j : ℕ) (a : A),
        rows[j]? = some a →
        (j : M.N) < M.llength (A := .quote A) (M.quote rows) ∧
        M.lgetD (A := .quote A) (M.quote rows) j (M.quote a) = M.quote a := by
  at_generic M =>
  intro _ rows j a ha
  rw [here% (quote_list A), here% (length_list (.quote A)),
    here% (getD_list (.quote A))]
  constructor
  · rw [List.length_map]
    obtain ⟨h, -⟩ := List.getElem?_eq_some_iff.mp ha
    exact Nat.cast_lt.mpr h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, ha]; rfl

variable {L G : Type} {F : Fam C} [∀ c, Field (F c)] (D : Ctx L G F)

/-- Interpretation over a standard context at a valid cut. -/
theorem reject_at (c : C) (k : Coeff) (rows : List (EqPatch × L)) (g : G)
    (j : ℕ) (q : EqPatch) (l : L) (p : Poly) (n : ℕ)
    (h : j < rows.length ∧ rows.getD j (q, l) = (q, l)) (hv : Valid k q p) :
    D.Reject c ((k, rows), g) ((j, p), n) ↔
    Off k q p (D.β c) (D.xs c) ∧ n ≤ D.slack c ∧ D.Bad c l g := by
  have e : rows[j]? = some (q, l) := by
    refine List.getElem?_eq_some_iff.mpr ⟨h.1, ?_⟩
    have hg := h.2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h.1] at hg
    exact hg
  simp [Reject, e, hv]

variable [Nonempty L] [Nonempty G] [Named L] [Named G] [Primcodable L] [Primcodable G]

/-- Interpretation of rejection at feasible candidates. -/
def Reliable (M : ManySortedModel C) : Prop :=
  ∃ (_ : M.Basic) (_ : M.FieldLaws F),
  Function.Injective (M.list (A := F)) ∧
  ∀ (k : Coeff) (rows : List (EqPatch × L)) (g : G)
    (j : ℕ) (q : EqPatch) (l : L) (p : Poly) (n : ℕ),
    rows[j]? = some (q, l) → Feasible k q p →
    (M.test D.Reject ((k, rows), g) ((j, p), n) ↔
      (∃ xs, M.list xs = D.iXs M ∧ Off k q p (D.iBeta M) xs) ∧
      (n : M.N) ≤ D.iSlack M ∧ D.iBad M (M.quote l) (M.quote g))

variable [∀ c, CharZero (F c)] [ValidCode C L] [ValidCode C G]

set_option synthInstance.maxSize 2048 in -- ValidCode instance tree
def reliable : Event D.Reliable := by
  let T : Fam C := ⟨tag% "CutSolver.algcl", fun _ => AlgebraicClosure ℚ, fun _ => inferInstance⟩
  at_generic M =>
  have hb := here% (basic C)
  have hf := here% (fieldLaws F)
  refine ⟨hb, hf, here% (list_injective F), ?_⟩
  intro k rows g j q l p n e feasible
  have hv : ∃ β : M.ty T, ∃ X, M.eqPatchOff (M.quote k) (M.quote q) (M.quote p) β X := by
    have ht := here% (fieldLaws T)
    have := here% (isAlgClosed T)
    obtain ⟨β, xs, ho⟩ := feasible (M.ty T)
    exact ⟨β, M.list xs, (here% (Off.shadow T) k q p β _).mpr ⟨xs, rfl, ho⟩⟩
  have idx := here% (quotedRow (EqPatch × L)) rows j _ e
  rw [here% (quote_prod EqPatch L)] at idx
  rw [← here% (Off.shadow F)]
  unfold test
  rw [here% (quote_prod (Coeff × List (EqPatch × L)) G),
    here% (quote_prod Coeff (List (EqPatch × L))),
    here% (quote_prod (ℕ × Poly) ℕ), here% (quote_prod ℕ Poly),
    here% quote_nat, here% quote_nat]
  revert idx hv
  transfer
  intros; apply reject_at <;> assumption

end OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx
end
end

end

/-!
# Existence of an accepted equation and bound

On a nonempty patch, consider all equations with nonempty principal open and all
candidate bounds. A simultaneous rejection would give a point in every dense
principal open, with arbitrarily large slack. The promise excludes this generic
counterexample.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx
open ManySortedModel

universe u
variable {C : Type u} {L G : Type} [Primcodable L] [Primcodable G]
  [Nonempty L] [Nonempty G] [Named L] [Named G] [ValidCode C L] [ValidCode C G]
  {F : Fam C} [∀ c, Field (F c)] [∀ c, CharZero (F c)]

def ready (D : Ctx L G F) {W : ManySortedModel C → Prop} (hw : Event W) : D.Ready W where
  U M := W M ∧ D.Reliable M
  evt := hw.and D.reliable
  ready := by
    rintro ⟨⟨k, rows⟩, g⟩ promise
    obtain ⟨q, l, inRows, K, _, _, X, _, π, _, P, α, hα, hq, hne, safe⟩ := promise
    have hU : genericPoint X ∈ P.U := by
      obtain ⟨z, hz⟩ := hne
      exact (genericPoint_specializes z).mem_open P.U.isOpen hz
    obtain ⟨j, e⟩ := List.mem_iff_getElem?.mp inRows
    let ok (p : Poly) := genericPoint X ∈ P.outside α p
    have feasible {p} (hp : ok p) : Feasible k q p := by
      intro T _ _ _
      exact (exists_off_iff hα hq p T).mpr ⟨_, hp⟩
    let a (p : Poly) (n : ℕ) : Answer := ((j, p), n)
    refine ⟨{b | ∃ p n, ok p ∧ b = a p n}, ?_, ?_⟩
    · rintro M ⟨hW, _, _, inj, read⟩ reject
      -- Consequences of rejecting all candidates.
      have failures := fun (p) (hp : ok p) (n) =>
        (read k rows g j q l p n e (feasible hp)).mp (reject (a p n) ⟨p, n, hp, rfl⟩)
      -- Use one to identify the counterexample point.
      obtain ⟨p₀, hp₀, -⟩ := P.exists_outside_le hα hU hU
      obtain ⟨⟨xs, hx, ho⟩, -, bad⟩ := failures p₀ hp₀ 0
      obtain ⟨_, x, hβ, hπ, rfl, hout⟩ := (off_iff hα hq p₀ _ _).mp ho
      refine safe M hW x hπ ?_ hout.1 hβ hx (fun n => (failures p₀ hp₀ n).2.1) bad
      -- Using all gives genericity of x.
      refine P.eq_genericPoint hα hU fun p hp => ?_
      obtain ⟨xs, hxs, ho⟩ := (failures p hp 0).1
      refine (P.mem_outside α p hπ).mpr ⟨hout.1, ?_⟩
      rw [hβ, inj (hx.trans hxs.symm)]
      exact ho.2.2
    · rintro _ ⟨p₁, n₁, hp₁, rfl⟩ _ ⟨p₂, n₂, hp₂, rfl⟩
      obtain ⟨p, hp, hsub⟩ := P.exists_outside_le hα hU
        (V := P.outside α p₁ ⊓ P.outside α p₂) ⟨hp₁, hp₂⟩
      refine ⟨a p (max n₁ n₂), ⟨_, _, hp, rfl⟩, ?_⟩
      rintro M ⟨-, _, _, -, read⟩ reject
      specialize read k rows g j q l
      obtain ⟨⟨xs, hx, ho⟩, hn, bad⟩ := (read _ _ e (feasible hp)).mp reject
      obtain ⟨alg, x, hβ, hπ, rfl, hout⟩ := (off_iff hα hq p _ _).mp ho
      -- The same counterexample also fails each of the two weaker tests.
      have also (p' : Poly) (n' : ℕ) (hp' : ok p') (hout' : x.support ∈ P.outside α p')
          (hn' : n' ≤ max n₁ n₂) :
          M.test D.Reject ((k, rows), g) (a p' n') :=
        (read _ _ e (feasible hp')).mpr
          ⟨⟨_, hx, (off_iff hα hq p' _ _).mpr ⟨alg, x, hβ, hπ, rfl, hout'⟩⟩,
          le_trans (Nat.cast_le.mpr hn') hn, bad⟩
      exact ⟨also _ _ hp₁ (hsub hout).1 (le_max_left _ _),
        also _ _ hp₂ (hsub hout).2 (le_max_right _ _)⟩

end OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx
