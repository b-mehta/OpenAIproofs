module

public import OAI.NumberTheory.Transcendence.Eff.Attr
public import OAI.NumberTheory.Transcendence.Eff.Program
public meta import Lean.Meta.Tactic.Subst
public meta import Lean.Meta.Tactic.Delta
public import OAI.NumberTheory.Transcendence.Eff.Basic

section
-- merged from OAI.NumberTheory.Transcendence.Eff.DataOps

/-!
# Computation with options, sums, natural numbers and Fin

More basics for `eff` (see Tactic.lean, Basic.lean).
-/

public section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

namespace Tactic

open Lean Meta Elab Lean.Elab.Tactic in
/-- Delta-expand listed declarations plus all matchers in an algorithm task.
For nonrecursive definitions by pattern matching on simple data types,
this can allow `eff` to work directly. -/
elab &"eff_expand" names:(ppSpace colGt ident)* : tactic => do
  let cs ← names.mapM fun stx => realizeGlobalConstNoOverloadWithInfo stx
  let env ← getEnv
  liftMetaTactic' fun g => do
    let g ← g.change (← instantiateMVars (← g.getType))
    g.deltaTarget (fun n => cs.contains n || isMatcherCore env n)

end Tactic

/-! ### Option -/

@[effect] theorem can_none :
    Can (ALL (α : Type u) [ERep α], getE (@none α)) := by
  eff_intro α _
  eff_split
  · eff_change getE false; eff
  · eff_intro h
    eff_abort
    cases h

@[effect] theorem can_some :
    Can (ALL (α : Type u) [ERep α], getE (@some α)) := by
  eff_intro α _ x
  eff_split
  · eff_change getE true; eff
  · eff_intro _
    eff_change getE x
    eff

@[effect] theorem can_option_isSome :
    Can (ALL (α : Type u) [ERep α], getE (@Option.isSome α)) := by
  eff_intro α _ (x,h)
  eff_apply h eff_fst

@[effect] theorem can_option_get :
    Can (ALL (α : Type u) [ERep α], getE (@Option.get α)) := by
  eff_intro α _ (x,h) p
  eff_apply h eff_snd p

@[effect] theorem splitOn_option :
    Can (ALL (α : Type u) [ERep α], INPUT x : Option α, ALL A,
      eCase (ALL _ : x = none, A) ⟶ₑ eCase (INPUT v, ALL _ : x = some v, A) ⟶ₑ
      splitOnE x A) := by
  eff_intro α _ x A n s
  eff_change A
  eff_cases h : x.isSome
  · eff
  · eff_apply s (x.get h) (by simp)
    eff
  · eff_apply n (by simpa using h)

@[effect] theorem can_option_rec :
    Can (ALL (α : Type u) (β : Option α → Type v) [ERep α] [∀ x, ERep (β x)],
      getE (@Option.rec α β)) := by
  eff_intro α β _ _ n s x
  eff_destruct! x with [] [v]
  · eff_change getE n; eff
  · eff_change getE (s v); eff

@[effect] theorem can_option_getD :
    Can (ALL (α : Type u) [ERep α],
      getE (@Option.getD α)) := by
  eff_expand Option.getD
  eff

@[effect] theorem can_option_eq :
    Can (ALL (α : Type u) [ERep α],
      decEqE α ⟶ₑ decEqE (Option α)) := by
  eff_intro α _ _ x y
  eff_destruct! x with [] [v] <;> eff_destruct! y with [] [w]
  all_goals simp; eff

/-! ### Sum -/

universe z

/-! ### More recursors -/

/-! ### Natural numbers -/

@[effect] theorem eff_nat_add : Eff (fun x y : ℕ => x + y) :=
  eff_nat₂ Primrec.nat_add.to_comp

@[effect] theorem eff_nat_sub : Eff (fun x y : ℕ => x - y) :=
  eff_nat₂ Primrec.nat_sub.to_comp

theorem eff_nat_eq_zero : Eff (fun n : ℕ => n = 0) := by
  eff_intro n
  rw [show getE (n = 0) = getE (1 - n) by
    by_cases h : n = 0
    · rw [getE_true h, h, Nat.sub_zero]
    · rw [getE_false h, show 1 - n = 0 by omega]]
  eff

@[effect] theorem eff_nat_le : Eff (fun x y : ℕ => x ≤ y) := by
  eff_intro x y
  rw [← Nat.sub_eq_zero_iff_le]
  eff [eff_nat_eq_zero]

@[effect] theorem eff_nat_lt : Eff (fun x y : ℕ => x < y) := by
  eff_intro x y
  eff_change getE (x+1 ≤ y)
  eff

@[effect] theorem can_nat_eq : Can (decEqE ℕ) := by
  eff_intro x y
  rw [le_antisymm_iff]
  eff

@[effect] theorem eff_nat_pair : Eff Nat.pair :=
  eff_nat₂ (Computable.encode (α := ℕ × ℕ))

@[effect] theorem eff_nat_unpair : Eff Nat.unpair := by
  have a : Eff (fun n : ℕ => n.unpair.1) := eff_nat_iff.mpr (Computable.fst.comp .unpair)
  have b : Eff (fun n : ℕ => n.unpair.2) := eff_nat_iff.mpr (Computable.snd.comp .unpair)
  eff_intro n
  eff_rep
  eff

@[effect] theorem splitOn_nat :
    Can (INPUT n : ℕ, ALL A,
      eCase (ALL _ : n = 0, A) ⟶ₑ
      eCase (INPUT k : ℕ, ALL _ : n = k.succ, A) ⟶ₑ
      splitOnE n A) := by
  eff_intro n A z s
  eff_change A
  eff_cases h : n = 0
  · eff
  · eff_apply z h
  · eff_apply s (n - 1) (by omega)
    eff

/-- Unbounded search; only need to decide predicate values through the
least success. -/
theorem can_nat_find_partial :
    Can (ALL (p : ℕ → Prop) [DecidablePred p] (h : ∃ n, p n),
      (INPUT k, ALL _ : k ≤ Nat.find h, getE (p k)) ⟶ₑ
      getE (Nat.find h)) := by
  eff_intro p _ h dec
  eff_suffices step : INPUT k, ALL _ : k ≤ Nat.find h, getE (Nat.find h)
  · eff_apply step 0 (Nat.zero_le _)
    eff
  eff_rec ih on k hk => Nat.find h - k
  eff_cases e : p k
  · eff_apply dec k hk
    eff
  · rw [le_antisymm (Nat.find_min' h e) hk]
    eff
  · have : k ≠ Nat.find h := by rintro hf; exact e (hf.symm ▸ Nat.find_spec h)
    eff_apply ih (k+1) (by omega) (by omega)
    eff

@[effect] theorem can_nat_find :
    Can (ALL (p : ℕ → Prop) [DecidablePred p] (h : ∃ n, p n),
      getE p ⟶ₑ getE (Nat.find h)) := by
  eff_intro p _ h _
  eff_apply can_nat_find_partial p h
  eff

/-! ### Fin -/

@[effect] theorem can_fin_mk : Can (ALL n, getE (@Fin.mk n)) := by
  eff_intro n x _
  eff_change getE x
  eff

@[effect] theorem can_fin_val : Can (ALL n, getE (@Fin.val n)) := by
  eff_intro n x
  eff_change getE x
  eff

end OAI.NumberTheory.Transcendence.Effective
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Eff.ListOps

/-!
# Computation on lists

Effectiveness of a range of standard list operations, including membership-
bounded quantifiers. Also some list-choice lemmas.
-/

public section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

/-! ### Accessors -/

@[effect] theorem can_list_length :
    Can (ALL (α : Type u) [ERep α], getE (@List.length α)) := by
  eff_intro α _ (l,h)
  eff_apply h eff_fst

@[effect] theorem can_list_get :
    Can (ALL (α : Type u) [ERep α], getE (@List.get α)) := by
  eff_intro α _ (l,h)
  eff_apply h eff_snd

@[effect] theorem can_list_getElem :
    Can (ALL (α : Type u) [ERep α],
      getE (fun (l : List α) (i : ℕ) (h : i < l.length) => l[i])) := by
  eff_intro α _ l i h
  eff_change getE (l.get ⟨i,h⟩)
  eff

@[effect] theorem can_list_getElem? :
    Can (ALL (α : Type u) [ERep α],
      getE (fun (l : List α) (i : ℕ) => l[i]?)) := by
  eff_intro α _ l i
  eff_cases h : i < l.length
  · eff
  · rw [List.getElem?_eq_getElem h]
    eff
  · rw [List.getElem?_eq_none (le_of_not_gt h)]
    eff

/-- Compute a list via length and indexed access. -/
theorem can_list :
    Can (ALL (α : Type u) [ERep α] (l : List α),
      getE l.length ⟶ₑ (INPUT i : ℕ, ALL h : i < l.length, getE (l[i]'h)) ⟶ₑ getE l) := by
  eff_intro α _ l _ g
  eff_change getE l.length ∧ₑ getE l.get
  eff_split
  · eff
  eff_intro i
  eff_apply g i.val i.isLt
  eff

/-! ### Constructors -/

@[effect] theorem can_list_nil :
    Can (ALL (α : Type u) [ERep α], getE (@List.nil α)) := by
  eff_intro α _
  eff_apply can_list
  · simp; eff
  eff_intro i h
  eff_abort
  simp at h

@[effect] theorem can_list_cons :
    Can (ALL (α : Type u) [ERep α], getE (@List.cons α)) := by
  eff_intro α _ x l
  eff_apply can_list
  · rw [List.length_cons]; eff
  eff_intro i h
  rw [List.getElem_cons]
  eff

@[effect] theorem can_list_head :
    Can (ALL (α : Type u) [ERep α], getE (@List.head α)) := by
  eff_intro α _ l h
  rw [List.head_eq_getElem]
  eff

@[effect] theorem can_list_tail :
    Can (ALL (α : Type u) [ERep α], getE (@List.tail α)) := by
  eff_intro α _ l
  eff_apply can_list
  · rw [List.length_tail]
    eff
  eff_intro i h
  rw [List.getElem_tail]
  eff

@[effect] theorem can_list_eq_nil :
    Can (ALL (α : Type u) [ERep α],
      getE (fun l : List α => l = [])) := by
  eff_intro α _ l
  eff_via l.length = 0
  · eff
  · simp

@[effect] theorem splitOn_list :
    Can (ALL (α : Type u) [ERep α], INPUT l : List α, ALL A,
      eCase (ALL _ : l = [], A) ⟶ₑ
      eCase (INPUT (x : α) (xs : List α), ALL _ : l = x :: xs, A) ⟶ₑ
      splitOnE l A) := by
  eff_intro α _ l A nil cons
  eff_change A
  eff_cases h : l = []
  · eff
  · eff_apply nil h
  · eff_apply cons (l.head h) l.tail (by simp) <;> eff

theorem can_list_induction :
    Can (ALL (α : Type u) [ERep α] (A : List α → ETask),
      A [] ⟶ₑ (INPUT (x : α) (xs : List α), A xs ⟶ₑ A (x :: xs)) ⟶ₑ
      INPUT l, A l) := by
  eff_intro α _ A nil cons
  eff_rec ih on l => l.length
  eff_destruct! l with [] [x xs]
  · eff
  · eff_apply cons x xs
    · eff
    · eff
    eff_apply ih xs (by simp)
    eff

@[effect] theorem can_list_foldr :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@List.foldr α β)) := by
  eff_intro α β _ _ f b
  eff_apply can_list_induction
  · rw [List.foldr]
    eff
  eff_intro x xs _
  rw [List.foldr]
  eff

/-- On an algorithm goal binding a list input, split into nil and cons
cases, with a hypothesis for the tail in the latter. -/
macro &"eff_list_induction " x:Lean.binderIdent xs:Lean.binderIdent ih:Lean.binderIdent : tactic =>
  `(tactic|
    (eff_apply can_list_induction
     swap
     eff_intro $x:binderIdent $xs:binderIdent $ih:binderIdent
     swap))

@[effect] theorem can_list_map :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@List.map α β)) := by
  eff_intro α β _ _ f
  eff_list_induction x xs _ <;> rw [List.map] <;> eff

@[effect] theorem can_list_append :
    Can (ALL (α : Type u) [ERep α],
      getE (@List.append α)) := by
  eff_intro α _
  eff_list_induction x xs _ <;> eff_intro ys <;> rw [List.append] <;> eff

@[effect] theorem can_list_append_notation :
    Can (ALL (α : Type u) [ERep α], getE (fun l l' : List α => l ++ l')) :=
  can_list_append

@[effect] theorem can_list_flatten :
    Can (ALL (α : Type u) [ERep α],
      getE (@List.flatten α)) := by
  eff_intro α _
  eff_list_induction x xs _ <;> rw [List.flatten] <;> eff

@[effect] theorem can_list_flatMap :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@List.flatMap α β)) := by
  eff_expand List.flatMap
  eff

@[effect] theorem can_list_any :
    Can (ALL (α : Type u) [ERep α],
      getE (@List.any α)) := by
  eff_intro α _
  eff_list_induction x xs _ <;> eff_intro p <;> rw [List.any] <;> eff

--------------------
-- Computation lemmas via length and getElem.

local macro "buildList " len:ident ppSpace elt:ident : tactic =>
  `(tactic|
    (eff_apply can_list
     · rw [$len:ident]; eff
     · eff_intro _ _
       rw [$elt:ident]; eff))

@[effect] theorem can_list_range :
    Eff List.range := by
  eff_intro n
  buildList List.length_range List.getElem_range

--------------------

/-! ### Equality, membership, bounded quantification -/

/-! ### Countable choice

We can bring `SOME` through input quantifiers for natural numbers (or
any indexing equivalent to natural number inputs, e.g. Fin). In general
one can't assume such a law: the witness could depend on runtime details
of the argument supplied. For natural numbers we reduce to a canonical
runtime argument, then fix witnesses.
-/

/-- Indexable: representation equivalent to a natural number index function
(not necessarily injective). -/
@[expose] noncomputable def indexable (α : Sort u) [ERep α] : ETask :=
  SOME i : α → ℕ, getE i ∧ₑ (ALL x, getE (i x) ⟶ₑ getE x)

theorem can_choose_index :
    Can (ALL (α : Sort u) (i : α → ℕ) (β : α → Sort v) (A : ∀ x, β x → ETask),
      (ALL x, getE (i x) ⟶ₑ SOME y, A x y) ⟶ₑ
      SOME f : ∀ x, β x, ALL x, getE (i x) ⟶ₑ A x (f x)) := by
  obtain ⟨c, hc, spec⟩ := closeNat
    (partrec_feedNat (partrec_ueval.comp .fst (.const 0)) .snd).to₂
  obtain ⟨c',hc'⟩ := exists_ueval hc
  refine ⟨Part.some (Encodable.encode c'), ?_⟩
  intro α i β A arg ha
  have h (x : α) : ∃ y, Solves (A x y) (feedNat (ueval arg.num 0) (i x)) := by
    rw [arg.spec]
    exact solves_feedNat (ha x)

  rw [callE_some, ueval_encode, show c'.eval arg.num = _ from hc' arg.num]
  exact ⟨fun x => (h x).choose, fun x => spec _ _ _ (h x).choose_spec⟩

theorem can_choose :
    Can (ALL (α : Sort u) [ERep α] (β : α → Sort v) (A : ∀ x, β x → ETask),
      indexable α ⟶ₑ (INPUT x, SOME y, A x y) ⟶ₑ
      SOME f : ∀ x, β x, INPUT x, A x (f x)) := by
  eff_intro α _ β A ix g
  eff_obtain i (enc) := ix
  eff_obtain f (alg) := can_choose_index α i β A
  · eff_intro x _
    eff_apply g x
    eff_apply enc eff_snd x
    eff
  eff_use f
  eff_intro x
  eff_apply alg x
  eff_apply enc eff_fst x
  eff

theorem can_choose_spec :
    Can (ALL (α : Sort u) [ERep α] (β : α → Sort v) (p : ∀ x, β x → Prop)
      (A : ∀ x, β x → ETask),
      indexable α ⟶ₑ (INPUT x, SOME y, ensureE (p x y) (A x y)) ⟶ₑ
      SOME f : ∀ x, β x, ensureE (∀ x, p x (f x)) (INPUT x, A x (f x))) := by
  eff_intro α _ β p A _ g
  eff_obtain f (alg) := can_choose α (fun x => Subtype (p x)) (fun x y => A x y.val)
  · eff
  · eff_intro x
    eff_obtain y hy (h) := g x
    · eff
    eff_use ⟨y, hy⟩
    eff_apply h
  eff_use fun x => (f x).val
  eff_split
  · eff_apply alg
  · exact fun x => (f x).property

theorem can_choose_find :
    Can (ALL (α : Sort u) [ERep α] (β : α → Type v) [∀ x, ERep (β x)] (p : ∀ x, β x → Prop),
      indexable α ⟶ₑ (INPUT x, FIND y, p x y) ⟶ₑ
      FIND f : ∀ x, β x, ∀ x, p x (f x)) := by
  eff_intro α _ β _ p _ g
  eff_apply can_choose_spec α β p (fun _ y => getE y)
  · eff
  · eff_apply g

@[effect] theorem can_index_nat : Can (indexable ℕ) := by
  eff_use id
  unfold id
  eff

end OAI.NumberTheory.Transcendence.Effective
end

end

/-!
# Semidecision and search

* `semi` asks to compute a semidecision (r.e. predicate).
* `enumerate`: task of effectively enumerating a type.
* `can_semi_exists`: existential quantification over an enumerated type.
* `can_search`: find a witness for such an existential.
* `can_or_cases`, `can_decide_semi`: branching or deciding by parallel semidecision.

Manual tactics here (`eff_search`, `eff_search_eq`, `eff_or`,
`eff_true_semi`, `eff_false_semi`, `eff_semi_via`) supplement
those in Tactic.lean and Basic.lean.
-/

public section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

/-! ### Semidecidable = existential over a decidable predicate -/

open Nat.Partrec (Code)

/-- A bounded-time test. -/
def haltBy (i k : ℕ) : Prop :=
  ((Denumerable.ofNat Code i).evaln k 0).isSome

theorem dom_iff_haltBy (i : ℕ) : (ueval i 0).Dom ↔ ∃ k, haltBy i k := by
  rw [ueval_spec, Part.dom_iff_mem]
  simp only [Code.evaln_complete, haltBy, Option.isSome_iff_exists, Option.mem_def]
  exact exists_comm

@[effect] theorem eff_haltBy : Eff haltBy := by
  have he : Computable₂ (fun i k => (Denumerable.ofNat Code i).evaln k 0) :=
    (Code.primrec_evaln.to_comp.comp
      ((Computable.snd.pair ((Computable.ofNat Code).comp .fst)).pair (.const 0))).to₂

  have effCode : Eff (fun i k => Encodable.encode ((Denumerable.ofNat Code i).evaln k 0)) :=
    eff_nat₂ (Computable.encode.comp he).to₂
  eff_intro i k
  eff_via Encodable.encode ((Denumerable.ofNat Code i).evaln k 0) ≠ 0
  · eff
  · unfold haltBy
    cases ((Denumerable.ofNat Code i).evaln k 0) <;> simp

/-- Turn any solution of a semi into a decidable predicate. If it's a
solution for multiple semis (necessarily equivalent), we get the
specification simultaneously. No need to even know a solution exists
(if α is empty). -/
theorem can_semi_test_all :
    Can (ALL (α : Sort u) (p : α → Prop), (ALL x, semi (p x)) ⟶ₑ
      FIND q : ℕ → Prop, ∀ x, p x ↔ ∃ k, q k) := by
  eff_intro α p h
  eff_obtain i hi := can_thunk (ALL x, semi (p x))
  · eff_apply h
  eff_use haltBy i
  · eff
  · intro x
    exact (show _ ↔ _ from hi x).symm.trans (dom_iff_haltBy i)

theorem can_semi_test :
    Can (ALL p : Prop, semi p ⟶ₑ FIND q : ℕ → Prop, p ↔ ∃ k, q k) := by
  eff_intro p _
  eff_obtain q h := can_semi_test_all Unit (fun _ => p)
  · eff
  eff_use q
  · eff
  · exact h ()

set_option backward.isDefEq.respectTransparency false in
theorem can_semi_of_test : Can (INPUT p : ℕ → Prop, semi (∃ k, p k)) := by
  let test (i k : ℕ) := (feedNat (ueval i 0) k).map (fun n => decide (n = 1))
  have ht : Partrec₂ test :=
    ((partrec_feedNat (partrec_ueval.comp .fst (.const 0)) .snd).map
      (Primrec.eq.decide.to_comp.comp .snd (.const 1)).to₂).to₂
  obtain ⟨c,hc⟩ := exists_ueval (Partrec.rfind ht)
  refine ⟨Part.some (Encodable.encode c), ?_⟩
  intro p arg ha
  rw [callE_some, ueval_encode, show c.eval arg.num = _ from hc arg.num]
  classical
  have e (k : ℕ) : test arg.num k = Part.some (decide (p k)) := by
    dsimp only [test]
    rw [arg.spec]
    have h : Solves (getE (p k)) (feedNat arg.out k) := solves_feedNat (ha k)
    by_cases hp : p k
    · rw [getE_true hp] at h
      rw [show feedNat arg.out k = Part.some 1 from h]
      simp [hp]
    · rw [getE_false hp] at h
      rw [show feedNat arg.out k = Part.some 0 from h]
      simp [hp]
  change (Nat.rfind _).Dom ↔ _
  simp [Nat.rfind_dom, e]


namespace Tactic

theorem viaSemi (s : EEnv) (e : EProg) (p q : Prop)
    (h : Runs s e (semi q)) (eqn : q ↔ p) : Runs s e (semi p) :=
  (propext eqn) ▸ h

open Lean Meta Elab Lean.Elab.Tactic in
/-- For semidecision, reduce to equivalent problem. -/
elab &"eff_semi_via " q:term : tactic => holeTactic fun hole => do
  let some a ← withDefault <| whnfUntil hole.task ``semi
    | throwError "expected semi"
  let p := a.appArg!
  let (q, gs) ← elabWithHoles q (mkSort 0)
  let g ← mkHole hole.env hole.slot (mkApp (mkConst ``semi) q) (← hole.goal.getTag)
  let h ← hole.newProof (mkApp2 (mkConst ``Iff) q p)
  setProof hole.goal <| mkApp6 (mkConst ``viaSemi) hole.env (mkMVar hole.slot)
    p q (mkMVar g.goal) h
  return gs ++ [g.goal, h.mvarId!]

end Tactic

@[effect low] theorem can_semi_of_decide :
    Can (ALL p : Prop, getE p ⟶ₑ semi p) := by
  eff_intro p _
  eff_semi_via ∃ _ : ℕ, p
  · eff_apply can_semi_of_test
    eff
  · simp

/-! ### Logic -/

/-- Projecting out an invisible existential. If a single algorithm is
correct for each of the semis, transcode to a common test, then check
also nonemptiness. -/
theorem can_semi_exists_uniform :
    Can (ALL (α : Sort u) (p : α → Prop),
      semi (Nonempty α) ⟶ₑ (ALL x, semi (p x)) ⟶ₑ semi (∃ x, p x)) := by
  eff_intro α p _ h
  eff_obtain q hq := can_semi_test (Nonempty α)
  · eff
  eff_obtain r hr := can_semi_test_all α p
  · eff_apply h
  eff_semi_via ∃ n : ℕ, q n.unpair.1 ∧ r n.unpair.2
  · eff_apply can_semi_of_test
    eff
  · constructor
    · rintro ⟨_, h1, h2⟩
      obtain ⟨x⟩ := hq.mpr ⟨_, h1⟩
      exact ⟨x, (hr x).mpr ⟨_, h2⟩⟩
    · rintro ⟨x,hx⟩
      obtain ⟨n,hn⟩ := hq.mp ⟨x⟩
      obtain ⟨k,hk⟩ := (hr x).mp hx
      exact ⟨Nat.pair n k, by simp [hn,hk]⟩

/-! ### Dovetailing for natural numbers -/

theorem can_semi_test_nat :
    Can (ALL p : ℕ → Prop, (INPUT n, semi (p n)) ⟶ₑ
      FIND q : ℕ → ℕ → Prop, ∀ n, p n ↔ ∃ k, q n k) := by
  eff_intro p _
  eff_apply can_choose_find ℕ (fun _ => ℕ → Prop) (fun n q => p n ↔ ∃ k, q k)
  · eff
  eff_intro n
  eff_apply can_semi_test
  eff

/-! ### Parallel cases -/

theorem can_or_cases :
    Can (ALL (p q : Prop) (_ : p ∨ q) (A : ETask),
      semi p ⟶ₑ semi q ⟶ₑ (ALL _ : p, A) ⟶ₑ (ALL _ : q, A) ⟶ₑ A) := by
  classical
  eff_intro p q h A _ _ left right
  eff_obtain u hu := can_semi_test p
  · eff
  eff_obtain v hv := can_semi_test q
  · eff
  have hex : ∃ n, u n ∨ v n := by rw [exists_or, ← hu, ← hv]; exact h
  eff_cases h' : u (Nat.find hex)
  · eff
  · eff_apply left (hu.mpr ⟨_, h'⟩)
  · eff_apply right (hv.mpr ⟨_, (Nat.find_spec hex).resolve_left h'⟩)

/-- Branch by two semidecisions. Leaves goals: prove disjunction,
semidecide left, semidecide right, two algorithm branches. -/
macro &"eff_or " x:Lean.binderIdent " : " p:term " | "
    y:Lean.binderIdent " : " q:term : tactic =>
  `(tactic|
    (eff_apply can_or_cases ($p) ($q) _ _ eff_arrow eff_arrow eff_arrow eff_arrow eff_stop
     rotate_left 3
     eff_intro $x:binderIdent
     swap
     eff_intro $y:binderIdent
     swap
     rotate_right 3))


/-! ### Effective enumeration -/

/-- Constructor via slots with merely semidecidable occupancy. -/
theorem can_enumerate :
    Can (ALL (α : Sort u) [ERep α] (r : ℕ → α → Prop) (_ : ∀ x, ∃ n, r n x),
      (INPUT n, semi (∃ x, r n x)) ⟶ₑ
      (INPUT n, ALL (x : α) (_ : r n x), getE x) ⟶ₑ
      enumerate α) := by
  eff_intro α _ r cover occ gen
  eff_obtain q h := can_semi_test_nat (fun n => ∃ x, r n x)
  · eff_apply occ
  eff_use fun i x => q i.unpair.1 i.unpair.2 ∧ r i.unpair.1 x
  eff_split
  · eff_split
    · eff_intro i
      eff_via q i.unpair.1 i.unpair.2
      · eff
      · apply propext
        exact ⟨fun hi => by
          obtain ⟨x,hx⟩ := (h _).mpr ⟨_,hi⟩
          exact ⟨x,hi,hx⟩,
          fun ⟨_,hi,_⟩ => hi⟩
    · eff_intro i x hx
      eff_apply gen _ x hx.2
      eff
  · intro x
    obtain ⟨n,hn⟩ := cover x
    obtain ⟨k,hk⟩ := (h n).mp ⟨x,hn⟩
    exact ⟨Nat.pair n k, by simpa using And.intro hk hn⟩

@[effect] theorem can_semi_nonempty :
    Can (ALL (α : Type u) [ERep α], enumerate α ⟶ₑ semi (Nonempty α)) := by
  eff_intro α _ en
  eff_obtain r cover := en
  eff_semi_via ∃ n x, r n x
  · eff_apply can_semi_of_test
    eff
  · exact ⟨fun ⟨_,x,_⟩ => ⟨x⟩, fun ⟨x⟩ => by
      obtain ⟨n,hn⟩ := cover x; exact ⟨n,x,hn⟩⟩

theorem can_element :
    Can (ALL (α : Sort u) [ERep α] (_ : Nonempty α), enumerate α ⟶ₑ SOME x : α, getE x) := by
  classical
  eff_intro α _ ne en
  eff_obtain r cover (alg) := en
  have h : ∃ n x, r n x := by
    obtain ⟨x⟩ := ne
    obtain ⟨n,hn⟩ := cover x
    exact ⟨n,x,hn⟩
  obtain ⟨x,hx⟩ := Nat.find_spec h
  eff_use x
  eff_apply alg eff_snd _ x hx
  eff


@[effect] theorem can_enum_subtype :
    Can (ALL (α : Type u) [ERep α] (p : α → Prop),
      enumerate α ⟶ₑ (INPUT x, semi (p x)) ⟶ₑ enumerate (Subtype p)) := by
  eff_intro α _ p en pos
  eff_obtain r cover (alg) := en
  eff_apply can_enumerate (Subtype p) (fun n x => r n x.val) (fun x => cover x.val)
  · eff_intro n
    eff_semi_via ∃ x : Subtype (r n), p x.val
    · eff_apply can_semi_exists_uniform
      · eff_semi_via ∃ x, r n x
        · eff_apply can_semi_of_decide
          eff
        · exact nonempty_subtype.symm
      eff_intro x
      eff_apply pos
      eff_apply alg eff_snd n x.val x.property
      eff
    · exact ⟨fun ⟨x,h⟩ => ⟨⟨x.val, h⟩, x.property⟩,
          fun ⟨x,h⟩ => ⟨⟨x.val,h⟩, x.property⟩⟩
  · eff_intro n x hx
    eff_change getE x.val
    eff_apply alg eff_snd n x.val hx
    eff

@[effect] theorem can_semi_exists :
    Can (ALL (α : Type u) [ERep α] (p : α → Prop),
      enumerate α ⟶ₑ (INPUT x, semi (p x)) ⟶ₑ semi (∃ x, p x)) := by
  eff_intro α _ p _ _
  eff_semi_via Nonempty (Subtype p)
  · eff
  · exact nonempty_subtype

theorem can_search :
    Can (ALL (α : Type u) [ERep α] (p : α → Prop) (_ : ∃ x, p x),
      enumerate α ⟶ₑ (INPUT x, semi (p x)) ⟶ₑ FIND x, p x) := by
  eff_intro α _ p hex _ _
  eff_obtain x := can_element (Subtype p) (nonempty_subtype.mpr hex)
  · eff
  eff_use x.val
  · eff
  · exact x.property

theorem can_search_eq :
    Can (ALL (α : Type u) [ERep α] (x : α) (p : α → Prop) (_ : ∀ y, p y ↔ y = x),
      enumerate α ⟶ₑ (INPUT y, semi (p y)) ⟶ₑ getE x) := by
  eff_intro α _ x p h _ _
  eff_obtain y hy := can_search α p ⟨x, (h x).mpr rfl⟩
  · eff
  · eff
  rw [← (h y).mp hy]
  eff

/-- On `getE x`, compute by search with the given characterization.
Leaves equivalence proof, enumeration task, semidecision task. -/
macro &"eff_search_eq " p:term : tactic =>
  `(tactic| eff_apply can_search_eq _ _ ($p) _ eff_arrow eff_arrow eff_stop)


/-! ### Composing enumerations -/

theorem can_enum_surj :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β] (f : α → β)
      (_ : Function.Surjective f),
      enumerate α ⟶ₑ getE f ⟶ₑ enumerate β) := by
  eff_intro α β _ _ f surj en _
  eff_obtain r cover (alg) := en
  eff_use fun n y => ∃ x, r n x ∧ f x = y
  eff_split
  · eff_split
    · eff_intro n
      eff_via ∃ x, r n x
      · eff
      · exact propext ⟨fun ⟨x,h⟩ => ⟨_,x,h,rfl⟩, fun ⟨_,x,h,_⟩ => ⟨x,h⟩⟩
    · eff_intro n y hy
      obtain ⟨x,hx,rfl⟩ := hy
      eff_have := alg eff_snd n x hx
      · eff
      eff
  · intro y
    obtain ⟨x,rfl⟩ := surj y
    obtain ⟨n,hn⟩ := cover x
    exact ⟨n,x,hn,rfl⟩

/-- Any enumeration yields one with a canonical index function (on a
possibly larger type, to allow for repetition). -/
theorem can_enum_cover :
    Can (ALL (α : Type u) [ERep α], enumerate α ⟶ₑ
      SOME (β : Type u) [ERep β] (f : β → α),
        ensureE (Function.Surjective f) (enumerate β ∧ₑ indexable β ∧ₑ getE f)) := by
  eff_intro α _ en
  eff_obtain r cover (alg) := en

  let β := {p : ℕ × α // r p.1 p.2}
  eff_have dec : ALL b : β, getE b.val.1 ⟶ₑ getE b
  · eff_intro b _
    eff_change getE b.val.1 ∧ₑ getE b.val.2
    eff_split
    · eff
    eff_apply alg eff_snd b.val.1 b.val.2 b.property
    eff
  eff_use β
  eff_use inferInstance
  eff_use fun b => b.val.2
  eff_split
  · eff_split
    · eff_use fun n b => b.val.1 = n
      eff_split
      · eff_split
        · eff_intro n
          eff_via ∃ x, r n x
          · eff
          · exact propext ⟨fun ⟨x,h⟩ => ⟨⟨(n,x),h⟩, rfl⟩, fun ⟨b,h⟩ =>
              ⟨b.val.2, h ▸ b.property⟩⟩
        · eff_intro n b hb
          eff_apply dec b
          rw [hb]
          eff
      · exact fun _ => ⟨_,rfl⟩
    eff_split
    · eff_use fun b => b.val.1
      eff_split
      · eff
      eff_apply dec
    eff
  · intro x
    obtain ⟨n,h⟩ := cover x
    exact ⟨⟨(n,x),h⟩, rfl⟩

theorem can_enum_sigma_index :
    Can (ALL (α : Type u) (β : α → Type v) [ERep α] [∀ x, ERep (β x)],
      indexable α ⟶ₑ enumerate α ⟶ₑ (INPUT x, enumerate (β x)) ⟶ₑ
      enumerate (Sigma β)) := by
  eff_intro α β _ _ ix en eb
  eff_obtain r cover (alg) := can_choose_spec α (fun x => ℕ → β x → Prop)
      (fun _ r => ∀ y, ∃ n, r n y)
      (fun x r => getE (fun n => ∃ y, r n y) ∧ₑ
        (INPUT n, ALL (y : β x) (_ : r n y), getE y))
  · eff
  · eff_apply eb
  eff_obtain i (key) := ix
  eff_apply can_enumerate (Sigma β)
    (fun n z => i z.1 = n.unpair.1 ∧ r z.1 n.unpair.2 z.2)
  · intro z
    obtain ⟨k,hk⟩ := cover z.1 z.2
    exact ⟨Nat.pair (i z.1) k, by simpa⟩
  · eff_intro n
    eff_semi_via ∃ x, i x = n.unpair.1 ∧ ∃ y, r x n.unpair.2 y
    · eff_apply can_semi_exists
      · eff
      eff_intro x
      eff_apply can_semi_of_decide
      eff
    · exact ⟨fun ⟨x,h,y,hy⟩ => ⟨⟨x,y⟩,h,hy⟩, fun ⟨z,h,hy⟩ => ⟨z.1,h,z.2,hy⟩⟩

  · eff_intro n z hz
    eff_have := key eff_snd z.1
    · rw [hz.1]
      eff
    eff_split
    · eff
    eff_apply alg z.1 eff_snd n.unpair.2 z.2 hz.2 <;> eff

@[effect] theorem can_enum_sigma :
    Can (ALL (α : Type u) (β : α → Type v) [ERep α] [∀ x, ERep (β x)],
      enumerate α ⟶ₑ (INPUT x, enumerate (β x)) ⟶ₑ
      enumerate (Sigma β)) := by
  eff_intro α β _ _ _ _
  eff_obtain γ _ f hf := can_enum_cover α
  · eff
  eff_apply can_enum_surj ((x : γ) × β (f x)) (Sigma β)
    (fun z => ⟨f z.1,z.2⟩)
  · rintro ⟨x,y⟩
    obtain ⟨x,rfl⟩ := hf x
    exact ⟨⟨x,y⟩,rfl⟩
  · eff_apply can_enum_sigma_index <;> eff
  eff

@[effect] theorem can_enum_nat : Can (enumerate ℕ) := by
  eff_use fun n x => x = n
  eff_split
  · eff_split
    · eff_intro _
      eff_true
      exact ⟨_,rfl⟩
    · eff_intro n x h
      rw [h]
      eff
  · exact fun x => ⟨x,rfl⟩

theorem can_enum_list_literal :
    Can (ALL (α : Type u) [ERep α] (l : List α) (_ : ∀ x, x ∈ l),
      getE l ⟶ₑ enumerate α) := by
  eff_intro α _ l hl _
  eff_use fun n x => ∃ h : n < l.length, l[n] = x
  eff_split
  · eff_split
    · eff_intro n
      eff_via n < l.length
      · eff
      · exact propext ⟨fun h => ⟨_,h,rfl⟩, fun ⟨_,h,_⟩ => h⟩
    · eff_intro n x h
      obtain ⟨_,rfl⟩ := h
      eff
  · exact fun x => List.getElem_of_mem (hl x)

@[effect low] theorem can_enum_of_list :
    Can (ALL (α : Type u) [ERep α], listAll α ⟶ₑ enumerate α) := by
  eff_intro α _ ls
  eff_obtain l hl := ls
  eff_apply can_enum_list_literal α l hl
  eff

@[effect] theorem can_enum_prod :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      enumerate α ⟶ₑ enumerate β ⟶ₑ enumerate (α × β)) := by
  eff_intro α β _ _ _ _

  eff_apply can_enum_surj (Sigma (fun _ : α => β)) (α × β) (fun z => (z.1,z.2))
  · exact fun p => ⟨⟨p.1,p.2⟩,rfl⟩
  · eff
  eff

end OAI.NumberTheory.Transcendence.Effective
