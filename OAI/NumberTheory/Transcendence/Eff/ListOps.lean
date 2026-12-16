module

public import OAI.NumberTheory.Transcendence.Eff.DataOps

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
