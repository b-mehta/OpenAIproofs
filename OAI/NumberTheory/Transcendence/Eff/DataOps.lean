module

public import OAI.NumberTheory.Transcendence.Eff.Basic
public meta import Lean.Meta.Tactic.Delta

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
