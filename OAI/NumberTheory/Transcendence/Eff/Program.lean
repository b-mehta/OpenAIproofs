module

public import Mathlib.Computability.PartrecCode

section
-- merged from OAI.NumberTheory.Transcendence.Eff.Core

/-!
# Effectiveness via lazy realizability

Logic for working with algorithms: partial recursive functions on naturals,
on arbitrary (promised) domains and up to possibly many-valued specifications.
Supports higher-order functions, dependent types, quotients, data that have many
codes, etc. No choice of low-level encoding has to propagate beyond a
corresponding I/O lemma.

## Reading statements

* `ETask` is an algorithmic task; `Can A` means solvable.
* `A ⟶ₑ B`: reduce B to A, i.e. compute B given A. `A ∧ₑ B`: do both.
* `ALL x, A x`: single solution that works for all x. Does NOT give the
  algorithm a code for x! `SOME x, A x`: solve the task for some x.
* `getE x`: produce x, relative to a representation (`ERep`, typically
  inferred). `INPUT x, A x` is `ALL x, getE x ⟶ₑ A x`.
* `FIND x, p x`: produce some x satisfying p.
* `Eff x` is `Can (getE x)`, computability. For functions: computes outputs
  from inputs (uniformly). You can use proofs as inputs (domain promises),
  Prop as output (DECIDES a predicate; for r.e., use `semi`), even return
  an `ETask` (in which case read 'produce' as 'solve').

E.g., `Eff (fun (x : ℕ) (_ : Good x) => FIND y : ℕ, Spec x y)` means existence of
a partial recursive function on ℕ which on each good x returns some satisfactory y.

As usual with computability statements, take care which parameters the algorithm
must be uniform in; e.g., `∀ x : ℕ, Eff (f x)` for `f : ℕ → ℕ` is vacuous;
use `Eff f` or `Can (INPUT x, getE (f x))`.

## Semantics

A task specifies a success criterion on a *computation*, a `Part ℕ`. In
particular solving a task needn't involve halting, unless the specification
calls for it. Application inputs are provided as program numbers (to allow
laziness, dovetailing etc.; it is not required that the algorithm preserve
extensional equality).

`ALL`, `SOME` and `INPUT` support either unparenthesized arguments (possibly with
a common type), or parenthesized arguments and instance binders.
Like ∃ binder syntax, the type in a binder group is *duplicated*: avoid capture
(e.g. don't write `(x y : T x)`).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective
open Nat.Partrec (Code)
universe u v
variable {α : Sort u}

/-! ### Operational semantics -/

def ueval (i n : ℕ) : Part ℕ :=
  (Denumerable.ofNat Code i).eval n

theorem ueval_spec (i n : ℕ) :
    ueval i n = (Denumerable.ofNat Code i).eval n := by exact rfl

/-- Argument passed to a procedure. The redundant field `out` is for defeqs. -/
structure EArg where
  num : ℕ
  out : Part ℕ
  spec : ueval num 0 = out

/-- Call a procedure with an argument. -/
def callE (f : Part ℕ) (x : ℕ) : Part ℕ := f.bind fun i => ueval i x

theorem callE_spec (f : Part ℕ) (x : ℕ) :
    callE f x = f.bind (fun i => ueval i x) := by exact rfl

/-! ### Tasks -/

structure ETask where
  criterion : Part ℕ → Prop

@[expose] section

def Solves (A : ETask) (r : Part ℕ) : Prop := A.criterion r

/-- Existence of a solution. Note every individual result (including divergence)
can be implemented by a program. -/
def Can (A : ETask) : Prop := ∃ r, Solves A r

/-- Produce x. -/
class ERep (α : Sort u) where
  task : α → ETask

def getE [ERep α] (x : α) : ETask := ERep.task x

def Eff [ERep α] (x : α) : Prop := Can (getE x)

def eArrow (A B : ETask) : ETask :=
  ⟨fun f => ∀ x : EArg, Solves A x.out → Solves B (callE f x.num)⟩

scoped infixr:25 " ⟶ₑ " => eArrow

def eBoth (A B : ETask) : ETask :=
  ⟨fun f => Solves A (callE f 0) ∧ Solves B (callE f 1)⟩

scoped infixr:35 " ∧ₑ " => eBoth

def eAll (tasks : α → ETask) : ETask :=
  ⟨fun r => ∀ x, Solves (tasks x) r⟩

def eSome (tasks : α → ETask) : ETask :=
  ⟨fun r => ∃ x, Solves (tasks x) r⟩

def eInput [ERep α] (tasks : α → ETask) : ETask :=
  eAll fun x => getE x ⟶ₑ tasks x

/-- Require `p` to hold and do `A`. -/
def ensureE (p : Prop) (A : ETask) : ETask :=
  ⟨fun r => p ∧ Solves A r⟩

def eFind [ERep α] (p : α → Prop) : ETask :=
  eSome fun x => ensureE (p x) (getE x)

/-- Semidecision problem: halt iff p. -/
def semi (p : Prop) : ETask :=
  ⟨fun r => r.Dom ↔ p⟩

/-- No requirements. -/
def idleE : ETask := ⟨fun _ => True⟩

instance repProof (p : Prop) : ERep p := ⟨fun _ => idleE⟩

instance repNat : ERep ℕ :=
  ⟨fun n => ⟨fun r => r = Part.some n⟩⟩

/-- Decision problem: return 1 if true, 0 if false. -/
instance repProp : ERep Prop :=
  ⟨fun p => @ite ETask p (Classical.propDecidable _) (getE (1 : ℕ)) (getE (0 : ℕ))⟩

instance repTask : ERep ETask := ⟨fun A => A⟩

instance repFun {β : α → Type v} [ERep α] [∀ x, ERep (β x)] :
    ERep ((x : α) → β x) :=
  ⟨fun f => eInput fun x => getE (f x)⟩

end

open Lean

syntax ebPlain := "(" binderIdent+ " : " term ")"
syntax ebInst := "[" (atomic(ident " : "))? term "]"
syntax ebBracketed := ebPlain <|> ebInst
syntax ebMany := ebBracketed+
syntax ebOne := binderIdent+ (" : " term)?
syntax ebinders := ebOne <|> ebMany

meta def expandEBinders (combinator : Name) (bs : Syntax) (body : Syntax) : MacroM Syntax := do
  let op := mkCIdentFrom (← getRef) combinator
  if bs[0].getKind == ``ebOne then
    let b := bs[0]
    expandExplicitBindersAux op b[0].getArgs (if b[1].isNone then none else some b[1][1]) body
  else
    bs[0][0].getArgs.foldrM (fun b tail => do
      if b[0].getKind == ``ebInst then
        if b[0][1].isNone then
          return (← `($op (fun [$(⟨b[0][2]⟩)] => $(⟨tail⟩)))).raw
        else
          return (← `($op (fun [$(⟨b[0][1][0]⟩) : $(⟨b[0][2]⟩)] => $(⟨tail⟩)))).raw
      else
        expandExplicitBindersAux op b[0][1].getArgs (some b[0][3]) tail)
      body

scoped macro "ALL " bs:ebinders ", " A:term : term => do
  return ⟨← expandEBinders ``eAll bs A⟩

scoped macro "SOME " bs:ebinders ", " A:term : term => do
  return ⟨← expandEBinders ``eSome bs A⟩

scoped macro "INPUT " bs:ebinders ", " A:term : term => do
  return ⟨← expandEBinders ``eInput bs A⟩

scoped macro "FIND " x:ident ", " p:term : term =>
  `(eFind fun $x:ident => $p)

scoped macro "FIND " x:ident " : " ty:term ", " p:term : term =>
  `(eFind fun $x:ident : $ty => $p)

end OAI.NumberTheory.Transcendence.Effective
end
end

end

/-!
# Program synthesis kernel

A small set of rules for the eff tactics.

A judgment `Runs s e A` says program e solves task A at environment s.
Usually e is a metavariable in a smaller context (for uniformity).

Internally we use unwrapped proofs, i.e. `Solves A (e.run s)`. Unwrapped
proofs for functions can be applied by simple argument application (without
repeating the task), thanks to definitional equalities for the operational
semantics.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open Nat.Partrec (Code)
open Encodable

universe u v

/-! ### Computability preliminaries -/

variable {α : Type u} [Primcodable α]

theorem partrec_ueval : Partrec₂ ueval := by
  have he : ueval = (fun i => (Denumerable.ofNat Code i).eval) :=
    funext fun i => funext (ueval_spec i)
  rw [he]
  exact Code.eval_part.comp ((Computable.ofNat Code).comp .fst) .snd

theorem partrec_callE {f : α → Part ℕ} {g : α → ℕ} (hf : Partrec f) (hg : Computable g) :
    Partrec (fun x => callE (f x) (g x)) :=
  (hf.bind (partrec_ueval.comp .snd (hg.comp .fst)).to₂).of_eq fun x =>
    (callE_spec (f x) (g x)).symm

theorem callE_some (i n : ℕ) : callE (Part.some i) n = ueval i n := by simp [callE_spec]

theorem ueval_encode (c : Code) (n : ℕ) : ueval (encode c) n = c.eval n := by simp [ueval_spec]


theorem exists_ueval {f : α → Part ℕ} (hf : Partrec f) :
    ∃ c : Code, ∀ x, c.eval (encode x) = f x := by
  obtain ⟨c,hc⟩ := Code.exists_code.mp hf
  exact ⟨c, fun x => by simp [hc, Part.map_id']⟩

/-- S-m-n. -/
theorem closure_exists {f : α → ℕ → Part ℕ} (hf : Partrec₂ f) :
    ∃ g : α → ℕ, Computable g ∧ ∀ x n, ueval (g x) n = f x n := by
  obtain ⟨c,hc⟩ := exists_ueval hf
  refine ⟨fun x => encode (c.curry (encode x)),
    Computable.encode.comp
      (Code.primrec₂_curry.to_comp.comp (.const c) .encode),
    fun x n => ?_⟩
  rw [ueval_encode, Code.eval_curry]
  exact hc (x,n)

def closureCode {f : α → ℕ → Part ℕ} (hf : Partrec₂ f) : α → ℕ :=
  (closure_exists hf).choose

theorem computable_closureCode {f : α → ℕ → Part ℕ} (hf : Partrec₂ f) :
    Computable (closureCode hf) :=
  (closure_exists hf).choose_spec.1

theorem closureCode_spec {f : α → ℕ → Part ℕ} (hf : Partrec₂ f) (x : α) (n : ℕ) :
    ueval (closureCode hf x) n = f x n :=
  (closure_exists hf).choose_spec.2 x n

theorem partrec_switch {z : α → ℕ} (hz : Computable z)
    {f g : α → Part ℕ} (hf : Partrec f) (hg : Partrec g) :
    Partrec (fun x => if z x = 0 then f x else g x) := by
  obtain ⟨c,hc⟩ := exists_ueval hf
  obtain ⟨d,hd⟩ := exists_ueval hg
  have h : Computable (fun x => (Nat.casesOn (z x) c (fun _ => d) : Code)) :=
    Computable.nat_casesOn hz (.const c) (.to₂ (.const d))
  refine (Code.eval_part.comp h .encode).of_eq ?_
  intro x
  cases z x <;> simp [hc, hd]

/-! ### Programs -/

def EToken : Type := ℕ

def EToken.number (t : EToken) : ℕ := t

abbrev EEnv := List ℕ

@[expose] def envNil : EEnv := []

@[expose] def envMore (s : EEnv) (t : EToken) : EEnv := t.number :: s

structure EProg where
  fn : EEnv → Part ℕ
  effective : Partrec fn

namespace EProg

@[expose] def run (e : EProg) (s : EEnv) : Part ℕ := e.fn s

theorem partrec (e : EProg) : Partrec e.run := e.effective

def delay (e : EProg) : EEnv → ℕ :=
  closureCode (e.partrec.comp (Computable.fst (β := ℕ))).to₂

theorem computable_delay (e : EProg) : Computable e.delay := computable_closureCode _

theorem delay_spec (e : EProg) (s : EEnv) : ueval (e.delay s) 0 = e.run s :=
  closureCode_spec (e.partrec.comp (Computable.fst (β := ℕ))).to₂ s 0

@[expose] def arg (e : EProg) (s : EEnv) : EArg :=
  ⟨e.delay s, e.run s, e.delay_spec s⟩

@[expose] def app (e f : EProg) : EProg :=
  ⟨fun s => callE (e.run s) (f.arg s).num,
   partrec_callE e.partrec f.computable_delay⟩

@[expose] def lift (e : EProg) : EProg :=
  ⟨fun s => e.run s.tail, e.partrec.comp Primrec.list_tail.to_comp⟩

def constNat (n : ℕ) : EProg := ⟨fun _ => Part.some n, Computable.const n⟩

theorem run_constNat (n : ℕ) (s : EEnv) : (constNat n).run s = Part.some n := by exact rfl

def dummy : EProg := constNat 0

def here : EProg :=
  ⟨fun s => ueval (s.head?.getD 0) 0, partrec_ueval.comp
    (Computable.option_getD Primrec.list_head?.to_comp (.const 0)) (.const 0)⟩

def lam (e : EProg) : EProg :=
  let h := (e.partrec.comp (Computable.list_cons.comp .snd .fst)).to₂
  ⟨fun s => Part.some (closureCode h s), computable_closureCode h⟩

theorem call_lam (e : EProg) (s : EEnv) (n : ℕ) :
    callE (e.lam.run s) n = e.run (n :: s) := by
  simp [lam, run, callE_some, closureCode_spec]

@[expose] def first (e : EProg) : EProg :=
  ⟨fun s => callE (e.run s) 0, partrec_callE e.partrec (.const 0)⟩

@[expose] def second (e : EProg) : EProg :=
  ⟨fun s => callE (e.run s) 1, partrec_callE e.partrec (.const 1)⟩


def pair (e f : EProg) : EProg :=
  let h := (partrec_switch .snd (e.partrec.comp .fst) (f.partrec.comp .fst)).to₂
  ⟨fun s => Part.some (closureCode h s), computable_closureCode h⟩

theorem call_pair (e f : EProg) (s : EEnv) (n : ℕ) :
    callE ((pair e f).run s) n = if n = 0 then e.run s else f.run s := by
  simp [pair, run, callE_some, closureCode_spec]

/-- Choose `f` on true (1), `g` on false (0). -/
def branch (e f g : EProg) : EProg :=
  ⟨fun s => (e.run s).bind fun n => if n = 0 then g.run s else f.run s,
   e.partrec.bind (partrec_switch .snd (g.partrec.comp .fst) (f.partrec.comp .fst)).to₂⟩

end EProg

/-! ### Rules -/

open EProg

def Runs (s : EEnv) (e : EProg) (A : ETask) : Prop := Solves A (e.run s)

theorem Runs.unwrap {s} {e} {A} (h : Runs s e A) : Solves A (EProg.run e s) := h

theorem Runs.wrap {s} {e} {A} (h : Solves A (EProg.run e s)) : Runs s e A := h

theorem Runs.can {s} {e} {A} (h : Runs s e A) : Can A := ⟨_, h.unwrap⟩

def Can.prog {A} (h : Can A) : EProg :=
  ⟨fun _ => Classical.choose h, Partrec.const' _⟩

theorem Can.solves {A} (h : Can A) (s : EEnv) :
    Solves A (h.prog.run s) := Classical.choose_spec h

theorem solveArrow (s : EEnv) (e : EProg) (A B : ETask)
    (h : ∀ t, Runs (envMore s t) here A → Solves B (e.run (envMore s t))) :
    Solves (A ⟶ₑ B) (e.lam.run s) := by
  intro x hx
  rw [call_lam]
  apply h x.num
  change Solves A (ueval x.num 0)
  exact x.spec.symm ▸ hx


theorem solveBoth (s : EEnv) (e f : EProg) (A B : ETask)
    (he : Solves A (e.run s)) (hf : Solves B (f.run s)) :
    Solves (A ∧ₑ B) ((pair e f).run s) :=
  ⟨by simpa [call_pair], by simpa [call_pair]⟩

theorem solveNum (s : EEnv) (n : ℕ) :
    Solves (getE n) ((constNat n).run s) := run_constNat ..

theorem getE_true {p : Prop} (hp : p) : getE p = getE (1 : ℕ) := by
  classical
  change (if p then getE (1 : ℕ) else getE (0 : ℕ)) = _
  simp [hp]

theorem getE_false {p : Prop} (hp : ¬ p) : getE p = getE (0 : ℕ) := by
  classical
  change (if p then getE (1 : ℕ) else getE (0 : ℕ)) = _
  simp [hp]

theorem solveCases (s : EEnv) (e f g : EProg) (p : Prop) (A : ETask)
    (test : Solves (getE p) (e.run s))
    (pos : p → Solves A (f.run s)) (neg : ¬ p → Solves A (g.run s)) :
    Solves A ((branch e f g).run s) := by
  change Solves A ((e.run s).bind fun n => if n = 0 then g.run s else f.run s)
  by_cases hp : p
  · rw [getE_true hp] at test
    rw [show e.run s = Part.some 1 from test]
    simpa using pos hp
  · rw [getE_false hp] at test
    rw [show e.run s = Part.some 0 from test]
    simpa using neg hp

/-! ### Recursion -/

/-- Self-reference with a parameter: for some code `c`, `c x` runs `f x` with
an argument evaluating to `c x`. -/
theorem withSelf {f : ℕ → ℕ → Part ℕ} (hf : Partrec₂ f) :
    ∃ c : ℕ, ∀ x, ∃ d, ueval d 0 = ueval c x ∧ ueval c x = f x d := by
  have h : Partrec₂ (fun p : Code × ℕ => fun _ : ℕ => p.1.eval p.2) :=
    (Code.eval_part.comp (Computable.fst.comp .fst) (Computable.snd.comp .fst)).to₂
  obtain ⟨d, hd, hd'⟩ := closure_exists h
  have h' : Partrec₂ (fun (c : Code) x => f x (d (c,x))) :=
    (hf.comp .snd hd).to₂
  obtain ⟨c, hc⟩ := Code.fixed_point₂ h'
  refine ⟨encode c, fun x => ⟨d (c,x), ?_⟩⟩
  rw [hd', ueval_encode]
  exact ⟨rfl, congrFun hc x⟩


/-! ### I/O -/

/-- An argument evaluating to n, chosen computably. -/
def natArg (n : ℕ) : EArg :=
  ⟨closureCode (Computable.fst (α := ℕ) (β := ℕ)).partrec.to₂ n,
   Part.some n,
   closureCode_spec _ n 0⟩

theorem computable_natArg : Computable (fun n => (natArg n).num) :=
  computable_closureCode (Computable.fst (α := ℕ) (β := ℕ)).partrec.to₂

theorem natArg_out (n : ℕ) : (natArg n).out = Part.some n := by exact rfl

/-- Feed a natural to a procedure. -/
def feedNat (f : Part ℕ) (n : ℕ) : Part ℕ := callE f (natArg n).num

theorem partrec_feedNat {f : α → Part ℕ} (hf : Partrec f)
    {g : α → ℕ} (hg : Computable g) :
    Partrec (fun x => feedNat (f x) (g x)) :=
  partrec_callE hf (computable_natArg.comp hg)

theorem solves_feedNat {r : Part ℕ} {n : ℕ} {A : ETask}
    (h : Solves (getE n ⟶ₑ A) r) : Solves A (feedNat r n) :=
  h (natArg n) (natArg_out n)

/-- Output a procedure implementing f (at parameter x) on a Nat input. -/
theorem closeNat {f : α → ℕ → Part ℕ} (hf : Partrec₂ f) :
    ∃ c : α → Part ℕ, Partrec c ∧
      ∀ x n (A : ETask), Solves A (f x n) → Solves (getE n ⟶ₑ A) (c x) := by
  have h : Partrec₂ (fun x i => (ueval i 0).bind (f x)) :=
    ((partrec_ueval.comp .snd (.const 0)).bind
      (hf.comp (Computable.fst.comp .fst) .snd).to₂).to₂
  obtain ⟨g, hg, he⟩ := closure_exists h
  refine ⟨fun x => Part.some (g x), hg, ?_⟩
  intro x n A hx arg ha
  rw [callE_some, he, arg.spec, show arg.out = Part.some n from ha]
  simpa

theorem can_nat_iff {A : ℕ → ETask} :
    Can (INPUT n, A n) ↔ ∃ f : ℕ → Part ℕ, Partrec f ∧ ∀ n, Solves (A n) (f n) := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨feedNat r, partrec_feedNat (.const' r) .id, fun n => solves_feedNat (hr n)⟩
  · rintro ⟨f, hf, h⟩
    obtain ⟨c, _, hc⟩ := closeNat (hf.comp (Computable.snd (α := ℕ))).to₂
    exact ⟨c 0, fun n => hc 0 n _ (h n)⟩


theorem eff_nat_iff {f : ℕ → ℕ} : Eff f ↔ Computable f :=
  can_nat_iff.trans ⟨
    fun ⟨_, hg, h⟩ => hg.of_eq h,
    fun hf => ⟨_, hf, fun _ => rfl⟩
  ⟩

theorem eff_nat₂ {f : ℕ → ℕ → ℕ} (hf : Computable₂ f) : Eff f := by
  obtain ⟨c, hc, h⟩ := closeNat hf.partrec₂
  exact can_nat_iff.mpr ⟨c, hc, fun x y => h x y _ rfl⟩

/-- Thunk reification. -/
theorem can_thunk :
    Can (ALL A : ETask, A ⟶ₑ FIND n, Solves A (ueval n 0)) := by
  obtain ⟨c,hc⟩ := exists_ueval (Computable.id (α := ℕ)).partrec
  refine ⟨Part.some (encode c), ?_⟩
  intro A x hx
  rw [callE_some, ueval_encode]
  exact ⟨x.num, (x.spec.symm ▸ hx : Solves A (ueval x.num 0)), hc x.num⟩

end OAI.NumberTheory.Transcendence.Effective
