module

public import OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Validity
public import Mathlib.Computability.Partrec
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.SearchCriterion
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.Formulas
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.Dictionary
import OAI.NumberTheory.EffectiveVojta.ManySortedModel.SaturatedCompactness
import OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Computability
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

section
-- merged from OAI.NumberTheory.EffectiveVojta.ManySortedModel.SolutionSearch

/-!
# Uniform search through outputs and certification stages

For fixed first-order theory, query and clock, `Config.step` decodes a
candidate and a stage and applies `HerbrandSearch.check`. `Config.solve`
returns the candidate at the first successful step.
-/

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

open HerbrandSearch Encodable

structure Config where
  clock : Clock
  theory : Fm
  query : Fm

namespace Config

variable {I O : Type} [Primcodable I] [Primcodable O]

/-- One step of the search. Decode a pair (possible output, stage) and run the
validity test for the input/output pair with that stage. -/
def step (cfg : Config) (i : I) (n : ℕ) : Option O :=
  (decode n).bind fun p : O × ℕ =>
    cond (check cfg.clock cfg.theory cfg.query (encode i, encode p.1) p.2) (some p.1) none

/-- Run steps 0, 1, 2, ... until one succeeds; return the output of that step. -/
def solve (cfg : Config) : I →. O :=
  fun i => Nat.rfindOpt (cfg.step i)

end Config
end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end

end

section
-- merged from OAI.NumberTheory.EffectiveVojta.ManySortedModel.SearchConfiguration

/-!
# First-order theory and query for a search request

`Request.cfg` combines the theory recorded in the event with a query excluding
failure of the proposed output. Its parameters represent the input and output
codes as numerals.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

open HerbrandSearch Shallow Encodable

universe u

variable {C : Type u} {I O : Type} [Primcodable I] [Primcodable O]
  [Nonempty I] [Nonempty O] [Named I] [Named O]

namespace Configure

section Clock
variable (C)

def z : T (C := C) [] .nat := .fn .nat (tag% "zero") (fun _ => (0 : ℕ))

def tick : T (C := C) [.nat] .nat :=
  .app (.fn (.nat ⟶ₛ .nat) (tag% "succ") (fun _ => Nat.succ)) (.var .zero)

def clock : Clock := ⟨(z C).raw, (tick C).raw⟩

end Clock

def trail (k : Label C → Label C) : Trace C :=
  .pair ((z C).trail k) ((tick C).trail k)

def dec (X : Type) [Primcodable X] [Nonempty X] [Named X]
    {Γ : List (Fam C)} : T Γ (.nat ⟶ₛ .quote X) :=
  .fn (.nat ⟶ₛ .quote X) (tag% "decodeD") (fun _ => decodeD X)

def query (Bad : C → I → O → Prop) : F (C := C) [.nat, .nat] :=
  let f := T.fn (.quote I ⟶ₛ .quote O ⟶ₛ .prop) (tag% "Shadow.Bad") Bad
  let x := (dec I).app (.var .zero)
  let y := (dec O).app (.var (.succ .zero))
  .neg (.truth ((f.app x).app y))

end Configure

variable {P : I → Prop} {Bad : C → I → O → Prop}

/-- Extract finite syntax to feed the search. -/
def Request.cfg (r : Request P Bad) : Config where
  clock := Configure.clock C
  theory := r.evt.fm
  query := (Configure.query Bad).raw

def Request.trail (r : Request P Bad) (k : Label C → Label C) : Trace C :=
  .pair (r.evt.trail k) (.pair (Configure.trail k) ((Configure.query Bad).trail k))

variable {k : Label C → Label C} {M : ManySortedModel C} {w : World}

namespace Configure

theorem clock_spec (g : Worldward k M w) (h : trail k = trail id) (n : ℕ) :
    g.enc .nat (M.raw n) = w.un (Fam.nat (C := C)).key ((clock C).num w n) := by
  obtain ⟨h₁, h₂⟩ := Trace.pair.inj h
  induction n with
  | zero =>
    rw [Clock.num]
    exact (z C).correct g h₁ (.nil _)
  | succ n ih =>
    rw [Clock.num]
    exact (tick C).correct g h₂ ((Match.nil _).cons ih)

theorem query_spec (g : Worldward k M w) (hc : trail k = trail id)
    (hq : (query Bad).trail k = (query Bad).trail id) (i : I) (o : O) :
    (¬M.test Bad i o) ↔ (query Bad).raw.eval w
      [(clock C).num w (encode i), (clock C).num w (encode o)] := by
  rw [test, quote_eq, quote_eq]
  exact (query Bad).correct g hq
    (((Match.nil _).cons (clock_spec g hc _)).cons (clock_spec g hc _))

end Configure

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end

end

/-!
# Partial recursiveness, termination and soundness of search

If no answer were certifiable for a promised input, compactness would give a
saturated model in which every candidate in the directed family fails.
Soundness follows by realizing the standard models using the dictionary.
-/

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

open HerbrandSearch Filter Encodable

universe u

variable {I O : Type} [Primcodable I] [Primcodable O]

namespace Config
variable (cfg : Config)

public theorem solve_partrec : Partrec (cfg.solve : I →. O) := by
  apply Partrec.rfindOpt
  apply Computable.bind_decode_iff.mpr
  exact (Computable.cond
    ((computable_check ..).comp
      (.pair (.comp .encode .fst) (.comp .encode (.comp .fst .snd)))
      (.comp .snd .snd))
    (.comp .option_some (.comp .fst .snd))
    (.const none)).to₂

def Certified (i : I) (o : O) : Prop :=
  Valid cfg.clock cfg.theory cfg.query (encode i, encode o)

theorem halts_of_certified (i : I) (o : O) (h : cfg.Certified i o) :
    (cfg.solve (O := O) i).Dom := by
  obtain ⟨n, hn⟩ := (exists_check ..).mpr h
  refine Nat.rfindOpt_dom.mpr ⟨encode (o, n), o, ?_⟩
  simp [step, encodek, hn]

theorem certified_of_mem (i : I) (o : O) (h : o ∈ cfg.solve i) :
    cfg.Certified i o := by
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec h
  obtain ⟨⟨o', m⟩, _, hm⟩ := Option.mem_bind_iff.mp hn
  cases he : check cfg.clock cfg.theory cfg.query (encode i, encode o') m with
  | false => simp [he] at hm
  | true =>
    simp [he] at hm
    subst o'
    exact (exists_check ..).mp ⟨m, he⟩

end Config

namespace Request

variable {C : Type u} [Nonempty I] [Nonempty O] [Named I] [Named O]
  {P : I → Prop} {Bad : C → I → O → Prop}
  (r : Request P Bad)

theorem bad_iff (w : World) (i : I) (o : O) :
    (reduct C w).test Bad i o ↔
      ¬r.cfg.query.eval w [r.cfg.clock.num w (encode i), r.cfg.clock.num w (encode o)] :=
  not_not.symm.trans (not_congr (Configure.query_spec (worldwardRefl C w) rfl rfl i o))

theorem some_certified (i : I) (hi : P i) : ∃ o : O, r.cfg.Certified i o := by
  classical
  obtain ⟨E, hc, hd⟩ := r.ready i hi
  refine not_forall_not.mp fun hn => ?_
  let S := {w // (reduct C w).Saturated ∧ r.cfg.theory.eval w []}
  let bad (o : O) : Set S := {w | (reduct C w.val).test Bad i o}

  -- Each test has a countermodel. We can make it saturated.
  have hb (o : O) : (bad o).Nonempty := by
    obtain ⟨w, hw⟩ := not_forall.mp (hn o)
    obtain ⟨hw, ht⟩ := Classical.not_imp.mp hw
    obtain ⟨v, hs, h, hq⟩ := compact C fun _ => w
    refine ⟨⟨v, hs, h _ (.of_forall fun _ => hw)⟩, ?_⟩
    exact (r.bad_iff v i o).mpr (hq _ _ _ _ (.of_forall fun _ => ht))

  -- A proper countably generated filter requiring all the candidate tests bad.
  have : Nonempty S := ⟨(hb (Classical.arbitrary O)).choose⟩
  have hu (w : S) : r.U (reduct C w.val) := r.evt.good _ w.property.1 w.property.2
  let F := ⨅ a : E, principal (bad a.val)
  have : F.NeBot := by
    refine iInf_neBot_of_directed ?_ fun _ => principal_neBot_iff.mpr (hb _)
    intro a b
    obtain ⟨t, ht, h⟩ := hd a a.property b b.property
    exact ⟨⟨t, ht⟩,
      principal_mono.mpr (fun w hw => (h _ (hu w) hw).1),
      principal_mono.mpr (fun w hw => (h _ (hu w) hw).2)⟩

  -- Converging sequence; pass to the "limit model".
  obtain ⟨s, hs⟩ := exists_seq_tendsto F
  obtain ⟨v, hsat, h, hq⟩ := compact C fun n => (s n).val
  have hφ := h _ (.of_forall fun n => (s n).property.2)
  apply hc _ (r.evt.good v hsat hφ)
  intro o ho
  have freq : ∀ᶠ w in F, w ∈ bad o :=
    le_principal_iff.mp (show F ≤ principal (bad o) from iInf_le _ (⟨o, ho⟩ : E))
  exact (r.bad_iff v i o).mpr (hq _ _ _ _ ((hs.eventually freq).mono
    (fun n => (r.bad_iff (s n).val i o).mp)))

public theorem halts (i : I) (hi : P i) : (r.cfg.solve (O := O) i).Dom := by
  obtain ⟨o, ho⟩ := r.some_certified i hi
  exact r.cfg.halts_of_certified i o ho

public theorem sound (check : Traceable r.trail) (i : I) (o : O)
    (h : o ∈ r.cfg.solve i) (c : C) : ¬Bad c i o := by
  obtain ⟨dict, hd⟩ := check
  obtain ⟨he, hd⟩ := Trace.pair.inj hd
  obtain ⟨hc, hq⟩ := Trace.pair.inj hd
  obtain ⟨w, ⟨g⟩⟩ := worldward_std dict c
  have cert := r.cfg.certified_of_mem i o h
  have t := (Configure.query_spec g hc hq i o).mpr
    (cert w (r.evt.valid _ he c w g))
  rw [test, quote_std, quote_std] at t
  exact t

end Request
end OAI.NumberTheory.EffectiveVojta.ManySortedModel
