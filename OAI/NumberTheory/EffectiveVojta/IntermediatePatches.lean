module

public import OAI.NumberTheory.EffectiveVojta.PolynomialEncoding
public import Mathlib.Computability.Primrec.List
public import OAI.NumberTheory.EffectiveVojta.AffinePatchCover
public import OAI.NumberTheory.EffectiveVojta.Poly.PrimitiveRecursion

section
-- merged from OAI.NumberTheory.EffectiveVojta.Recipe.Composition

/-!
# Primitive recursive operations on coordinate recipes

`graph` constructs a recipe from graph equations. Local laws can be
expressed by polynomials and inequations using `literal` and `fraction`.
`union` combines alternatives. `comp n s r` applies `r` then `s`,
and `inv n m r` reverses the relation. When reversing a local law, add
patch equations if the law does not check the source coordinates.
-/

open Primrec

namespace OAI.NumberTheory.EffectiveVojta.Recipe

variable {F : Type} [Field F] {β : F} {xs ys zs : List F} {n m : ℕ}

private def block (n m : ℕ) : List Poly :=
  (List.range m).map fun i => Poly.X (n + i)

private theorem eval_block (hx : xs.length = n) (hy : ys.length = m) :
    (block n m).map (Poly.eval · β (xs ++ (ys ++ zs))) = ys := by
  subst n m
  apply List.ext_getElem (by simp [block])
  intro i _ hi
  simp [block, Poly.eval_X, List.getElem?_append, hi]

@[expose] public def union (l : List Recipe) : Recipe := l.flatten

public theorem mem_eval_union {l : List Recipe} :
    ys ∈ (union l).eval β xs ↔ ∃ r ∈ l, ys ∈ r.eval β xs := by
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨r, hr, hc⟩ := List.mem_flatten.mp hc
    exact ⟨r, hr, c, hc, h⟩
  · rintro ⟨r, hr, c, hc, h⟩
    exact ⟨c, List.mem_flatten.mpr ⟨r, hr, hc⟩, h⟩

public def graph (n m : ℕ) (E : List Poly) : Recipe := [(m, E, [], block n m)]

public theorem mem_eval_graph (h : xs.length = n) {E : List Poly} :
    ys ∈ (graph n m E).eval β xs ↔
      ys.length = m ∧ ∀ p ∈ E, p.eval β (xs ++ ys) = 0 := by
  have H {ws : List F} (hw : ws.length = m) :
      (block n m).map (Poly.eval · β (xs ++ ws)) = ws := by
    simpa using eval_block (β := β) (zs := []) h hw
  simp only [Recipe.eval, graph, Set.mem_ofPred_eq, List.mem_singleton, exists_eq_left,
    Clause.eval]
  constructor
  · rintro ⟨ws, hw, he, _, hys⟩
    rw [hys, H hw]
    exact ⟨hw, he⟩
  · rintro ⟨hy, he⟩
    exact ⟨ys, hy, he, by simp, (H hy).symm⟩

/-! Compiling clauses using blocks.

A body is a clause with no auxiliaries. We operate on it by applying it
to a prefix or suffix of the variables (`first` and `last`), and by wiring
outputs to variables (`wire`). -/

private abbrev Body := List Poly × List Poly × List Poly

namespace Body

private def Emits (b : Body) (β : F) (xs ys : List F) : Prop :=
  (∀ p ∈ b.1, p.eval β xs = 0) ∧
  (∀ p ∈ b.2.1, p.eval β xs ≠ 0) ∧
  ys = b.2.2.map (Poly.eval · β xs)

private theorem mem_clause {b : Body} :
    ys ∈ Clause.eval (m, b) β xs ↔ ∃ ws : List F, ws.length = m ∧ b.Emits β (xs ++ ws) ys :=
  Iff.rfl

private def arity (b : Body) : ℕ := b.2.2.length

private theorem Emits.length {b : Body} (h : b.Emits β xs ys) : ys.length = b.arity := by
  rw [h.2.2, List.length_map, arity]

private def first (n : ℕ) (b : Body) : Body :=
  (b.1.map (Poly.trunc · n), b.2.1.map (Poly.trunc · n), b.2.2.map (Poly.trunc · n))

private theorem emits_first {b : Body} (h : xs.length = n) :
    (first n b).Emits β (xs ++ ys) zs ↔ b.Emits β xs zs := by
  subst n
  simp [Emits, first, Function.comp_def, Poly.eval_trunc]

private def last (n : ℕ) (b : Body) : Body :=
  (b.1.map (Poly.offset · n), b.2.1.map (Poly.offset · n), b.2.2.map (Poly.offset · n))

private theorem emits_last {b : Body} (h : xs.length = n) :
    (last n b).Emits β (xs ++ ys) zs ↔ b.Emits β ys zs := by
  subst n
  simp [Emits, last, Function.comp_def, Poly.eval_offset]

private def wires (n : ℕ) (l : List Poly) : List Poly :=
  (List.range l.length).map fun i => (l.getD i []).add (Poly.Xneg (n + i))

private theorem wires_eq {l : List Poly} (hx : xs.length = n) (hy : ys.length = l.length) :
    (∀ p ∈ wires n l, p.eval β (xs ++ (ys ++ zs)) = 0) ↔
      ys = l.map (Poly.eval · β (xs ++ (ys ++ zs))) := by
  subst n
  simp only [wires, List.forall_mem_map, List.mem_range,
    Poly.eval_add, Poly.eval_Xneg, ← sub_eq_add_neg, sub_eq_zero]
  constructor
  · intro h
    apply List.ext_getElem (by simpa using hy)
    intro i hi _
    have hi' : i < l.length := hy ▸ hi
    simpa [hi, hi', List.getElem?_append] using (h i hi').symm
  · intro h i hi'
    have hi : i < ys.length := hy ▸ hi'
    have e := congrArg (fun l : List F => l[i]?.getD 0) h
    simpa [hi, hi', List.getElem?_append] using e.symm

/-- Check `a` with its outputs tied to variables starting at `n`,
then run `b`, all on the same variables. -/
private def wire (n : ℕ) (a b : Body) : Body :=
  (a.1 ++ (wires n a.2.2 ++ b.1), a.2.1 ++ b.2.1, b.2.2)

private theorem emits_wire {a b : Body} {ws : List F} (hx : xs.length = n)
    (hy : ys.length = a.arity) :
    (wire n a b).Emits β (xs ++ (ys ++ zs)) ws ↔
      a.Emits β (xs ++ (ys ++ zs)) ys ∧ b.Emits β (xs ++ (ys ++ zs)) ws := by
  simp only [wire, Emits, List.mem_append, or_imp, forall_and, wires_eq hx hy]
  tauto

end Body

omit [Field F] in
private theorem splitLen {P : List F → Prop} :
    (∃ ws : List F, ws.length = n + m ∧ P ws) ↔
      ∃ xs : List F, xs.length = n ∧ ∃ ys : List F, ys.length = m ∧ P (xs ++ ys) := by
  constructor
  · rintro ⟨ws, hw, h⟩
    exact ⟨ws.take n, by simp [hw], ws.drop n, by simp [hw], by simpa⟩
  · rintro ⟨xs, rfl, ys, rfl, h⟩
    exact ⟨xs ++ ys, List.length_append, h⟩

open Body

private def compC (n : ℕ) (c d : Clause) : Clause :=
  -- variables: input, d aux, d outputs, c aux
  let k := n + d.1
  (d.1 + (arity d.2 + c.1), wire k (first k d.2) (last k c.2))

-- Avoid expanding the Primcodable encoding in unification
attribute [local irreducible] Primrec

private theorem mem_eval_compC (hx : xs.length = n) {c d : Clause} :
    zs ∈ (compC n c d).eval β xs ↔ ∃ ys ∈ d.eval β xs, zs ∈ c.eval β ys := by
  rcases c with ⟨i, a⟩
  rcases d with ⟨j, b⟩
  have H {vs ys ws : List F} (hv : vs.length = j) (hy : ys.length = arity b) :
      (wire (n+j) (first (n+j) b) (last (n+j) a)).Emits β (xs ++ (vs ++ (ys ++ ws))) zs ↔
        Emits b β (xs ++ vs) ys ∧ Emits a β (ys ++ ws) zs := by
    have h : (xs ++ vs).length = n+j := by simp [hx, hv]
    rw [← List.append_assoc xs vs, emits_wire h _, emits_first h, emits_last h]
    simp [hy, arity, first]
  simp only [compC, mem_clause, splitLen]
  constructor
  · rintro ⟨vs, hv, ys, hy, ws, hw, h⟩
    obtain ⟨hb, ha⟩ := (H hv hy).mp h
    exact ⟨ys, ⟨vs, hv, hb⟩, ws, hw, ha⟩
  · rintro ⟨ys, ⟨vs, hv, hb⟩, ws, hw, ha⟩
    exact ⟨vs, hv, ys, hb.length, ws, hw, (H hv hb.length).mpr ⟨hb, ha⟩⟩

public def comp (n : ℕ) (s r : Recipe) : Recipe :=
  s.flatMap fun c => r.map fun d => compC n c d

-- Product type with many leaves under Primcodable
public theorem mem_eval_comp (hx : xs.length = n) {s r : Recipe} :
    zs ∈ (comp n s r).eval β xs ↔ ∃ ys ∈ r.eval β xs, zs ∈ s.eval β ys := by
  simp only [comp, Recipe.eval, Set.mem_ofPred_eq, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨c, hc, d, hd, rfl⟩, h⟩
    obtain ⟨ys, hr, hs⟩ := (mem_eval_compC hx).mp h
    exact ⟨ys, ⟨d, hd, hr⟩, c, hc, hs⟩
  · rintro ⟨ys, ⟨d, hd, hr⟩, c, hc, hs⟩
    exact ⟨_, ⟨c, hc, d, hd, rfl⟩, (mem_eval_compC hx).mpr ⟨ys, hr, hs⟩⟩

end OAI.NumberTheory.EffectiveVojta.Recipe

end

/-!
# Coordinate recipes through intermediate patches

Primitive recursive composition combines local lift data on a source
patch with recipes on the target patches. It applies to height data on
a projective modification and to changes of patch on the same scheme.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

abbrev Routes := List (Recipe × Recipe)

namespace Routes

def compile (n : ℕ) (R : Routes) : Recipe :=
  Recipe.union (R.map fun p => Recipe.comp n p.2 p.1)

-- Avoid expensive unification; Primcodable on large products
attribute [local irreducible] Primrec
variable {X Y : Scheme.{0}} {K : Type} [Field K] {π : X ⟶ Sp K} {ρ : Y ⟶ Sp K}

def Lift (f : Y ⟶ X) (a : Patch π) (α : K) (b : Patch ρ) (r : Recipe) : Prop :=
  ∀ {F : Type} [Field F] (y : Y.pt F), (f.pt y).support ∈ a.U →
    ∀ ys ∈ r.eval ((π.pt (f.pt y)).toRingHom α) (a.coord (f.pt y)),
      y.support ∈ b.U ∧ ys = b.coord y

/-- Meaning: in each row the first recipe lifts to a certain patch when
it emits, the second is meaningful on that patch. Collectively the first
recipes always emit (on the source patch). -/
structure Valid (f : Y ⟶ X) (a : Patch π) (α : K) (L : Patch ρ → Recipe → Prop)
    (R : Routes) : Prop where
  row : ∀ p ∈ R, ∃ b, Lift f a α b p.1 ∧ L b p.2
  cover : ∀ {F : Type} [Field F] (y : Y.pt F), (f.pt y).support ∈ a.U →
    ∃ p ∈ R, (p.1.eval ((π.pt (f.pt y)).toRingHom α) (a.coord (f.pt y))).Nonempty

variable {f : Y ⟶ X} {a : Patch π} {α : K} {L : Patch ρ → Recipe → Prop} {R : Routes}
variable {F : Type} [Field F]

private theorem eval (h : Valid f a α L R) (y : Y.pt F) (hy : (f.pt y).support ∈ a.U) :
    let β := (π.pt (f.pt y)).toRingHom α
    let result := (compile a.n R).eval β (a.coord (f.pt y))
    (∃ b s, L b s ∧ y.support ∈ b.U ∧ s.eval β (b.coord y) ⊆ result) ∧
    (∀ vs ∈ result, ∃ b s, L b s ∧ y.support ∈ b.U ∧ vs ∈ s.eval β (b.coord y)) := by
  intro β
  constructor
  · obtain ⟨p, hp, ys, hr⟩ := h.cover y hy
    obtain ⟨b, hl, hs⟩ := h.row p hp
    obtain ⟨hb, rfl⟩ := hl y hy ys hr
    exact ⟨b, p.2, hs, hb, fun _ hv => Recipe.mem_eval_union.mpr
      ⟨_, List.mem_map_of_mem hp, (Recipe.mem_eval_comp (a.length_coord _)).mpr ⟨_, hr, hv⟩⟩⟩
  · intro vs hv
    obtain ⟨r, hr, hv⟩ := Recipe.mem_eval_union.mp hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    obtain ⟨ys, hr, hv⟩ := (Recipe.mem_eval_comp (a.length_coord _)).mp hv
    obtain ⟨b, hl, hs⟩ := h.row p hp
    obtain ⟨hb, rfl⟩ := hl y hy ys hr
    exact ⟨_, _, hs, hb, hv⟩

theorem Valid.eval_subset (h : Valid f a α L R) (y : Y.pt F) (hy : (f.pt y).support ∈ a.U)
    {Z : Set (List F)}
    (hz : ∀ b s, L b s → y.support ∈ b.U →
      let T := s.eval ((π.pt (f.pt y)).toRingHom α) (b.coord y)
      T.Nonempty ∧ T ⊆ Z) :
    let T := (compile a.n R).eval ((π.pt (f.pt y)).toRingHom α) (a.coord (f.pt y))
    T.Nonempty ∧ T ⊆ Z := by
  obtain ⟨⟨_, _, hs, hb, sub⟩, out⟩ := eval h y hy
  refine ⟨(hz _ _ hs hb).1.mono sub, fun vs hv => ?_⟩
  obtain ⟨_, _, hs, hb, hv⟩ := out vs hv
  exact (hz _ _ hs hb).2 hv

end Routes

/-- Graph equations give literal transition recipes. -/
theorem GraphEqs.eval
    {X Y : Scheme.{0}} {K : Type} [Field K] {π : X ⟶ Sp K} {ρ : Y ⟶ Sp K}
    {a : Patch π} {b : Patch ρ} {f : Y ⟶ X} {α : K} {E}
    (h : GraphEqs a b f α E)
    (inj : ∀ {F : Type} [Field F] (y y' : Y.pt F),
      (f.pt y).support ∈ a.U → f.pt y = f.pt y' → y = y')
    {F : Type} [Field F] (y : Y.pt F) (hy : (f.pt y).support ∈ a.U)
    (ys : List F) :
    ys ∈ (Recipe.graph a.n b.n E).eval ((π.pt (f.pt y)).toRingHom α) (a.coord (f.pt y))
      ↔ y.support ∈ b.U ∧ ys = b.coord y := by
  let := (π.pt (f.pt y)).toRingHom.toAlgebra
  have h := h (f.pt y) (Sp.pt_toRingHom _).symm hy
  rw [Recipe.mem_eval_graph (a.length_coord _)]
  constructor
  · rintro ⟨hl, hg⟩
    obtain ⟨y', hy', he, rfl⟩ := (h _ hl).mp hg
    obtain rfl := inj y y' hy he.symm
    exact ⟨hy', rfl⟩
  · rintro ⟨hb, rfl⟩
    exact ⟨b.length_coord y, (h _ (b.length_coord y)).mpr ⟨y, hb, rfl, rfl⟩⟩

end OAI.NumberTheory.EffectiveVojta
