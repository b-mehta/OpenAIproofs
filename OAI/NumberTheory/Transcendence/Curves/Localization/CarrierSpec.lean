module

public import OAI.NumberTheory.Transcendence.Curves.Localization.Geometry
public import Mathlib.Topology.Subpath
public import Mathlib.Data.Set.Card
import Batteries.Data.Fin.Fold

/-!
# Polygonal paths and carriers

`Link` presents polygonal paths (at the level of path classes) with
constraints on interior vertices and edges. One may also use
`polygon` applied to a vector of vertices.

`Carrier` is an alphabet of generators for the fundamental group
of a punctured line, with cardinality estimate, convex radius
property (every edge, using fixed spokes, closes up to an element
of the alphabet), and simple polygonal representatives.

`CarrierClaim` states existence; proof in `Localization.Carrier`.
Includes corollaries for short paths, finite and with cardinality bound.
-/

@[expose] public noncomputable section

open Set Path.Homotopic.Quotient

namespace OAI.NumberTheory.Transcendence.Curves.Kernel

variable {A : Finset ℂ}
variable {x y z : U A} {p : πpath x y} {n m : ℕ}

/-- Polygon (`direct` paths) with an edge condition `E` and an
interior vertex condition `V`. -/
inductive Link (V : U A → Prop) (E : U A → U A → Prop) {x : U A} :
    ℕ → {y : U A} → πpath x y → Prop where
| refl : Link V E 0 (.refl x)
| step {n : ℕ} {y z : U A} {p : πpath x y} (hp : Link V E n p)
    (hy : 0 < n → V y) (e : E y z) :
    Link V E (n + 1) (p.trans (direct y z))

namespace Link

variable {V : U A → Prop} {E : U A → U A → Prop}

lemma one (e : E x y) : Link V E 1 (direct x y) := by
  simpa only [refl_trans] using (refl (V := V)).step (by simp) e

lemma trans' (hp : Link V E n p) {q : πpath y z} (hq : Link V E m q)
    (hy : 0 < n → 0 < m → V y) : Link V E (n + m) (p.trans q) := by
  induction hq with
  | refl => simpa only [Nat.add_zero, trans_refl] using hp
  | @step m z _ _ hq hz e ih =>
    rw [← Nat.add_assoc, ← trans_assoc]
    have hy' : 0 < n → V y := fun hn => hy hn (Nat.zero_lt_succ _)
    refine (ih fun hn _ => hy' hn).step ?_ e
    intro hnm
    cases m with
    | zero =>
      cases hq
      exact hy' hnm
    | succ => exact hz (Nat.zero_lt_succ _)

lemma trans (hp : Link V E n p) {q : πpath y z} (hq : Link V E m q)
    (hy : V y) : Link V E (n + m) (p.trans q) := hp.trans' hq fun _ _ => hy

lemma symm (hp : Link V E n p) (h : ∀ x y, E x y → E y x) :
    Link V E n p.symm := by
  induction hp with
  | refl => exact .refl
  | step _ hy e ih =>
    rw [Nat.add_comm, πpath.symm_of_trans, direct_symm]
    exact (one (h _ _ e)).trans' ih fun _ => hy

lemma mono_length (hp : Link V E n p) (hnm : n ≤ m) (hy : V y) (e : E y y) :
    Link V E m p := by
  induction m, hnm using Nat.le_induction with
  | base => exact hp
  | succ _ _ ih => simpa only [direct_refl, trans_refl] using ih.step (fun _ => hy) e

lemma short {R : ℝ} (hp : Link V (Edge R) n p) (hx : InCore R x) :
    Short R n p := by
  induction hp with
  | refl => exact .refl hx
  | step _ _ e ih => exact ih.step e

end Link

lemma Short.link {R : ℝ} (hp : Short R n p) :
    Link (InCore R) (Edge R) n p := by
  induction hp with
  | refl => exact .refl
  | step _ e ih => exact ih.step (fun _ => e.source) e

/-! ## Words -/

section

variable {X : Type*} [TopologicalSpace X] {a : X}
variable {L : Finset (πpath a a)} {p q : πpath a a}

open Classical in
/-- Products of exactly n letters. -/
def words (L : Finset (πpath a a)) : ℕ → Finset (πpath a a)
| 0 => {refl a}
| n + 1 => (words L n ×ˢ L).image (fun t => t.1.trans t.2)

@[simp] lemma mem_words_zero : p ∈ words L 0 ↔ p = refl a := by simp [words]

lemma mem_words_succ :
    p ∈ words L (n + 1) ↔ ∃ r ∈ words L n, ∃ q ∈ L, r.trans q = p := by
  simp [words, and_assoc]

lemma words_step (hp : p ∈ words L n) (hq : q ∈ L) :
    p.trans q ∈ words L (n + 1) :=
  mem_words_succ.mpr ⟨p, hp, q, hq, rfl⟩

@[simp] lemma words_one (L : Finset (πpath a a)) : words L 1 = L := by
  ext; simp [mem_words_succ]

lemma words_induction {P : ℕ → πpath a a → Prop}
    (h₀ : P 0 (refl a))
    (hstep : ∀ n p, P n p → ∀ q ∈ L, P (n + 1) (p.trans q))
    {n p} (hp : p ∈ words L n) : P n p := by
  induction n generalizing p with
  | zero => rw [mem_words_zero.mp hp]; exact h₀
  | succ n ih =>
    obtain ⟨r, hr, q, hq, rfl⟩ := mem_words_succ.mp hp
    exact hstep n r (ih hr) q hq

lemma words_trans (hp : p ∈ words L n) (hq : q ∈ words L m) :
    p.trans q ∈ words L (n + m) := by
  refine words_induction (P := fun m q => p.trans q ∈ words L (n + m)) ?_ ?_ hq
  · simpa
  · intro m q h r hr
    rw [← trans_assoc, ← Nat.add_assoc]
    exact words_step h hr

lemma words_symm (hL : ∀ p ∈ L, p.symm ∈ L) (hp : p ∈ words L n) :
    p.symm ∈ words L n := by
  refine words_induction (P := fun n p => p.symm ∈ words L n) (by simp) ?_ hp
  intro n p h q hq
  rw [πpath.symm_of_trans, Nat.add_comm]
  exact words_trans (by rw [words_one]; exact hL q hq) h

lemma card_words (L : Finset (πpath a a)) (n : ℕ) :
    (words L n).card ≤ L.card ^ n := by
  classical
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, pow_succ]
    gcongr

end

/-! ## Rebasing -/

section

variable {X : Type*} [TopologicalSpace X] {b x y z : X}
variable (j : ∀ x, πpath b x)

/-- Close to a based loop using chosen spokes. -/
def rebase (p : πpath x y) : πpath b b :=
  (j x).trans (p.trans (j y).symm)

@[simp] lemma rebase_refl (x : X) : rebase j (refl x) = refl b := by simp [rebase]

lemma rebase_trans (p : πpath x y) (q : πpath y z) :
    rebase j (p.trans q) = (rebase j p).trans (rebase j q) := by
  simp [rebase]

lemma rebase_symm (p : πpath x y) :
    rebase j p.symm = (rebase j p).symm := by simp [rebase]

lemma rebase_through (p : πpath x y) :
    (j x).symm.trans ((rebase j p).trans (j y)) = p := by simp [rebase]

end

lemma Link.rebase_words {V : U A → Prop} {E : U A → U A → Prop} {b : U A}
    (hp : Link V E n p) (j : ∀ x, πpath b x) {L : Finset (πpath b b)}
    (h : ∀ x y, E x y → rebase j (direct x y) ∈ L) :
    rebase j p ∈ words L n := by
  induction hp with
  | refl => simp
  | step _ _ e ih =>
    rw [rebase_trans]
    exact words_step ih (h _ _ e)

/-! ## Carrier -/

/-- Coordinate condition on grid points. -/
def GridPoint (D H : ℕ) (z : ℂ) : Prop :=
  ∃ u v : ℤ, |u| ≤ (H : ℤ) ∧ |v| ≤ (H : ℤ) ∧ z = (↑u + ↑v * Complex.I) / ↑D

/-- Vertex is either the designated basepoint or a grid point. -/
def Vertex (R : ℝ) (b x : U A) : Prop :=
  x = b ∨ GridPoint ⌈R ^ 3⌉₊ ⌈R ^ 5⌉₊ x

/-- Bounded alphabet and choice of spokes. -/
structure Carrier (R : ℝ) (b : U A) where
  geometry : Geometry A R
  base : InCore R b
  letters : Finset (πpath b b)
  card_letters : (letters.card : ℝ) ≤ R ^ 2000
  letter_grid {p : πpath b b} : p ∈ letters → Link (Vertex R b) (Edge R) ⌈R ^ 30⌉₊ p
  symm_mem {p : πpath b b} : p ∈ letters → p.symm ∈ letters
  spoke : ∀ y, πpath b y
  spoke_grid {y : U A} : InCore R y → Link (Vertex R b) (Edge R) ⌈R ^ 30⌉₊ (spoke y)
  spoke_base : spoke b = .refl b
  edge {S : ℝ} {x y : U A} : Edge S x y → rebase spoke (direct x y) ∈ letters

/-- Existence of carriers for geometry parameters `R` and basepoints
in the core. -/
class CarrierClaim : Prop where
  carrier {A : Finset ℂ} {R : ℝ} {b : U A} :
    Geometry A R → InCore R b → Nonempty (Carrier R b)

variable {R S : ℝ}

namespace Carrier

variable {b : U A} (C : Carrier R b)

lemma letter_short {p : πpath b b} (hp : p ∈ C.letters) :
    Short R ⌈R ^ 30⌉₊ p :=
  (C.letter_grid hp).short C.base

lemma spoke_short (hy : InCore R y) :
    Short R ⌈R ^ 30⌉₊ (C.spoke y) :=
  (C.spoke_grid hy).short C.base

lemma rebase_short (hp : Short S n p) :
    rebase C.spoke p ∈ words C.letters n :=
  hp.link.rebase_words C.spoke fun _ _ => C.edge

lemma word_short {p : πpath b b} (hp : p ∈ words C.letters n) :
    Short R (n * ⌈R ^ 30⌉₊) p := by
  refine words_induction (P := fun n => Short R (n * ⌈R ^ 30⌉₊)) ?_ ?_ hp
  · rw [zero_mul]; exact .refl C.base
  · intro n p h q hq
    rw [Nat.succ_mul]
    exact h.trans (C.letter_short hq)

include C

lemma shrink (hp : Short S n p) (hx : InCore R x) (hy : InCore R y) :
    Short R ((n + 2) * ⌈R ^ 30⌉₊) p := by
  have h := C.word_short (C.rebase_short hp)
  rw [← rebase_through C.spoke p, Nat.succ_mul, Nat.succ_mul, Nat.add_comm]
  exact (C.spoke_short hx).symm.trans (h.trans (C.spoke_short hy))

end Carrier

section

variable [CarrierClaim]

/-- Reduce radius with linear overhead in length. -/
lemma Short.shrink (hp : Short S n p) (h : Geometry A R) (hx : InCore R x)
    (hy : InCore R y) : Short R ((n + 2) * ⌈R ^ 30⌉₊) p :=
  let ⟨C⟩ := CarrierClaim.carrier h hx
  C.shrink hp hx hy

end

end OAI.NumberTheory.Transcendence.Curves.Kernel
