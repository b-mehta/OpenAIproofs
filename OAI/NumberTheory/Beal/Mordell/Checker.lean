module

public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.GrindInstances
public import OAI.NumberTheory.Beal.Mordell.Congruence

section
-- merged from OAI.NumberTheory.Beal.Mordell.Tape

/-!
Basic utilities for the kernel checker:

* small arithmetic circuits producing natural numbers; for conditions,
  zero means true, so that + is AND, × is OR
* signed differences
* testers that can fail or request more data from a tape
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Mordell.Check

/-! ## Conditions -/

def eq (x y : ℕ) := x ^^^ y
def le (x y : ℕ) := x - y
def lt (x y : ℕ) := x + 1 - y
def neg (x : ℕ) := 1 - x

@[simp] theorem eq_ok (x y : ℕ) : eq x y = 0 ↔ x = y := by
  constructor
  · intro h
    simpa [Nat.xor_assoc] using congrArg (· ^^^ y) (show x ^^^ y = 0 from h)
  · rintro rfl; exact Nat.xor_self _
@[simp] theorem le_ok (x y : ℕ) : le x y = 0 ↔ x ≤ y := Nat.sub_eq_zero_iff_le
@[simp] theorem lt_ok (x y : ℕ) : lt x y = 0 ↔ x < y := Nat.sub_eq_zero_iff_le
@[simp] theorem neg_ok (x : ℕ) : neg x = 0 ↔ x ≠ 0 := by unfold neg; omega

variable {α : Type}

/- To optimize the checker, we first inline while the recursor
is a free variable. We will eventually apply to the actual recursor;
the abstraction helps with definitional equality. -/

abbrev Recursor : Type 1 :=
  ∀ {motive : ℕ → Type}, motive 0 → (∀ n, motive n → motive (n+1)) → ∀ n, motive n

class Folds where
  natRec : Recursor

instance : Folds := ⟨@Nat.rec⟩

def branch [Folds] (c : ℕ) (yes no : α) : α :=
  Folds.natRec (motive := fun _ => α) yes (fun _ _ => no) c

theorem branch_eq (c : ℕ) (yes no : α) :
    branch c yes no = if c = 0 then yes else no := by
  cases c <;> rfl

/-! ## Signed differences -/

structure Z where
  plus : ℕ
  minus : ℕ

namespace Z

def val (x : Z) : ℤ := x.plus - (x.minus : ℤ)

def nat (n : ℕ) : Z := ⟨n, 0⟩

instance : Zero Z := ⟨nat 0⟩
instance : One Z := ⟨nat 1⟩
instance : Neg Z := ⟨fun x => ⟨x.minus, x.plus⟩⟩
instance : Add Z := ⟨fun x y => ⟨x.plus + y.plus, x.minus + y.minus⟩⟩
instance : Sub Z := ⟨fun x y => x + -y⟩
instance : Mul Z :=
  ⟨fun x y => ⟨x.plus * y.plus + x.minus * y.minus, x.plus * y.minus + x.minus * y.plus⟩⟩

def scale (n : ℕ) (x : Z) : Z :=
  ⟨n * x.plus, n * x.minus⟩

def toNat (x : Z) := x.plus - x.minus
def abs (x : Z) := x.toNat + (-x).toNat
def sq (x : Z) : ℕ := x.abs ^ 2

def half (x : Z) : Z :=
  ⟨x.plus / 2, x.minus / 2⟩

def even (x : Z) := (x.plus + x.minus) % 2

def negative (x : Z) := lt x.plus x.minus
def le (x y : Z) := (x - y).toNat

variable (x y : Z) (n : ℕ)

@[simp] theorem val_nat : (nat n).val = n := by simp [val, nat]

@[simp] theorem val_zero : (0:Z).val = 0 := rfl
@[simp] theorem val_one : (1:Z).val = 1 := rfl

@[simp] theorem val_neg : (-x).val = -x.val := by
  unfold val
  rw [neg_sub]
  rfl
@[simp] theorem val_add : (x + y).val = x.val + y.val := by
  unfold val
  change ↑(x.plus + y.plus) - (↑(x.minus + y.minus):ℤ) = _
  omega
@[simp] theorem val_sub : (x - y).val = x.val - y.val := by
  change (x + -y).val = _
  rw [val_add, val_neg, sub_eq_add_neg]

@[simp] theorem val_mul : (x * y).val = x.val * y.val := by
  unfold val
  change ↑(x.plus * y.plus + x.minus * y.minus) - (↑(x.plus * y.minus + x.minus * y.plus):ℤ) = _
  simp only [Nat.cast_add, Nat.cast_mul]
  grobner

@[simp] theorem val_scale : (scale n x).val = n * x.val := by
  simp [val, scale, mul_sub]

@[simp] theorem toNat_val : x.toNat = x.val.toNat := by unfold val toNat; omega

@[simp] theorem abs_val : x.abs = x.val.natAbs := by
  simp only [abs, toNat_val, val_neg]
  omega

@[simp] theorem sq_val : (x.sq : ℤ) = x.val ^ 2 := by simp [sq]

@[simp] theorem negative_ok : x.negative = 0 ↔ x.val < 0 := by simp [negative, val]

@[simp] theorem le_ok : x.le y = 0 ↔ x.val ≤ y.val := by simp [le]

theorem even_ok {n : ℤ} (h : 2 * n = x.val) :
    x.even = 0 ∧ x.half.val = n := by
  dsimp [even, half, val]
  unfold val at h
  omega

end Z

/-! ## Testers -/

/-- On success, consume some tape (little-endian bits). A zero result
means failure. -/
abbrev Test := ℕ → ℕ

section
variable [Folds]

def reject : Test := fun _ => 0
def done : Test := fun tape => tape
def need (c : ℕ) (k : Test) : Test := branch c k reject
def ifNeeded (c : ℕ) (k : Test) : Test := branch c k done

/-- Sequence two tests, checking the first result is nonzero. -/
def both (f g : Test) : Test := fun tape =>
  Folds.natRec (motive := fun _ => ℕ) 0 (fun i _ => g (i + 1)) (f tape)

def field (bits : ℕ) (k : ℕ → Test) : Test := fun tape =>
  k (tape % 2 ^ bits) (tape >>> bits)

def loop (body : ℕ → Test) (n : ℕ) : Test :=
  Folds.natRec (motive := fun _ => Test) done (fun i rest => both (body i) rest) n

end

def Pass (f : Test) : Prop := ∃ tape, f tape ≠ 0

variable {c : ℕ} {f g : Test}

theorem noPass : ¬Pass reject := by simp [Pass, reject]

theorem Pass.need (h : Pass (need c f)) : c = 0 ∧ Pass f := by
  rw [Check.need, branch_eq] at h
  split at h
  · exact ⟨by assumption, h⟩
  · exact False.elim (noPass h)

theorem Pass.ifNeeded (h : Pass (ifNeeded c f)) (hc : c = 0) : Pass f := by
  rwa [Check.ifNeeded, branch_eq, ite_eq_left hc] at h

theorem Pass.both (h : Pass (both f g)) : Pass f ∧ Pass g := by
  obtain ⟨tape, h⟩ := h
  unfold Check.both at h
  cases he : f tape with
  | zero => rw [he] at h; exact False.elim (h rfl)
  | succ i =>
    rw [he] at h
    exact ⟨⟨tape, by simp [he]⟩, i + 1, h⟩

theorem Pass.field {bits : ℕ} {k : ℕ → Test} (h : Pass (field bits k)) :
    ∃ n, Pass (k n) := by
  obtain ⟨_, h⟩ := h
  unfold Check.field at h
  exact ⟨_, _, h⟩

theorem Pass.loop {body : ℕ → Test} {n : ℕ} (h : Pass (loop body n))
    (i : ℕ) (hi : i < n) : Pass (body i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨hl, hr⟩ := Pass.both
      (show Pass (Check.both (body n) (Check.loop body n)) from h)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · exact ih hr lt
    · exact hl

end OAI.NumberTheory.Beal.Mordell.Check
end
end

end

/-!
Certificate checker, from bottom (witness tests) to top
(coefficient enumeration).

Each tester consumes data from a bit tape; success means the final
tape is nonzero. Data read off the tape is entirely untrusted. For
conditions we use arithmetic on naturals with **zero** for true.

Tests are grouped into layers with a boundary for inlining:
`search`, `form`, `sieve`, `solve`, `angle`. Each layer takes a tester
argument for the next layer.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Mordell.Check

variable [Folds]

/-! ## Arithmetic -/

structure Vec where
  x : ℕ
  y : Z

def Vec.det (p r : Vec) := r.y.scale p.x - p.y.scale r.x

structure Form where
  a : ℕ
  b : ℕ
  c : Z
  d : Z

namespace Form

variable (f : Form)

def A := Z.nat (f.b ^ 2) - f.c.scale f.a
def B2 := f.c.scale f.b - f.d.scale f.a
def B := f.B2.half
def C := Z.nat f.c.sq - f.d.scale f.b
def disc := Z.nat f.B.sq - f.A * f.C
def D := f.disc.abs

def F (p : Vec) :=
  Z.nat (f.a * p.x ^ 3)
    + p.y.scale (3 * f.b * p.x ^ 2)
    + (f.c.scale (3 * p.x) + f.d * p.y).scale p.y.sq

def H (p : Vec) :=
  f.A.scale (p.x ^ 2) + (f.B * p.y).scale (2 * p.x) + f.C.scale p.y.sq

def dot (p q : Vec) :=
  f.A.scale (p.x * q.x) + f.B * (p.y.scale q.x + q.y.scale p.x) + f.C * p.y * q.y

def spread (p q r : Vec) :=
  (f.dot p q * f.dot q r * f.dot r p).toNat

def weight := 2 * f.disc.toNat

def score (p : Vec) :=
  let h := f.H p
  (h.scale h.sq + Z.nat (f.weight * (f.F p).sq)).toNat

/-! ## Witnesses -/

def T (m : ℕ) := f.D ^ m

/-- `r` is line information mod 3 (unused when 3 ∤ D). -/
def factor (r p : Vec) : ℕ :=
  branch (f.D % 3) (branch ((p.det r).abs % 3) 1 3) 3

def good (m : ℕ) (p : Vec) :=
  eq (p.x.gcd p.y.abs) 1 + neg (eq (f.F p).abs (f.T m))

def distance (m : ℕ) (r p : Vec) :=
  gap (f.T m) m (f.F p).abs (f.H p).abs (f.factor r p)

def radial (m : ℕ) (r : Vec) (L : ℕ) (p : Vec) :=
  f.good m p +
    lt (f.score p * (L ^ 3 + f.weight * f.T m ^ 2))
       ((f.D * f.distance m r p ^ 2) ^ 3)

def angular (m : ℕ) (r : Vec) (L U : ℕ) (p : Vec) :=
  f.good m p +
    lt (2 * (L ^ 2 * U * (f.F p).sq + f.T m ^ 2 * f.score p))
       ((f.distance m r p * L) ^ 2 * (f.H p).sq)

end Form

/-! ## Tape of witnesses -/

def vector (k : Vec → Test) : Test :=
  field 6 fun b =>
    field (b + 1) fun x =>
      field (b + 1) fun y =>
        k ⟨x, ⟨y, 2 ^ b⟩⟩

def bound (k : ℕ → Test) : Test :=
  field 7 fun n => k (2 ^ n)

/-- Certify `L < H(t)` implies `U < H(t)`. -/
def angle (f : Form) (m : ℕ) (r : Vec) (L U : ℕ) : Test :=
  vector fun p =>
    need (f.angular m r L U p) <|
      ifNeeded f.disc.negative <|
        vector fun q => vector fun s =>
          need (f.angular m r L U q + f.angular m r L U s + f.spread p q s) done

/-- Starting with `L < H(t)`, until `L ≥ 2^64`, move to a new bound. -/
def bands (test : ℕ → ℕ → Test) (fuel : ℕ) : ℕ → Test :=
  Folds.natRec (motive := fun _ => ℕ → Test) (fun _ => reject)
    (fun _ rest L =>
      ifNeeded (lt L (2 ^ 64)) <|
        bound fun U => both (test L U) (rest U))
    fuel

def solve (test : Form → ℕ → Vec → ℕ → ℕ → Test)
    (f : Form) (m : ℕ) (r : Vec) : Test :=
  bound fun L => vector fun p =>
    need (f.radial m r L p) (bands (test f m r) 16 L)

/-! ## Mod 3 sieve -/

/-- Visit four directions, with F and H at the direction. -/
def Form.four {α : Type} (f : Form) (join : α → α → α)
    (visit : Vec → Z → Z → α) : α :=
  let m := Z.nat f.a + f.c.scale 3
  let n := Z.nat (3 * f.b) + f.d
  let s := f.A + f.C
  let t := f.B.scale 2
  join (visit ⟨1, 0⟩ (Z.nat f.a) f.A) <|
  join (visit ⟨0, 1⟩ f.d f.C) <|
  join (visit ⟨1, 1⟩ (m + n) (s + t))
       (visit ⟨1, -1⟩ (m - n) (s - t))

def match9 (T : ℕ) (F : Z) :=
  eq (F.abs % 9) (T % 9) * eq (F.abs % 9 + T % 9) 9

/-- If 3∤D, just check once if any of the four lines survives.
If 3∣D, check each surviving line separately. -/
def sieve (test : Form → ℕ → Vec → Test) (f : Form) (m : ℕ) : Test :=
  branch (f.D % 3)
    (f.four both (fun r F H =>
      ifNeeded (match9 (f.T m) F + neg (H.abs % 3)) (test f m r)))
    (ifNeeded (f.four (· * ·) (fun _ F _ => match9 (f.T m) F)) (test f m ⟨0, 0⟩))

/-! ## Per form -/

/-- Test the starting exponent (even if already too large), then
keep incrementing as long as the size condition holds. -/
def exponents (D : ℕ) (test : ℕ → Test) (fuel : ℕ) : ℕ → Test :=
  Folds.natRec (motive := fun _ => ℕ → Test) (fun _ => reject)
    (fun _ rest m =>
      branch (le (D ^ (2 * (m + 1) + 1)) (2 ^ 167))
        (both (test m) (rest (m + 1)))
        (test m))
    fuel

def Form.necessary (f : Form) :=
  le 2 f.D + le (3 * f.A.sq) (4 * f.D) + le (27 * f.a ^ 4) (256 * f.D) +
  eq ((f.A.abs.gcd f.B.abs).gcd f.C.abs) 1

def form (test : Form → ℕ → Test) (f : Form) : Test :=
  ifNeeded f.B2.even <|
    ifNeeded f.necessary (exponents f.D (test f) 100 5)

/-! ## Enumerating coefficients

Digit functions etc mirror `Key.lean`.
-/

def endpoint (k : Z → Test) : Test :=
  field 20 fun n => k ⟨n, 524288⟩

/-- Read strict endpoints for the current coefficient and validate them
via its key digit. Loop over the necessary interval; send down the key
bounds adjusted for this digit. -/
def digitLoop (lo hi : Z) (w : ℕ) (limit : ℕ) (digit : Z → Z)
    (body : Z → Z → Z → Test) : Test :=
  endpoint fun left => endpoint fun right =>
    let l := digit left
    let r := digit right
    need (l.negative * (l.scale w + Z.nat w).le lo +
          (Z.nat limit).le r * hi.le (r.scale w)) <|
      loop (fun i =>
        let x := right - Z.nat (i + 1)
        let v := (digit x).scale w
        body x (lo - v) (hi - v))
      (right - left - 1).toNat

def limitB (a : ℕ) := branch a 14 a
def digitB (a : ℕ) (b : Z) := branch a (b - 1) b

def limitC (a b : ℕ) := branch a (2 * b) 445
def digitC (a b : ℕ) (c : Z) :=
  branch a c (Z.nat 222 - (Z.nat (b ^ 2) - c.scale a))

def offset (a b : ℕ) :=
  branch a (148676 - (148676 - 816 * b ^ 2)) 148676

def limitD (a b : ℕ) := 2 * offset a b + 1

def digitD (a b : ℕ) (c d : Z) : Z :=
  let f : Form := ⟨a, b, c, d⟩
  let slope := f.A.scale (2 * b) - f.B2.scale a
  let raw := Z.nat f.B2.sq - f.A.scale 4 * f.C
  Z.nat (branch slope.negative 0 (Z.nat (offset a b + 1) + raw).toNat) - 1

def search (test : Form → Test) (l r : ℕ) : Test :=
  digitLoop (Z.nat l) (Z.nat r) 3750000000 25 id fun a lo hi =>
    let a := a.toNat
    digitLoop lo hi 150000000 (limitB a) (digitB a) fun b lo hi =>
      let b := b.toNat
      digitLoop lo hi 300000 (limitC a b) (digitC a b) fun c lo hi =>
        digitLoop lo hi 1 (limitD a b) (digitD a b c) fun d _ _ =>
          test ⟨a, b, c, d⟩

/-- Check one key interval [l,r). -/
def checker : ℕ → ℕ → Test := search (form (sieve (solve angle)))

end OAI.NumberTheory.Beal.Mordell.Check
