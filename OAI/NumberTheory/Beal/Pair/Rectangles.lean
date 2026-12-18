module

public import OAI.NumberTheory.Beal.Pair.Sieve
public import OAI.NumberTheory.Beal.Pair.SieveProof
public import Mathlib.Tactic.Ring

section
-- merged from OAI.NumberTheory.Beal.Pair.Wheel

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Pair.Wheel

def M := 7*9*13*19
def bias := M*4479
def width := 8235

/-- Allowed values for wheel modulus p, given Z mod p. Check that
d = (M/p)*t as y would pass the power and primitivity tests mod p. -/
def choicesAux (p z : Nat) : Nat → List Nat :=
  Nat.rec [] fun t ds =>
    let w := M / p
    let d := w * t
    let r := row 3 5 p w 0 z
    bif r.testBit t && Nat.gcd (Nat.gcd p z) d == 1 then d :: ds else ds

def choices (p Z : Nat) : List Nat :=
  -- Match encourages sharing across Z with the same residue.
  Nat.rec [] (fun z _ => choicesAux p z p) ((Z.mod p).add 1)

/-- Other sieve moduli. -/
def sieves := [31,37,43,61,67,73,79,97,103,109,127,139,151,157,163,181]

def negInv (q : Nat) : Nat := q - ((M^(q-2)) % q)

/-- Shift to effect the addition of d, modulo q. -/
def shift (q d : Nat) : Nat := ((negInv q).mul d).mod q

structure Block where
  span : Nat
  read : Nat → Int
  mask : Nat → Nat

def first (Z : Nat) : Block where
  span := width
  read t := (M : Int)*t - bias
  mask q := basic 3 5 q M bias width Z

/-- Add a digit with choices in a list; concatenate shifted copies in
reverse-list order from low bits to high bits. -/
def combine (span q bits : Nat) : List Nat → Nat :=
  List.rec 0 fun d ds acc =>
    let s := (span.mul ds.length).add (shift q d)
    Nat.lor (bits.shiftLeft s) acc

def Block.extend (b : Block) (ds : List Nat) : Block where
  span := b.span * ds.length
  read idx :=
    b.read (idx % b.span) + ds.reverse[idx / b.span]?.getD 0
  mask q := combine b.span q (b.mask q) ds

def packed (Z : Nat) : Block :=
  first Z
    |>.extend (choices 13 Z)
    |>.extend (choices 9 Z)
    |>.extend (choices 7 Z)

/-- For fixed last digit, intersect all masks and test survivors exactly. -/
def last (Z : Nat) (b : Block) (d : Nat) : Bool :=
  let m := sift (fun q => (b.mask q).shiftLeft (shift q d)) sieves (low b.span)
  finish 3 5 Z (fun t => b.read t + d) m

def check (Z : Nat) : Bool :=
  (choices 19 Z).all (last Z (packed Z))

end OAI.NumberTheory.Beal.Pair.Wheel
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Pair.Ranges

/-!
# Sieve ranges

Define the tasks for the finite verification. The `Run` predicate is
partitioned into many Boolean-test leaves, allowing each test to be
verified in the kernel separately (so memory use stays bounded).

For a fixed pair `(i,j)`, each batch takes `z` in one residue class,
trying all `k`. This allows sharing modulus tables across different k.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Pair.Ranges

/-! ### Batches -/

/-- Conjunction over start ≤ n < start + 2^depth. -/
def Split (test : Nat → Bool) : Nat → Nat → Prop :=
  Nat.rec
    (fun start => test start = true)
    (fun b next start => next start ∧ next (start + 2^b))

/-- Check `runRow z` if `z^k < limit`, in an arithmetic progression
of length 2^depth. Stop early once the upper bound kicks in. -/
def scan (runRow : Nat → Bool) (k limit stride : Nat) : Nat → Nat → Bool :=
  Nat.rec
    (fun z => limit.ble (z.pow k) || runRow z)
    (fun b next z =>
      limit.ble (z.pow k) ||
        (next z && next (z.add (stride * 2^b))))

/-- Check `runRow k z` for every positive z with z^k below the limit,
for all specified k. Use 2^depth batches. -/
def Batches (runRow : Nat → Nat → Bool) (ks : List Nat) (limit depth : Nat) : Prop :=
  Split
    (fun r => ks.all fun k =>
      -- Check global cutoff z < 2^15.
      limit.ble ((2^15)^k) && scan (runRow k) k limit (2^depth) 15 (r+1))
    depth 0

/-- Conjunction over a list. -/
def Each (l : List Nat) (f : Nat → Prop) : Prop :=
  List.rec True (fun n _ rest => f n ∧ rest) l

/-! ### Direct sieve tuning -/

/-- Sieve moduli chosen based on i. Can be empty if both spacings and
exponents are large and it's easy to test the remaining pairs individually. -/
def mods : Nat → List Nat
  | 3 => [63,13,19,31,37,43,61,67,73,79,97,103,109,127]
  | 4 => [80,17,41,73,89,97,113,137,193,233,241,257,281]
  | 5 => [11,25,31,41,61,71,101,131,151,181,191,211]
  | 7 => [29,43,49,71,113,127,197,211]
  | 11 => [23,67,89,199]
  | 13 => [53,79,131]
  | 17 => [103,137]
  | 19 => [191]
  | 23 => [47]
  | _ => []

def depth (i j : Nat) : Nat :=
  if j == 4 then 5
  else if j == 5 || (i == 3 && j == 7) then 4
  else 0

/-- Direct-sieve task with a fixed pair of exponents. -/
def Job (i j : Nat) (ks : List Nat) (yLimit zLimit : Nat) : Prop :=
  let radius := bisect j yLimit 20 0
  let bias := if j == 4 then 0 else radius
  yLimit.ble ((radius+1)^j) = true ∧
  Batches (fun k => direct i j k (mods i) bias (bias+radius+1))
    ks zLimit (depth i j)

/-! ### Verification goals -/

/-- A list containing the required exponents in [lo,hi], all ≥4:
keep 4, 5, 7, then those not divisible by 2,3,5 or 7. -/
def exps (lo hi : Nat) : List Nat :=
  (List.range (hi+1)).filter fun e =>
    lo ≤ e && (e == 4 || e == 5 || e == 7 ||
      (e % 2 != 0 && e % 3 != 0 && e % 5 != 0 && e % 7 != 0))

/-- The kernel computation, as a tree of goals. The bounds are strict:
|y|^j < yLimit and z^k < zLimit. -/
def Run : Prop :=
  -- i,j,k ≥ 4; bound 74 bits. Exclude k=4 (signature 444).
  (Each (exps 4 73) fun i =>
    Each (exps i 73) fun j =>
      Job i j (exps (max j 5) 73) (2^74) (2^74)) ∧
  -- i=3, j,k ≥ 7; bound 102 bits.
  (Each (exps 7 103) fun j =>
    Job 3 j (exps j 103) (2^102) (2^102)) ∧
  -- i=3, j=5, k ≥ 7; two rectangles, bits (75,102) or (129,99).
  Job 3 5 (exps 7 103) (2^75) (2^102) ∧
  Batches (fun k z => Wheel.check (z^k)) (exps 7 103) (2^99) 8

end OAI.NumberTheory.Beal.Pair.Ranges
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Pair.Verify

/-!
# Sieve computation

Discharge each finite-verification goal from `Ranges.lean` by
`decide +kernel`. Each use automatically makes an auxiliary lemma;
this way each batch is checked in a separate declaration.
-/

public section
namespace OAI.NumberTheory.Beal.Pair.Ranges

-- Substantial computation; run synchronously to bound peak memory.
set_option Elab.async false
set_option maxHeartbeats 0

theorem verified : Run := by
  repeat' apply And.intro
  all_goals
    first
    | apply True.intro
    | change _ = true; decide +kernel

end OAI.NumberTheory.Beal.Pair.Ranges
end

end

section
-- merged from OAI.NumberTheory.Beal.Pair.WheelProof

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Pair.Wheel

variable {Z : ℕ} {y : ℤ}

/-! ## Wheel digits from CRT -/

private theorem choiceAux_mem {p z t n : ℕ}
    (hrow : (row 3 5 p (M/p) 0 z).testBit t)
    (hcop : Nat.gcd (Nat.gcd p z) ((M/p)*t) = 1)
    (ht : t < n) : (M/p)*t ∈ choicesAux p z n := by
  induction n with
  | zero => omega
  | succ n ih =>
    change _ ∈ (bif (row 3 5 p (M/p) 0 z).testBit n &&
      Nat.gcd (Nat.gcd p z) ((M/p)*n) == 1 then
        (M/p)*n :: choicesAux p z n
      else choicesAux p z n)
    rcases lt_or_eq_of_le (show t ≤ n by omega) with hlt | rfl
    · cases h : ((row 3 5 p (M/p) 0 z).testBit n &&
          Nat.gcd (Nat.gcd p z) ((M/p)*n) == 1)
      · exact ih hlt
      · exact .tail _ (ih hlt)
    · simp [hrow, hcop]

private theorem digit_cop (pt : Point 3 5 Z y) {p d : ℕ}
    (hd : (d : ZMod p) = y) :
    Nat.gcd (Nat.gcd p (Z%p)) d = 1 := by
  rw [Nat.gcd_comm p, ← Nat.gcd_rec p Z]
  let g := Nat.gcd p Z
  have he : (d : ℤ) ≡ y [ZMOD g] := by
    have he : (d : ℤ) ≡ y [ZMOD p] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      simpa using hd
    refine he.of_dvd ?_
    exact_mod_cast Nat.gcd_dvd_left p Z
  have he' : (d : ℤ)%g = y%g := he
  rw [Nat.gcd_comm, ← Int.gcd_natCast_natCast, ← Int.gcd_emod, he',
    Int.gcd_emod, Int.gcd_def, Int.natAbs_natCast, Nat.gcd_comm]
  exact pt.cop.of_dvd_left (Nat.gcd_dvd_right ..)

/-- Make a digit by reducing c*y mod p, where c is a chosen inverse of M/p. -/
private theorem get_digit (pt : Point 3 5 Z y) (p : ℕ) (c : ℤ)
    (hp : 0 < p) (hm : M/p * p = M)
    (hc : ((M/p : ℕ) : ZMod p) * c = 1) :
    ∃ d ∈ choices p Z, d < M ∧
      ∃ a : ℤ, (((M/p : ℕ) : ℤ)*c) * y = d + M*a := by
  let t := ((c*y) % p).toNat
  have hp' : 0 < (p : ℤ) := by exact_mod_cast hp
  have htEq : (t : ℤ) = (c*y) % p :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hp'.ne')
  have ht : t < p := by
    have h : (t : ℤ) < p := by
      rw [htEq]
      exact Int.emod_lt_of_pos _ hp'
    exact_mod_cast h
  have htcast : (t : ZMod p) = (c : ZMod p) * y := by
    rw [← Int.cast_natCast, htEq, ZMod.intCast_mod, Int.cast_mul]
  have hd : ((M/p*t : ℕ) : ZMod p) = y := by
    rw [Nat.cast_mul, htcast, ← mul_assoc, hc, one_mul]
  refine ⟨M/p*t, ?_, ?_, c*y/p, ?_⟩
  · change _ ∈ choicesAux p (Z%p) p
    apply choiceAux_mem _ (digit_cop pt hd) ht
    apply row_bit pt hp ht
    rw [Nat.cast_zero, sub_zero, ← Nat.cast_mul, hd]
  · have hpD : 0 < M/p := by
      have : 0 < M/p * p := by rw [hm]; decide
      exact Nat.pos_of_mul_pos_right this
    exact lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left ht hpD) hm
  · have he : c*y = t + (p : ℤ) * (c*y/p) := by
      rw [htEq, Int.emod_add_mul_ediv]
    rw [mul_assoc]
    conv => lhs; rhs; rw [he]
    rw [mul_add, ← mul_assoc _ (p : ℤ), ← Nat.cast_mul, ← Nat.cast_mul, hm]

private theorem wheel_decomp (pt : Point 3 5 Z y)
    (hy : y.natAbs ≤ M*3755) :
    ∃ d₁ ∈ choices 13 Z, ∃ d₂ ∈ choices 9 Z,
    ∃ d₃ ∈ choices 7 Z, ∃ d₄ ∈ choices 19 Z,
    ∃ t : ℕ, 720 ≤ t ∧ t < width ∧
      (M : ℤ)*t - bias + d₁ + d₂ + d₃ + d₄ = y := by
  -- Bezout coefficients: M/13 + M/9 + 2*(M/7) − 9*(M/19) = 1.
  obtain ⟨d₁,hd₁,b₁,a₁,e₁⟩ := get_digit pt 13 1 (by decide) (by decide) (by decide)
  obtain ⟨d₂,hd₂,b₂,a₂,e₂⟩ := get_digit pt 9 1 (by decide) (by decide) (by decide)
  obtain ⟨d₃,hd₃,b₃,a₃,e₃⟩ := get_digit pt 7 2 (by decide) (by decide) (by decide)
  obtain ⟨d₄,hd₄,b₄,a₄,e₄⟩ := get_digit pt 19 (-9) (by decide) (by decide) (by decide)
  refine ⟨d₁,hd₁,d₂,hd₂,d₃,hd₃,d₄,hd₄,
    (4479 + a₁ + a₂ + a₃ + a₄).toNat, ?_⟩
  clear hd₁ hd₂ hd₃ hd₄ pt
  dsimp [M, width, bias] at *
  omega

/-! ## The block invariant -/

private theorem sieve_facts : ∀ q ∈ sieves,
    0 < q ∧ q ≤ 181 ∧ (M * negInv q + 1) % q = 0 := by
  decide +kernel

private theorem shift_le {q d : ℕ} (hq : q ∈ sieves) : shift q d ≤ 180 := by
  obtain ⟨hp,hs,_⟩ := sieve_facts q hq
  have : shift q d < q := Nat.mod_lt _ hp
  omega

private theorem shift_spec {q : ℕ} (d : ℕ) (hq : q ∈ sieves) :
    (M : ZMod q) * shift q d = -d := by
  have h : (M : ZMod q) * negInv q + 1 = 0 := by
    rw [← Nat.cast_mul, ← Nat.cast_add_one,
      ← ZMod.natCast_mod, (sieve_facts q hq).2.2]
    simp
  change (M : ZMod q) * (((negInv q * d) % q : ℕ) : ZMod q) = _
  rw [ZMod.natCast_mod, Nat.cast_mul, ← mul_assoc, eq_neg_of_add_eq_zero_left h,
    neg_one_mul]

/-- Block represents base value `v`, for the purpose of sieving a
hypothetical solution with coordinate y. Not just the bit for v: also
the preceding bits in the same progression (the padding margin `pad`)
must be set whenever the solution requires it mod q. -/
private def Holds (b : Block) (y v : ℤ) (pad : ℕ) : Prop :=
  ∃ t, t < b.span ∧ b.read t = v ∧ pad ≤ t ∧
    ∀ q ∈ sieves, ∀ s ≤ pad,
      (y : ZMod q) = v - (M : ZMod q)*s →
      (b.mask q).testBit (t-s)

private theorem first_holds (pt : Point 3 5 Z y) {t : ℕ}
    (hw : t < width) (ht : 720 ≤ t) :
    Holds (first Z) y ((M : ℤ)*t - bias) 720 := by
  refine ⟨t, hw, rfl, ht, fun q hq s hs he => ?_⟩
  change (basic 3 5 q M bias width Z).testBit (t-s) = true
  apply basic_bit pt (sieve_facts q hq).1 (by omega)
  rw [he, Nat.cast_sub (by omega)]
  push_cast
  ring

/-- Padding lets us take the shifted copy of a block. -/
private theorem shifted_bit {b : Block} {v : ℤ} {pad : ℕ}
    (hb : Holds b y v (pad+180)) (d : ℕ) :
    ∃ t, t < b.span ∧ b.read t = v ∧ pad ≤ t ∧
      ∀ q ∈ sieves, ∀ s ≤ pad,
        (y : ZMod q) = (v : ZMod q) + d - (M : ZMod q)*s →
        (b.mask q <<< shift q d).testBit (t-s) := by
  obtain ⟨t, ht, ht', htpad, hb⟩ := hb
  refine ⟨t, ht, ht', by omega, ?_⟩
  intro q hq s hs he
  have hshift : shift q d ≤ 180 := shift_le hq
  rw [show t-s = shift q d + (t-(s+shift q d)) by omega]
  apply shift_test
  apply hb q hq _ (by omega)
  rw [he, Nat.cast_add, mul_add, shift_spec d hq]
  ring

private theorem combine_start {d : ℕ} {ds : List ℕ} (hd : d ∈ ds) :
    ∃ j, j < ds.length ∧ ds.reverse[j]? = some d ∧
      ∀ span q bits t : ℕ, (bits <<< shift q d).testBit t →
        (combine span q bits ds).testBit (span*j + t) := by
  induction ds with
  | nil => cases hd
  | cons d' ds ih =>
    rw [List.reverse_cons]
    have hcomb (span q bits : ℕ) :
        combine span q bits (d' :: ds) =
          ((bits <<< shift q d') <<< (span*ds.length)) ||| combine span q bits ds := by
      rw [← Nat.shiftLeft_add, add_comm (shift q d')]
      rfl
    rcases List.mem_cons.mp hd with h | h
    · subst d'
      refine ⟨ds.reverse.length, by simp, List.getElem?_concat_length, ?_⟩
      intro span q bits t hb
      rw [hcomb, Nat.testBit_or, Bool.or_eq_true, List.length_reverse]
      exact .inl (shift_test hb)
    · obtain ⟨j,hj,hget,hbit⟩ := ih h
      refine ⟨j, by simp; omega, ?_, ?_⟩
      · rw [List.getElem?_append_left (by simpa using hj)]
        exact hget
      intro span q bits t hb
      rw [hcomb, Nat.testBit_or, Bool.or_eq_true]
      exact .inr (hbit _ _ _ _ hb)

private theorem extend_holds {b : Block} {v : ℤ} {pad d : ℕ} {ds : List ℕ}
    (hb : Holds b y v (pad+180)) (hd : d ∈ ds) :
    Holds (b.extend ds) y (v+d) pad := by
  obtain ⟨t,ht,hr,hpad,hbit⟩ := shifted_bit hb d
  obtain ⟨j,hj,hget,hcomb⟩ := combine_start hd
  refine ⟨b.span*j + t, ?_, ?_, by omega, ?_⟩
  · calc
      b.span*j + t < b.span*(j+1) := by rw [Nat.mul_succ]; omega
      _ ≤ (b.extend ds).span := Nat.mul_le_mul_left b.span hj
  · have hmod : (b.span*j + t) % b.span = t := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
    have hdiv : (b.span*j + t) / b.span = j := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht, add_zero]
    simp only [Block.extend, hmod, hdiv, hr, hget]
    rfl
  intro q hq s hs he
  rw [show b.span*j + t - s = b.span*j + (t-s) by omega]
  apply hcomb
  apply hbit q hq s hs
  simpa using he

/-! ## End of verification -/

private theorem last_ok (pt : Point 3 5 Z y)
    {b : Block} {v : ℤ} {d : ℕ}
    (h : last Z b d) (hb : Holds b y v 180) (he : v + d = y) : False := by
  obtain ⟨t,ht,hr,_,hbit⟩ := shifted_bit (pad := 0) hb d
  unfold last at h
  apply finish_ok (t := t) h pt (by simpa [hr] using he)
  apply sift_bit _ (testBit_low ht)
  intro q hq
  apply hbit q hq 0 (by decide)
  rw [← he]
  simp

theorem check_ok (h : check Z) (pt : Point 3 5 Z y)
    (hy : y.natAbs ≤ M*3755) : False := by
  obtain ⟨d₁,h₁,d₂,h₂,d₃,h₃,d₄,h₄,t,ht,hw,he⟩ := wheel_decomp pt hy
  unfold check at h
  have hl : last Z (packed Z) d₄ := List.all_eq_true.mp h d₄ h₄
  apply last_ok pt hl _ he
  apply extend_holds _ h₃
  apply extend_holds _ h₂
  apply extend_holds _ h₁
  exact first_holds pt hw ht

end OAI.NumberTheory.Beal.Pair.Wheel
end

end

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Pair.Ranges

private theorem split_get {test : ℕ → Bool} {b start n : ℕ}
    (h : Split test b start)
    (hlo : start ≤ n) (hhi : n < start + 2^b) : test n := by
  induction b generalizing start with
  | zero =>
    have : n = start := by simp at hhi; omega
    subst n
    exact h
  | succ b ih =>
    change Split test b start ∧ Split test b (start + 2^b) at h
    by_cases hn : n < start + 2^b
    · exact ih h.1 hlo hn
    · rw [pow_succ] at hhi
      exact ih h.2 (by omega) (by omega)

private theorem scan_get {runRow : ℕ → Bool} {k limit stride b start z : ℕ}
    (h : scan runRow k limit stride b start)
    (hlt : z^k < limit) (n : ℕ) (hn : n < 2^b) (he : start + stride*n = z) :
    runRow z := by
  induction b generalizing start n with
  | zero =>
    have : n = 0 := by omega
    subst n
    simp only [mul_zero, add_zero] at he
    subst start
    change (limit.ble (z^k) || runRow z) = true at h
    rw [Bool.or_eq_true, Nat.ble_eq] at h
    exact h.resolve_left (by omega)
  | succ b ih =>
    change (limit.ble (start^k) ||
      (scan runRow k limit stride b start &&
       scan runRow k limit stride b (start + stride * 2^b))) = true at h
    have hstart : start^k < limit :=
      lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) _) hlt
    rw [Bool.or_eq_true, Nat.ble_eq, Bool.and_eq_true] at h
    obtain ⟨h₁,h₂⟩ := h.resolve_left (by omega)
    by_cases hn' : n < 2^b
    · exact ih h₁ n hn' he
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hn')
      rw [pow_succ] at hn
      rw [mul_add, ← add_assoc] at he
      exact ih h₂ d (by omega) he

private theorem batches_get {runRow : ℕ → ℕ → Bool} {ks : List ℕ} {limit b k z : ℕ}
    (h : Batches runRow ks limit b)
    (hk : k ∈ ks) (hz : 0 < z) (hlt : z^k < limit) : runRow k z := by
  unfold Batches at h
  obtain ⟨hbound,hscan⟩ := Bool.and_eq_true _ _ |>.mp <|
    List.all_eq_true.mp
      (split_get (n := (z-1)%(2^b)) h (Nat.zero_le _)
        (by rw [zero_add]; exact Nat.mod_lt _ (Nat.two_pow_pos b))) k hk
  have hz' : z < 2^15 :=
    lt_of_pow_lt_pow_left' k (lt_of_lt_of_le hlt (Nat.le_of_ble_eq_true hbound))
  apply scan_get hscan hlt ((z-1)/2^b)
  · exact lt_of_le_of_lt (Nat.div_le_self ..) (by omega)
  · have := Nat.mod_add_div (z-1) (2^b)
    omega

private theorem each_get {l : List ℕ} {f : ℕ → Prop} (h : Each l f)
    {x : ℕ} (hx : x ∈ l) : f x := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    change f a ∧ Each l f at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact ih h.2 hx

/-- Exclusion in a rectangle. Signed `y`, except nonnegative for j=4. -/
def Rect (i j k yLimit zLimit : ℕ) : Prop :=
  ∀ ⦃y : ℤ⦄ ⦃z : ℕ⦄, 0 < z → k ≠ 0 → (j = 4 → 0 ≤ y) →
    y.natAbs^j < yLimit → z^k < zLimit → ¬ Point i j (z^k) y

variable {i j k : ℕ}

private theorem job_rect {ks : List ℕ} {yLimit zLimit : ℕ}
    (h : Job i j ks yLimit zLimit) (hk : k ∈ ks) :
    Rect i j k yLimit zLimit := by
  intro y z hz hk' hsg hylt hzlt pt
  let r := bisect j yLimit 20 0
  let b := if j == 4 then 0 else r
  have hbound : yLimit ≤ (r+1)^j := Nat.le_of_ble_eq_true h.1
  have hy : y.natAbs < r+1 := lt_of_pow_lt_pow_left' j (lt_of_lt_of_le hylt hbound)
  have hy' : 0 ≤ y+b := by
    by_cases hj : j = 4
    · have := hsg hj
      omega
    · have : b = r := by simp [b, hj]
      omega
  have te : ((y+b).toNat : ℤ) - b = y := by omega
  have tc : (y+b).toNat < b+r+1 := by omega
  have hc := batches_get h.2 hk hz hzlt
  exact direct_ok hc hk' pt te tc

theorem rectFour
    (hi : i ∈ exps 4 73) (hj : j ∈ exps i 73) (hk : k ∈ exps (max j 5) 73) :
    Rect i j k (2^74) (2^74) :=
  job_rect (each_get (each_get verified.1 hi) hj) hk

theorem rectSeven
    (hj : j ∈ exps 7 103) (hk : k ∈ exps j 103) :
    Rect 3 j k (2^102) (2^102) :=
  job_rect (each_get verified.2.1 hj) hk

theorem rectFiveSmall (hk : k ∈ exps 7 103) :
    Rect 3 5 k (2^75) (2^102) :=
  job_rect verified.2.2.1 hk

theorem rectFiveLarge (hk : k ∈ exps 7 103) :
    Rect 3 5 k (2^129) (2^99) := by
  intro y z hz _ _ hylt hzlt pt
  have h : Wheel.check (z^k) := batches_get verified.2.2.2 hk hz hzlt
  have hy : y.natAbs < Wheel.M*3755 :=
    lt_of_pow_lt_pow_left' 5 (lt_of_lt_of_le hylt (by decide))
  exact Wheel.check_ok h pt hy.le

end OAI.NumberTheory.Beal.Pair.Ranges
