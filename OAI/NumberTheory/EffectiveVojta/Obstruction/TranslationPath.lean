module

public import OAI.NumberTheory.EffectiveVojta.Obstruction.Padding
import OAI.NumberTheory.ABC.Decoder.Group
import OAI.NumberTheory.ABC.Transport.Match
import OAI.NumberTheory.ABC.Effective.Fold.SmallMasks
public import OAI.NumberTheory.EffectiveVojta.Obstruction.FoldableTransport
import OAI.NumberTheory.Transcendence.Arith.Scl
import OAI.NumberTheory.EffectiveVojta.Obstruction.TransportPath
import OAI.NumberTheory.EffectiveVojta.Obstruction.CongruenceCorrection
import OAI.NumberTheory.EffectiveVojta.Obstruction.SmallMasks
import OAI.NumberTheory.ABC.Transport.EvenFibers
import OAI.NumberTheory.ABC.Transport.BoxMain

section
-- merged from OAI.NumberTheory.EffectiveVojta.Obstruction.PaddedPath

/-!
# From encoded lists to padded lists

At the initial scale match each block of the padding list to its right
translate by the corresponding small mask. Correct the translated list
modulo `ℓ^s` to obtain its encoding. At the final scale, centrality of the
translation allows us to use the same matching permutation at every label.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open ABC.Effective.Fold (Tiny reduceHom_central)
open OAI.NumberTheory.ABC Decoder Transport Real

variable {P : ProbeParameters} {C : Setup P} {L : ℝ}
    (b : Pad C L)

attribute [local instance] s_ne_zero

/-- The label conditions in one channel. -/
structure Admissible (P : ProbeParameters) (y : Label P → ℤ) : Prop where
  star : |(y P.star : ℝ)| ≤ exp (3 * P.H / P.K)
  small : ∀ i, i ≠ P.star → |(y i : ℝ)| ≤ exp (span P 388)
  cong : ∀ i, i ≠ P.star → (P.prime i : ℤ)^P.s ∣ y P.star - y i

/-- The leakage bound is the sum of the matching and correction bounds. -/
def connFee (P : ProbeParameters) : ℝ :=
  delta P + delta P

private theorem Pad.start {x : Mask P} (hx : Tiny (span P 380) x) :
    CongruentTransport C (fun _ => b.mask) (fun i => b.enc i x)
      (connFee P) := by
  have hx' : FitsLabel (P := P) (fun _ => x) := fun _ _ => ⟨hx, rfl⟩
  exact (CongruentTransport.of_match C (b.match_small hx) (fun _ => id)).trans
    (b.to_enc (x := fun _ => x) hx')

variable (y : Label P → ℤ)

private theorem Pad.stop {x : Mask P} (hx : Tiny (span P 380) x)
    (h : FitsLabel (fun i => central P.s (y i) * x)) :
    CongruentTransport C (fun i => b.enc i (central P.s (y P.star) * x))
      (fun i j => central P.s (y i) * b.mask j) (connFee P) := by
  refine (b.of_enc (x := fun i => central P.s (y i) * x) h).trans (l' := delta P) ?_
  -- Uses centrality to match.
  have comm (i) (u : Mask P) :
      u * (central P.s (y i) * x) = central P.s (y i) * (u * x) := by
    rw [← mul_assoc, ← central_comm, mul_assoc]
  simp_rw [comm]
  exact CongruentTransport.of_match C (b.match_small hx).symm (fun i u => central P.s (y i) * u)

variable (hy : Admissible P y)
include hy

private lemma fits_central {x : Mask P} (hx : Tiny (span P 385) x) :
    FitsLabel (fun i => central P.s (y i) * x) := by
  intro i hi
  refine ⟨((Tiny.central (span_pos P _).le (hy.small i hi)).mul hx).mono
    (by scl unfold [span] only [scale_bounds P]), ?_⟩
  have he : (y P.star : ZMod (P.prime i ^ P.s)) = y i := by
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.natCast_pow]
    exact hy.cong i hi
  simp only [map_mul, reduceHom_central, he]

/-- Wrap a ride realizing a central translation to transport pads. -/
theorem Pad.wrap {J : Type} [Fintype J] {x : J → Mask P} (hx : ∀ j, Tiny (span P 385) (x j))
    {l : ℝ}
    (t : FoldableTransport C b.enc x (fun j => central P.s (y P.star) * x j) l) :
    CongruentTransport C (fun _ (j : J × b.I) => b.mask j.2)
      (fun i j => central P.s (y i) * b.mask j.2)
      (connFee P + l + connFee P) := by
  have hx' j : Tiny (span P 380) (x j) := (hx j).mono (by scl unfold [span] only [scale_bounds P])
  have path := FoldableTransport.forward t 1
  unfold encode at path
  simp only [one_mul] at path
  refine (CongruentTransport.trans ?_ path).trans ?_
  · exact CongruentTransport.batch fun j => b.start (x := x j) (hx' j)
  · exact CongruentTransport.batch fun j =>
      b.stop y (x := x j) (hx' j) (fits_central y hy (x := x j) (hx j))

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

end

/-!
# Central translation of the padding list

Expand from a small box to a scale where the target translation can
be realized by matching. Return along the translated boxes. The
connections to the padding list then give simultaneous central
translations respecting the helper congruences. All channels use
the same list, independent of the values to be translated.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC.Transport Expansion OAI.NumberTheory.ABC.Decoder Real

attribute [local instance] s_ne_zero

@[expose] public def translationBound (P : ProbeParameters) := exp (-(P.σ.S ^ 220))

variable {P : ProbeParameters}

/-- A mask list distributing uniformly over the given box (for the
pad scale), allowing simultaneous transport to the central translate
prescribed at each label. -/
public structure CentralTransport (C : Setup P) (L : ℝ) (e : ℕ) where
  I : Type
  [fin : Fintype I]
  [nonempty : Nonempty I]
  card : Fintype.card I ≤ C.q ^ e
  mask : I → Box P.s L
  even : EvenFibers mask
  trip (y) (hy : Admissible P y) :
    CongruentTransport C (fun _ i => (mask i).val)
      (fun a i => central P.s (y a) * (mask i).val) (translationBound P)

attribute [instance] CentralTransport.fin CentralTransport.nonempty

private lemma reach (P : ProbeParameters) :
    ∃ j : ℕ, Range P (level P.s (span P 387) j) ∧
      10 * P.H / P.K ≤ level P.s (span P 387) j := by
  have low : span P 387 ≤ 10 * P.H / P.K := by
    scl unfold [span] only [scale_bounds P, digit_lower_bound P, K_le P]
  obtain ⟨_, ⟨j, rfl⟩, hj, hj'⟩ := cross P (span_pos P 387) low
  exact ⟨j, ⟨low.trans hj, hj'.trans (le_of_eq (by ring))⟩, hj⟩

variable {C : Setup P} {L v : ℝ} {b : Pad C L} {e : ℕ}

private lemma budget (hv : Range P v) :
    connFee P + (costBound P v + strip P.s v + costBound P v) + connFee P ≤ translationBound P := by
  have hstrip : 0 < strip P.s v := exp_pos _
  scl unfold [connFee, delta, translationBound]
    only [scale_bounds P, costBound_pos P v, hv.admissible.2, hv.strip_le, hstrip]

private lemma via_path (hv : Range P v) (big : 10 * P.H / P.K ≤ v)
    (A : Arc b (span P 387) v (costBound P v) e) :
    Nonempty (CentralTransport C L (e + 3)) := by
  refine ⟨{
    I := A.I × b.I
    card := by
      rw [Fintype.card_prod, pow_add]
      exact Nat.mul_le_mul A.card b.card
    mask := b.box ∘ Prod.snd
    even := b.even.comp EvenFibers.snd
    trip := ?_ }⟩
  intro y hy
  have small := hy.star.trans (exp_le_exp.mpr (show _ ≤ v / 2 by
    scl only [scale_bounds P, digit_lower_bound P, big]))
  let u := central P.s (y P.star)
  have top : FoldableTransport C b.enc Box.val (fun w : Box P.s v => u * w.val) (strip P.s v) :=
    .of_match (boxTheorems.match_central (s_min P) hv.large _ small)
  have around :=
    (A.ride.trans (top.replicate A.even_right)).trans (A.ride.symm.leftTranslate u)
  exact (b.wrap y hy (x := fun i => (A.left i).val) (fun i => tiny_box P _) around).mono
    (budget hv)

/-- The path length depends only on the fixed parameters, so the index count
is bounded by a fixed power of `q`. -/
public theorem middle (P : ProbeParameters) {L : ℝ}
    (hL : span P 300 ≤ L) (hL' : L ≤ P.H) :
    ∃ e : ℕ, ∀ C : Setup P, Nonempty (CentralTransport C L e) := by
  obtain ⟨j, hv, big⟩ := reach P
  refine ⟨1 + 4*j + 3, fun C => ?_⟩
  obtain ⟨b⟩ := exists_pad C hL hL'
  obtain ⟨A⟩ := path b j hv
  exact via_path hv big A

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
