module

public import OAI.NumberTheory.Transcendence.Tensor.Dual.TransferSpec
import OAI.NumberTheory.Transcendence.Tensor.Dual.Packet
import OAI.NumberTheory.Transcendence.Tensor.Price.Basic
import OAI.NumberTheory.Transcendence.Tensor.Robust.TargetPrice
import OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPowerStep
import OAI.NumberTheory.Transcendence.Arith.Adelic.Often
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic

/-!
# Proof of one-step transfer

Use high multiplicity both at the transfer step and at final
separation. Key: the error directions that arise at active embeddings
belong to a controlled packet up to adding a multiple of the base.
-/

namespace OAI.NumberTheory.Transcendence.Tensor.Dual

open Real (exp)
open Arith Arith.Emb

variable {X : Type} {L : Layout Plane X} {B : ℝ} {n : ℕ}
    {f : (Fin n → X) → ℤ} {θ : ℝ}

lemma pow_le_exp {r : ℝ} (hr : 0 ≤ r) : (2 : ℝ)^r ≤ exp r := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), Real.exp_le_exp]
  have : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  simpa using mul_le_mul_of_nonneg_right this hr

lemma pow_neg_le_exp {r : ℝ} (hr : 0 ≤ r) : (2 : ℝ)^(-r) ≤ exp (-(r/2)) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), Real.exp_le_exp]
  have : 1/2 ≤ Real.log 2 := by linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)]
  linarith [mul_le_mul_of_nonneg_right this hr]

lemma saving_vanish [Fintype X] {Y : X → ℤ}
    (hy : ∀ x, |(Y x : ℝ)| ≤ 1)
    {p q H δ Q D F : ℝ}
    (hyp : TP L (fun x => Y x) p)
    (hwidth : Width L.supp 100)
    (hn : 0 < n) (hB : 0 ≤ B)
    (hD : (Fintype.card X : ℝ) ≤ exp D)
    (hf : ∀ i, |(f i : ℝ)| ≤ exp (F*n))
    (hsep : ∀ a b, Atom (TP L) (B+1) q a → Atom (TP L) (B+1) (p+100) b →
      PairVanishes f θ a b)
    (hθ : 0 ≤ θ) (hQ : 0 ≤ Q)
    (hcost : D + F + 4 + H < (θ/2)*(Q/2*δ))
    {T : X → qbar} (hT : Saving L B p q H δ Q T) :
    PairVanishes f (θ/2) (fun x => (T x : ℂ)) (fun x => Y x) := by
  have hfin := Set.finite_range T
  obtain ⟨k, hk, hmean, hk0, hkv⟩ :=
    hT.close.alloc none (algebraMap qbar ℂ) (by positivity : 0 ≤ Q / 2)
  have hH := (mean_logsAff hfin).trans_le hT.height
  refine (PairVanishes.step (b := fun x => (Y x : qbar)) (H := fun v => v.logsAff T) (θ' := θ)
    hn hD hf (light_logsAff hfin) hk hk0 (fun v i => ?_) (fun v i => ?_) (by nlinarith)
    fun v hv => ?_).map (algebraMap qbar ℂ)
  · exact (norm_cHom v _).trans_le (abv_le_exp_logsAff v hfin i)
  · refine (norm_cHom v _).trans_le ((abv_intCast_le v (a := 0) (by simpa using hy i)).trans ?_)
    simpa [arch] using logsAff_nonneg v hfin
  obtain ⟨hkQ, g, ⟨U, hU, hclose⟩, rfl⟩ := hkv v hv
  refine ⟨fun x => (g (T x) : ℂ) - U x, fun x => ?_, fun (t : ℂ) => ?_⟩
  · exact hkQ ▸ (hclose x).trans ((pow_neg_le_exp hQ).trans
      (Real.exp_le_exp.2 (by linarith [logsAff_nonneg (galois none (algebraMap qbar ℂ) g) hfin])))
  have hYp : (fun x => ((Y x : qbar) : ℂ)) ∈ packet L B p := Atom.mem_packet
    ⟨fun x => isIntegral_intCast _, fun σ x => by
      simpa using (hy x).trans (Real.one_le_rpow (by norm_num) hB),
      fun σ => hyp.congr fun x => by simp⟩
  have hYt := max_self p ▸
    add_mem_packet hYp (smul_mem_packet (galois_mem_packet hT.packet_mem g) t) hwidth
  have key : PairVanishes f θ U ((fun x => (Y x : ℂ)) + t • fun x => (g (T x) : ℂ)) := by
    refine PairVanishes.of_zcl_left hU ?_
    rintro _ ⟨a, ha, rfl⟩
    refine PairVanishes.of_zcl_right hYt ?_
    rintro _ ⟨b, hb, rfl⟩
    exact (hsep a b (ha.mono (by linarith) le_rfl) hb).map (algebraMap qbar ℂ)
  have : PairVanishes f θ (⇑((algebraMap qbar ℂ).comp ↑g) ∘ T - fun x => (g (T x) : ℂ) - U x)
      ((⇑((algebraMap qbar ℂ).comp ↑g) ∘ fun x => ((Y x : qbar))) +
        t • fun x => (g (T x) : ℂ) - U x) := by
    convert key.add_base (-t) using 1 <;> ext x <;> simp
    ring
  rw [cHom_galois]
  exact this

lemma transfer_rate {d g : ℝ} (hd : 1000 ≤ d) (hθ : 0 < θ) (hθ' : θ ≤ 1/4)
    (hrate : 10^4 * √θ * d ≤ g) :
    2 * (d+100) * θ + 400 * √θ ≤ g/2 := by
  have h : θ ≤ √θ := Real.le_sqrt_of_sq_le (by nlinarith)
  linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ d by linarith),
    mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg θ)]

lemma transfer_cost {h g : ℝ} (hB : 1000 ≤ B) (hh : 1000 ≤ h) (hg : 0 < g) (hg' : g ≤ 1) :
    B + 10^6 * (B+1) * (h+100)/g + 4 < 10^10 * B * h/g / 4 := by
  field_simp
  linarith [mul_le_mul_of_nonneg_right hB (show 0 ≤ h by linarith),
    mul_le_mul_of_nonneg_left hh (show 0 ≤ B by linarith),
    mul_le_mul_of_nonneg_left hg' (show 0 ≤ B by linarith)]

lemma target_int {Y : X → ℂ} {w : ℝ} (hY : IsTarget L Y w) :
    ∃ y : X → ℤ, (∀ x, |(y x : ℝ)| ≤ 1) ∧ (fun x => (y x : ℂ)) = Y := by
  classical
  refine ⟨fun x => if Y x = 0 then 0 else 1, fun x => ?_, funext fun x => ?_⟩
  all_goals rcases hY.zero_or_one x with h|h <;> simp [h]

public theorem Transfer.assemblyStep [Multiplicity] : Transfer where
  obstruction {X L Y w} hY hwidth {B h g d θ} hB hX hg hg' hd hdh hexp hθ hθ' hrate
      {H δ Q P} hH _ hQ hP hsaving href {U} hU hclose := by
    have := @Fintype.ofFinite X hY.finite
    obtain ⟨y, hy, rfl⟩ := target_int hY
    obtain ⟨n, ⟨f, hf, hne, hsep⟩, hn⟩ := ((Multiplicity.exists_sep hY hwidth (B := B + 1)
      (d := d + 100) (h := h + 100) (by linarith)
      (hX.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))) hg (by linarith)
      (by linarith) (by linarith) (fun T => (hexp T).mono (by linarith)) hθ.le (by linarith)
      (transfer_rate hd hθ hθ' hrate)).and (Filter.eventually_gt_atTop 0)).exists
    have hf' i := (hf i).trans (pow_le_exp (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg
      (by norm_num) (by linarith)) (by linarith)) hg.le) n.cast_nonneg))
    have hD : (Fintype.card X : ℝ) ≤ exp B :=
      Nat.card_eq_fintype_card (α := X) ▸ hX.trans (pow_le_exp (by linarith))
    have hc := transfer_cost (h := h) hB (by linarith) hg hg'
    have hv : PairVanishes f (θ/2) U (fun x => (y x : ℂ)) := by
      refine PairVanishes.of_zcl_left hU ?_
      rintro _ ⟨T, hT, rfl⟩
      exact saving_vanish hy (hY.tp.mono (by linarith)) hwidth hn (by linarith) hD hf'
        (fun a b ha hb => hsep a b ha (hb.mono le_rfl (by linarith))) hθ.le hQ
        (by linarith only [hc, hsaving, hH]) hT
    refine (PairVanishes.far (by simpa [sub_eq_add_neg] using hv.add_base (-1)) hn hD hf' (H := 0)
      (by simpa using hy) (by simpa [splitDot_zero] using hne) (by positivity : 0 ≤ P / 2)
      (by linarith only [hc, href])) fun x => (hclose x).trans ?_
    simpa using pow_neg_le_exp hP

end OAI.NumberTheory.Transcendence.Tensor.Dual
