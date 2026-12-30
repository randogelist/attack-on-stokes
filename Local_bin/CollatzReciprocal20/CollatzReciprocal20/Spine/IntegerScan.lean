import CollatzReciprocal20.Spine.Scan

/-! A purely integral counting problem suffices for the scan.
The phase is represented on [0,D). The middle interval is closed at
both ends. Testing -z instead of z does not change this interval. -/

namespace CollatzRS20
open Finset
open scoped Real
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

noncomputable def scanTheta : ℝ := (1 + Real.cos (π/14))/2

theorem scanTheta_bounds : 0 ≤ scanTheta ∧ scanTheta < 1 := by
  have hp := Real.pi_pos
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := π/14)
    le_rfl (by linarith) (by linarith)
  rw [Real.cos_zero] at h
  have hlo := Real.neg_one_le_cos (π/14)
  unfold scanTheta
  constructor <;> linarith

private theorem phase_norm_real (y : ℝ) :
    ‖1 + Complex.exp (2 * (y : ℂ) * Complex.I)‖ = 2 * |Real.cos y| := by
  have he : Complex.exp ((y : ℂ) * Complex.I) +
      Complex.exp (((-y : ℝ) : ℂ) * Complex.I) = 2 * (Real.cos y : ℂ) := by
    rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg]
    ring
  have hh : 1 + Complex.exp (2 * (y : ℂ) * Complex.I) =
      Complex.exp ((y : ℂ) * Complex.I) * (2 * (Real.cos y : ℂ)) := by
    rw [← he, mul_add, ← Complex.exp_add, ← Complex.exp_add, Complex.ofReal_neg,
      show (y:ℂ)*Complex.I + -(y : ℂ) * Complex.I = 0 by ring,
      show (y:ℂ)*Complex.I + (y : ℂ) * Complex.I = 2*(y : ℂ) * Complex.I by ring,
      Complex.exp_zero, add_comm]
  rw [hh, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs]

private theorem middle_bound {D : ℕ} [NeZero D] (z : ZMod D)
    (hl : D ≤ 14*z.val) (hu : 14*z.val ≤ 13*D) :
    ‖1 + ZMod.stdAddChar z‖ ≤ 2 * Real.cos (π/14) := by
  let y : ℝ := π * (z.val : ℝ) / D
  have hd : 0 < (D : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hlo : π/14 ≤ y := by
    apply (le_div_iff₀ hd).mpr
    have hh : (D : ℝ) ≤ 14*z.val := by exact_mod_cast hl
    linarith only [mul_le_mul_of_nonneg_left hh Real.pi_pos.le]
  have hup : y ≤ π - π/14 := by
    apply (div_le_iff₀ hd).mpr
    have hh : 14*(z.val : ℝ) ≤ 13*D := by exact_mod_cast hu
    linarith only [mul_le_mul_of_nonneg_left hh Real.pi_pos.le]
  have hc : |Real.cos y| ≤ Real.cos (π/14) := by
    have hp := Real.pi_pos
    refine abs_le.mpr ⟨?_, Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hlo⟩
    rw [← Real.cos_pi_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hup
  have he : ZMod.stdAddChar z = Complex.exp (2 * (y : ℂ) * Complex.I) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    apply congrArg Complex.exp
    dsimp only [y]
    push_cast
    ring
  rw [he, phase_norm_real]
  exact mul_le_mul_of_nonneg_left hc (by norm_num)

theorem middleHit_le {D : ℕ} [NeZero D] (a : ℕ) (x : ℕ × ℕ) :
    middleHit D a x ≤ pairHits scanTheta (a : ZMod D) x := by
  unfold middleHit
  split
  · rename_i h
    let k : ZMod D := a
    have hnorm : ‖1 + pairPhase (2*(x.1-1)) x.2 k‖ ≤ 2 * Real.cos (π/14) :=
      middle_bound (-((↑(x.2 * 2^(2*(x.1-1))) : ZMod D) * k)) h.1 h.2
    have hs : (∑ b : Fin 3, pairWeight k x b) ≤ scanTheta := by
      rw [Fin.sum_univ_three]
      simp only [pairWeight, if_neg (by decide : (0 : Fin 3) ≠ 1),
        if_pos (show (1:Fin 3) = 1 from rfl), if_neg (by decide : (2 : Fin 3) ≠ 1), scanTheta]
      linarith only [hnorm]
    unfold pairHits
    rw [if_pos hs]
  · exact Nat.zero_le _

theorem shortfall_bound {D : ℕ} [NeZero D] (a d M L : ℕ) (x : ℕ × ℕ) (h : M ≤ L) :
    (4 : ℝ)^d * bxmScan pairNext pairProbability (pairHits scanTheta (a : ZMod D))
      (fun j => if j = 0 then 0 else 1) d M x ≤ (shortfall D a d L x : ℝ) := by
  induction d generalizing x M L with
  | zero =>
    simp only [bxmScan, shortfall, pow_zero, one_mul]
    split_ifs <;> first | omega | norm_num
  | succ d ih =>
    rw [bxmScan, shortfall, Nat.cast_sum, mul_sum]
    refine sum_le_sum ?_
    intro b _
    let j := M - pairHits scanTheta (a : ZMod D) x
    let l := L - middleHit D a x
    have hj : j ≤ l := by
      have := middleHit_le (D := D) a x
      dsimp only [j,l]
      omega
    have hc := ih j l (pairNext x b) hj
    have hw : 4 * pairProbability x b = ((if b = 1 then 2 else 1 : ℕ) : ℝ) := by
      by_cases hb : b = 1 <;> norm_num [pairProbability, hb]
    rw [Nat.cast_mul, ← hw, pow_succ]
    have hn : 0 ≤ pairProbability x b := by unfold pairProbability; split <;> norm_num
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 4 * pairProbability x b))
    dsimp only [j]
    ring

theorem pair_scarcity_of_integer (h : IntegerScarcity) : PairScarcity := by
  refine ⟨scanTheta,scanTheta_bounds.1,scanTheta_bounds.2,?_⟩
  intro M ε hε
  obtain ⟨K,hK⟩ := exists_nat_gt (1/ε)
  have hk : 1 < (K : ℝ)*ε := (div_lt_iff₀ hε).mp hK
  have hp : (0 : ℝ) < K := lt_trans (by positivity) hK
  obtain ⟨R,hR⟩ := h M K
  refine ⟨R,?_⟩
  intro r hr a ha
  have hb : (4 : ℝ)^(9*r/10) * missProbability r a M scanTheta ≤ (shortCount r a M : ℝ) :=
    shortfall_bound (D := 3 * 3^r) a (9*r/10) M M (9*r/10,1) le_rfl
  have hc : (K : ℝ) * (shortCount r a M : ℝ) ≤ (4 : ℝ)^(9*r/10) := by
    exact_mod_cast hR r hr a ha
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < K * (4 : ℝ)^(9*r/10) by positivity)
  calc
    _ = (K:ℝ) * (4^(9*r/10) * missProbability r a M scanTheta) := by ring
    _ ≤ (K:ℝ) * (shortCount r a M : ℝ) := mul_le_mul_of_nonneg_left hb hp.le
    _ ≤ (4 : ℝ)^(9*r/10) := hc
    _ ≤ (4 : ℝ)^(9*r/10) * ((K:ℝ) * ε) := le_mul_of_one_le_right (by positivity) hk.le
    _ = _ := by ring

end CollatzRS20
