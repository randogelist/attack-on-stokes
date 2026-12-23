import PrimeRows
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section
namespace M149.Anchored
open MeasureTheory Real GPArithmetic.M40.RR Set DirichletCharacter
open scoped Classical

open Filter
open scoped Topology
-- Step formula adapted from URHO02Riesz.Spine.Recurrence, source 77cd6cc79.
theorem gamma_diff {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ Complex.Gammaℝ z := by
  have hi : DifferentiableAt ℂ (Complex.Gammaℝ)⁻¹ z :=
    Complex.differentiable_Gammaℝ_inv z
  have h := hi.inv (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hz))
  simpa only [inv_inv] using h

theorem gamma_slope_step {z : ℂ} (hz : 0 < z.re) :
    logDeriv Complex.Gammaℝ (z + 2) = logDeriv Complex.Gammaℝ z + 1 / z := by
  have hn : z ≠ 0 := fun h => by simp [h] at hz
  let c : ℂ := (2 : ℂ)⁻¹ * (Real.pi : ℂ)⁻¹
  have hc : c ≠ 0 :=
    mul_ne_zero (inv_ne_zero two_ne_zero)
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have he : (fun w : ℂ => Complex.Gammaℝ (w + 2)) =ᶠ[𝓝 z]
      fun w => (Complex.Gammaℝ w * w) * c := by
    filter_upwards [isOpen_compl_singleton.mem_nhds
      (show z ∈ ({0}ᶜ : Set ℂ) from hn)] with w hw
    rw [Complex.Gammaℝ_add_two (show w ≠ 0 from hw), div_eq_mul_inv, div_eq_mul_inv]
    unfold c
    ring
  have ht := (logDeriv_congr_nhds he).eq_of_nhds
  rw [logDeriv_mul_const (f := fun w => Complex.Gammaℝ w * w) z c hc,
    logDeriv_mul (f := Complex.Gammaℝ) (g := fun w => w) z (Complex.Gammaℝ_ne_zero_of_re_pos hz)
      hn (gamma_diff hz) differentiableAt_id, logDeriv_id'] at ht
  rw [logDeriv_apply, deriv_comp_add_const] at ht
  exact ht

theorem logpow {s c : ℂ} (hc : c ≠ 0) {f : ℂ → ℂ} {a : ℂ}
    (hf : HasDerivAt f a s) :
    logDeriv (fun z => c ^ f z) s = Complex.log c * a := by
  have hn := Complex.cpow_ne_zero_iff.mpr (Or.inl hc : c ≠ 0 ∨ f s = 0)
  rw [logDeriv_apply,(hf.const_cpow (Or.inl hc)).deriv]
  field_simp

theorem gamma_log {s : ℂ} (hs : 0 < s.re) :
    logDeriv Complex.Gammaℝ s =
      (Complex.digamma (s / 2) - Complex.log (Real.pi : ℂ))/2 := by
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hf : HasDerivAt (fun z => -z/2) (-1/2) s := (hasDerivAt_id' s).neg.div_const 2
  have hg : HasDerivAt (fun z => z/2) (1/2) s := (hasDerivAt_id' s).div_const 2
  have ha : DifferentiableAt ℂ Complex.Gamma (s/2) := by
    apply Complex.differentiableAt_Gamma
    intro m he
    have := congrArg Complex.re he
    norm_num [Complex.div_ofNat_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hn := Complex.Gammaℝ_ne_zero_of_re_pos hs
  rw [Complex.Gammaℝ_def] at hn
  change logDeriv (fun z : ℂ => (Real.pi : ℂ)^(-z/2) * (Complex.Gamma ∘ fun w : ℂ => w/2) z) s = _
  rw [logDeriv_mul (f := fun z : ℂ => (Real.pi : ℂ)^(-z/2))
    (g := Complex.Gamma ∘ fun w : ℂ => w/2) s (left_ne_zero_of_mul hn)
      (right_ne_zero_of_mul hn) (hf.const_cpow (.inl hp)).differentiableAt
      (ha.comp s hg.differentiableAt),
    logpow hp hf,logDeriv_comp (g := fun w : ℂ => w/2) ha hg.differentiableAt,
    hg.deriv,Complex.digamma_def]
  ring

def gam (s : ℝ) := (logDeriv Complex.Gammaℝ (s:ℂ)).re

theorem gam_step {s : ℝ} (hs : 0 < s) : gam (s+2) = gam s + 1/s := by
  unfold gam
  rw [Complex.ofReal_add, Complex.ofReal_ofNat, gamma_slope_step (by simpa)]
  simp

theorem gam_anchor : 2*gam 2 = -gammaConstant := by
  unfold gam gammaConstant
  rw [Real.hasDerivAt_Gamma_one.deriv,Complex.ofReal_ofNat,gamma_log (by norm_num),
    div_self (by norm_num),Complex.digamma_one,← Complex.ofReal_log Real.pi_pos.le]
  simp [Complex.div_ofNat_re]
  ring

theorem gam_odd : 2*gam 3 = -gammaConstant + 2 - 2*Real.log 2 := by
  rw [show (3:ℝ) = 1+2 by norm_num,gam_step (by norm_num)]
  unfold gam gammaConstant
  rw [Real.hasDerivAt_Gamma_one.deriv,Complex.ofReal_one,gamma_log (by norm_num),
    Complex.digamma_one_half,← Complex.ofReal_log Real.pi_pos.le,
    show Complex.log 2 = (Real.log 2 : ℝ) by rw [Complex.ofReal_log (by norm_num)]; norm_num]
  simp [Complex.div_ofNat_re]
  rw [show (Complex.log 2).re = Real.log 2 by
    simpa only [Complex.ofReal_ofNat, Complex.ofReal_re] using congrArg Complex.re (Complex.ofReal_log (show (0:ℝ) ≤ 2 by norm_num)).symm]
  ring

variable {q : ℕ} [NeZero q]
def oddBit (χ : DirichletCharacter ℂ q) : ℝ := if χ.Even then 0 else 1
def odds (q : ℕ) [NeZero q] := ∑ χ : DirichletCharacter ℂ q, oddBit χ
def evens (q : ℕ) [NeZero q] := (q.totient : ℝ) - odds q

theorem total_chars (q : ℕ) [NeZero q] :
    Fintype.card (DirichletCharacter ℂ q) = q.totient := by
  rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]

theorem odds_nonneg (q : ℕ) [NeZero q] : 0 ≤ odds q :=
  Finset.sum_nonneg fun χ _ => by unfold oddBit; split <;> norm_num

theorem evens_nonneg (q : ℕ) [NeZero q] : 0 ≤ evens q := by
  have he : odds q ≤ ∑ _χ : DirichletCharacter ℂ q, (1:ℝ) :=
    Finset.sum_le_sum fun χ _ => by unfold oddBit; split <;> norm_num
  simpa [evens,sub_nonneg,total_chars] using he

theorem parity (hq : 2 ≤ q) :
    (q.totient : ℝ) - 2*odds q = if q = 2 then (q.totient:ℝ) else 0 := by
  have he : (-1:ZMod q) = 1 ↔ q = 2 := by
    constructor
    · intro h
      by_contra hn
      have hh : (2:ZMod q) = 0 := by linear_combination -h
      have ht := congrArg ZMod.val (show ((2:ℕ) : ZMod q) = 0 by simpa using hh)
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega),ZMod.val_zero] at ht
      omega
    · rintro rfl; decide
  have ht := congrArg Complex.re (DirichletCharacter.sum_characters_eq ℂ (-1 : ZMod q))
  have hi (χ : DirichletCharacter ℂ q) : (χ (-1)).re = 1-2*oddBit χ := by
    rcases χ.even_or_odd with h|h
    · simp [oddBit,h,show χ (-1) = 1 from h]
    · simp [oddBit,h.not_even,show χ (-1) = -1 from h]; norm_num
  simp only [Complex.re_sum,he] at ht
  simp_rw [hi] at ht
  rw [Finset.sum_sub_distrib,← Finset.mul_sum] at ht
  simpa [odds,apply_ite Complex.re,total_chars] using ht

theorem induced_parity (χ : DirichletCharacter ℂ q) : χ.primitiveCharacter.Even ↔ χ.Even := by
  have he := χ.primitiveCharacter_apply_of_isCoprime (a := -1) (IsCoprime.neg_left isCoprime_one_left)
  simp only [Int.cast_neg,Int.cast_one] at he
  unfold DirichletCharacter.Even
  rw [he]

theorem induced_trivial (χ : DirichletCharacter ℂ q) : χ.primitiveCharacter = 1 ↔ χ = 1 := by
  rw [← changeLevel_eq_one_iff χ.conductor_dvd_level, χ.changeLevel_primitiveCharacter]

end M149.Anchored
end
