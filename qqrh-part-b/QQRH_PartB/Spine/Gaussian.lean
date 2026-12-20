import QQRH_PartB.Spine.Rounding
import RHRed.LocalCap

/-! The two analytic interfaces below have paper derivations in §§07 and 12.
    The project cap is applied at the sample scale, before any use of RH. -/

namespace QQRHPrimeRootArithmetic.PartB
open RHRed.Box
noncomputable section

def distanceTerm (z : ℂ) : ℝ := z.im ^ 2 - (z.re - 1 / 2) ^ 2

def xiWeight (z : ℂ) : ℝ := mult z / (4 + z.im ^ 2)

def boxSupport (T : ℝ) (s : Finset ℂ) : Prop :=
  ∀ z ∈ s, z ∈ zeros T ∧ 1 ≤ mult z

/-- Formal input M. The paired logarithmic derivative at one bounds
    every finite subsum. The sum uses analytic multiplicities. -/
def XiMass : Prop :=
  ∀ (T : ℝ) (s : Finset ℂ), boxSupport T s →
    (∑ z ∈ s, xiWeight z) ≤ 1 / 20

def modeBound (X t : ℝ) (z : ℂ) : ℝ :=
  mult z * (X ^ z.re / Real.sqrt X) / Real.exp (t * distanceTerm z)

/-- Formal input G. Truncate the absolutely convergent zero sum in (7.1)
    with tail at most 1/32. The formula error is at most 10/32.
    Off-line zeros are allowed, with their full real exponential growth. -/
def PrimeGaussian : Prop :=
  ∀ m : ℕ, 1024 ≤ m → ∀ h ∈ widths m, ∀ b : Bool,
    ∃ (T : ℝ) (s : Finset ℂ), boxSupport T s ∧
      |raw m h b| ≤ 11 / 32 +
        ∑ z ∈ s, modeBound (Real.exp (center m h b)) (heatTime h) z

private theorem scale_ge_four {m : ℕ} (hm : 1024 ≤ m) (h : ℕ) (b : Bool) :
    4 ≤ Real.exp (center m h b) := by
  have hm' : (1024 : ℝ) ≤ m := by exact_mod_cast hm
  have hsq : (3 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hy : (m : ℝ) ^ 2 ≤ center m h b := by
    cases b <;> simp [center, centerParam] <;>
      first | positivity | (apply le_add_of_nonneg_right; positivity)
  exact le_trans (by linarith : 4 ≤ center m h b + 1) (Real.add_one_le_exp _)

private theorem time_ge_eight {m h : ℕ} (hm : 1024 ≤ m) (hh : h ∈ widths m) :
    8 ≤ heatTime h := by
  have hnat : 4 * m ≤ h ^ 2 := (Finset.mem_filter.mp hh).2.2.1
  have hsq : (4 : ℝ) * m ≤ (h : ℝ) ^ 2 := by exact_mod_cast hnat
  have hm' : (1024 : ℝ) ≤ m := by exact_mod_cast hm
  unfold heatTime timeParam
  push_cast
  linarith

private theorem ordinate (M : XiMass) {T : ℝ} {z : ℂ}
    (hz : z ∈ zeros T) (hmul : 1 ≤ mult z) : 16 ≤ z.im ^ 2 := by
  have h := M T {z} (by
    intro w hw
    rw [Finset.mem_singleton] at hw
    subst w
    exact ⟨hz, hmul⟩)
  simp only [Finset.sum_singleton, xiWeight] at h
  have h' := (div_le_iff₀ (by positivity : 0 < 4 + z.im ^ 2)).mp h
  linarith

private theorem damping {T t : ℝ} {z : ℂ} (ht : 8 ≤ t)
    (hz : z ∈ zeros T) (hg : 16 ≤ z.im ^ 2) :
    4 * (4 + z.im ^ 2) ≤ Real.exp (t * distanceTerm z) := by
  have hd : (z.re - 1 / 2) ^ 2 ≤ 1 / 4 := by
    nlinarith [mul_nonneg hz.1.le (sub_nonneg.mpr hz.2.1.le)]
  have he : z.im ^ 2 - 1 / 4 ≤ distanceTerm z := by
    unfold distanceTerm
    linarith
  have hn : 0 ≤ distanceTerm z := by linarith
  apply le_trans _ (Real.add_one_le_exp _)
  linarith [mul_le_mul_of_nonneg_right ht hn]

theorem mode_le (M : XiMass) {X t T : ℝ} (hX : 4 ≤ X) (ht : 8 ≤ t)
    {z : ℂ} (hz : z ∈ zeros T) (hmul : 1 ≤ mult z) :
    modeBound X t z ≤ (1 / 2) * xiWeight z := by
  have hratio : X ^ z.re / Real.sqrt X ≤ 2 :=
    (div_le_iff₀ (Real.sqrt_pos.2 (by linarith : 0 < X))).mpr (cap hX hz)
  have hn := mult_nonneg z
  have hw : 0 ≤ xiWeight z := div_nonneg hn (by positivity : 0 ≤ 4 + z.im ^ 2)
  have hd := damping ht hz (ordinate M hz hmul)
  unfold modeBound
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  calc
    _ ≤ mult z * 2 := mul_le_mul_of_nonneg_left hratio hn
    _ = (1 / 2) * xiWeight z * (4 * (4 + z.im ^ 2)) := by
      have hp : 4 + z.im ^ 2 ≠ 0 := by positivity
      unfold xiWeight
      field_simp
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (mul_nonneg (by norm_num) hw)

theorem raw_le (M : XiMass) (G : PrimeGaussian) {m h : ℕ}
    (hm : 1024 ≤ m) (hh : h ∈ widths m) (b : Bool) :
    |raw m h b| ≤ 11 / 32 + 1 / 40 := by
  obtain ⟨T, s, hs, hraw⟩ := G m hm h hh b
  refine hraw.trans (add_le_add le_rfl ?_)
  calc
    _ ≤ ∑ z ∈ s, (1 / 2 : ℝ) * xiWeight z := by
      exact Finset.sum_le_sum fun z hz => mode_le M (scale_ge_four hm h b)
        (time_ge_eight hm hh) (hs z hz).1 (hs z hz).2
    _ ≤ 1 / 40 := by
      rw [← Finset.mul_sum]
      linarith [M T s hs]

theorem sample_le (R : TermRounding) (M : XiMass) (G : PrimeGaussian)
    {m h : ℕ} (hm : 1024 ≤ m) (hh : h ∈ widths m) (b : Bool) :
    |(sample m h b : ℝ)| ≤ (scale m : ℝ) * (2 / 5) := by
  have h₁ := rounding_le R hm hh b
  have hs : (0 : ℝ) ≤ scale m := Nat.cast_nonneg _
  have h₂ := mul_le_mul_of_nonneg_left (raw_le M G hm hh b) hs
  have h₃ := abs_add_le ((sample m h b : ℝ) - (scale m : ℝ) * raw m h b)
    ((scale m : ℝ) * raw m h b)
  rw [sub_add_cancel, abs_mul (scale m : ℝ), abs_of_nonneg hs] at h₃
  linarith only [h₁, h₂, h₃]

theorem score_zero (R : TermRounding) (M : XiMass) (G : PrimeGaussian)
    (m : ℕ) : score m = 0 := by
  by_cases hm : m < 1024
  · simp only [score, if_pos hm]
  apply score_eq_zero
  intro h hh b
  have he : |(sample m h b : ℝ)| ≤ (scale m : ℝ) :=
    (sample_le R M G (le_of_not_gt hm) hh b).trans
      (by linarith [show (0 : ℝ) ≤ scale m from Nat.cast_nonneg _])
  have hi : |sample m h b| ≤ (scale m : ℤ) := by exact_mod_cast he
  rw [← Int.natCast_natAbs] at hi
  exact_mod_cast hi

end
end QQRHPrimeRootArithmetic.PartB
