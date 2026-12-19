import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.UniversalAnchors
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.AnchorRows
import Mathlib.Tactic.LinearCombination

/-!
# Recover a prescribed odd-zeta site from sums missing two coordinates

Only j > k, j ≠ n occur as inputs. Two rational scales give distinct
slopes. The BR schedule chooses the omissions independently of the
prescribed target. It makes no assertion about the rank of the sums.
-/

noncomputable section

namespace Secondgen.Admission.Anchored

open OZDIAsym.OddDensity

def coeff (k : ℕ) (t : ℚ) (j : ℕ) : ℚ :=
  ((2*j+2).choose (2*k+1) : ℚ) * t^(2*j+2)

def slope (k n : ℕ) (t : ℚ) : ℚ := coeff k t n / coeff k t k

def omitTerm (k n : ℕ) (t : ℚ) (j : ℕ) : ℝ :=
  if k < j ∧ j ≠ n then (coeff k t j : ℝ) * centered j else 0

def recovered (k n : ℕ) (t R : ℚ) : ℂ :=
  1 + (slope k n t : ℂ) +
    ((R : ℂ) - ((∑' j, omitTerm k n t j : ℝ) : ℂ)) / (coeff k t k : ℂ)

def tailTest (k n : ℕ) : Prop :=
  FreePair (recovered k n (1/2) (1/3^(2*k+2)))
    (recovered k n 1 ((1+1/2^(2*k+2))/2))

private theorem coeff_pos {k j : ℕ} (hj : k ≤ j) {t : ℚ} (ht : 0 < t) :
    0 < coeff k t j := by
  have hc : 0 < (2*j+2).choose (2*k+1) := Nat.choose_pos (by omega)
  unfold coeff
  positivity

theorem slope_ne {k n : ℕ} (h : k < n) : slope k n (1/2) ≠ slope k n 1 := by
  have h₁ := coeff_pos (k := k) le_rfl (show (0:ℚ) < 1/2 by norm_num)
  have h₂ := coeff_pos (k := k) le_rfl (show (0:ℚ) < 1 by norm_num)
  have h₃ := coeff_pos h.le (show (0:ℚ) < 1 by norm_num)
  have hpow : (1/2:ℚ)^(2*n+2) < (1/2:ℚ)^(2*k+2) :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hlt := mul_lt_mul_of_pos_left hpow (mul_pos h₃ h₂)
  intro he
  have he' := (div_eq_div_iff h₁.ne' h₂.ne').mp he
  simp only [coeff, one_pow, mul_one] at hlt he'
  exact hlt.ne (by linear_combination he')

theorem omit_sum {k n : ℕ} (h : k < n) {t R : ℚ}
    (hs : HasSum (fun j => (coeff k t j : ℝ) * centered j) (R : ℝ)) :
    HasSum (omitTerm k n t) ((R : ℝ) - (coeff k t k : ℝ) * centered k -
      (coeff k t n : ℝ) * centered n) := by
  refine ((hs.sub (hasSum_ite_eq k ((coeff k t k : ℝ) * centered k))).sub
    (hasSum_ite_eq n ((coeff k t n : ℝ) * centered n))).congr_fun ?_
  intro j
  rcases lt_trichotomy j k with hj | rfl | hj
  · have hz : (2*j+2).choose (2*k+1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [omitTerm, hj.not_gt, hj.ne, (hj.trans h).ne, coeff, hz]
  · simp [omitTerm, h.ne]
  · by_cases he : j = n
    · subst j
      simp [omitTerm, h.ne']
    · simp [omitTerm, hj, hj.ne', he]

theorem centered_Z (k : ℕ) : (centered k : ℂ) = Z k - 1 := by
  rw [centered_eq]
  simp [Z, zetaJet]

theorem recover_mix {k n : ℕ} (h : k < n) {t R : ℚ} (ht : 0 < t)
    (hs : HasSum (fun j => (coeff k t j : ℝ) * centered j) (R : ℝ)) :
    recovered k n t R = mix (Z k) (Z n) (slope k n t) := by
  have hc : (coeff k t k : ℂ) ≠ 0 := by
    exact_mod_cast (coeff_pos (k := k) le_rfl ht).ne'
  unfold recovered mix slope
  rw [(omit_sum h hs).tsum_eq]
  push_cast
  rw [centered_Z, centered_Z]
  field_simp
  ring

theorem tailTest_iff {k n : ℕ} (h : k < n) :
    tailTest k n ↔ FreePair (mix (Z k) (Z n) (slope k n (1/2)))
      (mix (Z k) (Z n) (slope k n 1)) := by
  have h₁ : HasSum (fun j => (coeff k (1/2) j : ℝ) * centered j)
      ((1/3^(2*k+2) : ℚ) : ℝ) := by
    simpa [coeff] using dyadic_centered k
  have h₂ : HasSum (fun j => (coeff k 1 j : ℝ) * centered j)
      (((1+1/2^(2*k+2))/2 : ℚ) : ℝ) := by
    simpa [coeff] using full_centered k
  unfold tailTest
  rw [recover_mix h (by norm_num) h₁, recover_mix h (by norm_num) h₂]

/-- Every pair of sufficiently late omissions works for every earlier k.
Only the schedule's existence uses CX_BR. -/
theorem fixed_iff_two_omissions (hBR : CX_BR) :
    ∃ σ : ℕ → ℕ, BRTraceSchedule σ ∧ ∃ L : ℕ,
      ∀ k i j : ℕ, L ≤ i → i < j → k < σ i →
        (OutsideQ (Z k) ↔ tailTest k (σ i) ∨ tailTest k (σ j)) := by
  obtain ⟨σ, s⟩ := cx_br_iff_trace_schedule.mp hBR
  obtain ⟨L, hL⟩ := universal_pair_test s
  refine ⟨σ, s, L, ?_⟩
  intro k i j hi hij hki
  have hkj := hki.trans (s.strictMono hij)
  rw [tailTest_iff hki, tailTest_iff hkj]
  exact hL i j hi hij _ _ _ _ _ (slope_ne hki) (slope_ne hkj)

/-- A single successful omission is sufficient without any rank input. -/
theorem outside_of_tailTest {k n : ℕ} (h : k < n) (ht : tailTest k n) :
    OutsideQ (Z k) :=
  outside_of_mix (slope_ne h) ((tailTest_iff h).mp ht)

#print axioms omit_sum
#print axioms recover_mix
#print axioms fixed_iff_two_omissions
#print axioms outside_of_tailTest

end Secondgen.Admission.Anchored

end
