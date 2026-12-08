import MasterPackage.GenuineHerglotzData

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.IndependentPoissonResidueEdges

/-! SOURCE PREPARED / UNCOMPILED.
Interior Cauchy sampling recovers discrete positive masses with a uniform
quadratic leakage bound. Infinite atomic realization and normalization of
the project's raw moments remain separate obligations. -/

def cauchyAtom (n : ℕ) (z : ℂ) : ℂ :=
  ((n : ℂ) - z)⁻¹

def poissonKernel (m n : ℕ) (y : ℝ) : ℝ :=
  y ^ 2 / (((n : ℝ) - (m : ℝ)) ^ 2 + y ^ 2)

def finiteCauchyProfile (s : Finset ℕ) (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑ n ∈ s, (a n : ℂ) * cauchyAtom n z

def poissonProbe (s : Finset ℕ) (a : ℕ → ℝ) (m : ℕ) (y : ℝ) : ℝ :=
  ∑ n ∈ s, a n * poissonKernel m n y

theorem cauchyAtom_im_nonneg (n : ℕ) {z : ℂ} (hz : 0 < z.im) :
    0 ≤ (cauchyAtom n z).im := by
  have heq : (cauchyAtom n z).im =
      z.im / Complex.normSq ((n : ℂ) - z) := by
    simp [cauchyAtom, Complex.inv_im]
  rw [heq]
  exact div_nonneg hz.le (Complex.normSq_nonneg _)

theorem cauchyAtom_poisson_readout (m n : ℕ) (y : ℝ) :
    y * (cauchyAtom n (Complex.mk (m : ℝ) y)).im =
      poissonKernel m n y := by
  have heq : (cauchyAtom n (Complex.mk (m : ℝ) y)).im =
      y / (((n : ℝ) - (m : ℝ)) ^ 2 + y ^ 2) := by
    simp [cauchyAtom, Complex.inv_im, Complex.normSq_apply, pow_two]
  rw [heq, poissonKernel, ← mul_div_assoc]
  ring

theorem FINITE_CAUCHY_PROFILE_POISSON_READOUT
    (s : Finset ℕ) (a : ℕ → ℝ) (m : ℕ) (y : ℝ) :
    y * (finiteCauchyProfile s a (Complex.mk (m : ℝ) y)).im =
      poissonProbe s a m y := by
  unfold finiteCauchyProfile poissonProbe
  simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _hn
  rw [← cauchyAtom_poisson_readout m n y]
  ring

theorem poissonKernel_nonneg (m n : ℕ) (y : ℝ) :
    0 ≤ poissonKernel m n y := by
  unfold poissonKernel
  positivity

theorem poissonKernel_diag (m : ℕ) {y : ℝ} (hy : 0 < y) :
    poissonKernel m m y = 1 := by
  unfold poissonKernel
  simp [hy.ne']

theorem integerSites_square_sep {m n : ℕ} (h : n ≠ m) :
    1 ≤ ((n : ℝ) - (m : ℝ)) ^ 2 := by
  rcases lt_or_gt_of_ne h with hnm | hmn
  · have h : (n : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast (show n + 1 ≤ m by omega)
    have hmul := mul_nonneg
      (show 0 ≤ (m : ℝ) - (n : ℝ) - 1 by linarith)
      (show 0 ≤ (m : ℝ) - (n : ℝ) + 1 by linarith)
    nlinarith
  · have h : (m : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast (show m + 1 ≤ n by omega)
    have hmul := mul_nonneg
      (show 0 ≤ (n : ℝ) - (m : ℝ) - 1 by linarith)
      (show 0 ≤ (n : ℝ) - (m : ℝ) + 1 by linarith)
    nlinarith

theorem poissonKernel_offdiag_le {m n : ℕ} (h : n ≠ m) (y : ℝ) :
    poissonKernel m n y ≤ y ^ 2 := by
  have hs := integerSites_square_sep h
  have hd : 0 < ((n : ℝ) - (m : ℝ)) ^ 2 + y ^ 2 := by
    linarith [sq_nonneg y]
  unfold poissonKernel
  apply (div_le_iff₀ hd).mpr
  have hh : 1 ≤ ((n : ℝ) - (m : ℝ)) ^ 2 + y ^ 2 := by
    linarith [sq_nonneg y]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hh (sq_nonneg y)

/-- The leakage bound is independent of the number of atoms. -/
theorem FINITE_POISSON_RESIDUE_LEAKAGE
    (s : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (m : ℕ) (hm : m ∈ s) {B y : ℝ}
    (hB : (∑ n ∈ s, a n) ≤ B) (hy : 0 < y) :
    0 ≤ poissonProbe s a m y - a m ∧
      poissonProbe s a m y - a m ≤ y ^ 2 * B := by
  classical
  have hsplit :
      (∑ n ∈ s.erase m, a n * poissonKernel m n y) +
        a m * poissonKernel m m y = poissonProbe s a m y :=
    Finset.sum_erase_add s (fun n => a n * poissonKernel m n y) hm
  rw [poissonKernel_diag m hy, mul_one] at hsplit
  have h0 : 0 ≤ ∑ n ∈ s.erase m, a n * poissonKernel m n y :=
    Finset.sum_nonneg (fun n _ => mul_nonneg (ha n) (poissonKernel_nonneg m n y))
  have hsum : (∑ n ∈ s.erase m, a n) ≤ B :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun n _ _ => ha n)).trans hB
  have hle : (∑ n ∈ s.erase m, a n * poissonKernel m n y) ≤ y ^ 2 * B := by
    calc
      _ ≤ ∑ n ∈ s.erase m, y ^ 2 * a n := by
        apply Finset.sum_le_sum
        intro n hn
        rw [mul_comm (y ^ 2) (a n)]
        exact mul_le_mul_of_nonneg_left
          (poissonKernel_offdiag_le (Finset.mem_erase.mp hn).1 y) (ha n)
      _ = y ^ 2 * (∑ n ∈ s.erase m, a n) := by rw [Finset.mul_sum]
      _ ≤ y ^ 2 * B := mul_le_mul_of_nonneg_left hsum (sq_nonneg y)
  constructor <;> linarith

/-- Interior convergence and uniformly accurate residue recovery imply
coordinate convergence. No sampling at a real boundary point is required. -/
theorem COORDINATE_CONVERGENCE_OF_INTERIOR_PROBES
    (a : ℕ → ℝ) (b : ℝ) (F : ℕ → ℝ → ℝ) (G : ℝ → ℝ)
    (hRecover : ∀ ε : ℝ, 0 < ε → ∃ y : ℝ, 0 < y ∧
      (∀ r : ℕ, dist (a r) (F r y) < ε) ∧ dist (G y) b < ε)
    (hProbe : ∀ y : ℝ, 0 < y →
      Tendsto (fun r : ℕ => F r y) atTop (𝓝 (G y))) :
    Tendsto a atTop (𝓝 b) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have he : 0 < ε / 3 := by linarith
  obtain ⟨y, hy, ha, hb⟩ := hRecover (ε / 3) he
  obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp (hProbe y hy)) (ε / 3) he
  refine ⟨R, ?_⟩
  intro r hr
  have t1 := dist_triangle (a r) (F r y) b
  have t2 := dist_triangle (F r y) (G y) b
  linarith [ha r, hR r hr]

/-- Finite positive atomic tower: genuine interior Cauchy samples determine
convergence of each marked mass. -/
theorem FINITE_CAUCHY_CONVERGENCE_TO_COORDINATE
    (s : Finset ℕ) (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ)
    (ha : ∀ r n, 0 ≤ a r n) (hb : ∀ n, 0 ≤ b n)
    (m : ℕ) (hm : m ∈ s) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ r, (∑ n ∈ s, a r n) ≤ B)
    (hBt : (∑ n ∈ s, b n) ≤ B)
    (h : ∀ y : ℝ, 0 < y →
      Tendsto (fun r : ℕ => finiteCauchyProfile s (a r)
        (Complex.mk (m : ℝ) y)) atTop
        (𝓝 (finiteCauchyProfile s b (Complex.mk (m : ℝ) y)))) :
    Tendsto (fun r : ℕ => a r m) atTop (𝓝 (b m)) := by
  apply COORDINATE_CONVERGENCE_OF_INTERIOR_PROBES
    (fun r => a r m) (b m)
    (fun r y => poissonProbe s (a r) m y)
    (fun y => poissonProbe s b m y)
  · intro ε hε
    let y : ℝ := min 1 (ε / (2 * (B + 1)))
    have hd : 0 < 2 * (B + 1) := by linarith
    have hy : 0 < y := lt_min zero_lt_one (div_pos hε hd)
    have hy1 : y ≤ 1 := min_le_left _ _
    have hy2 : y ≤ ε / (2 * (B + 1)) := min_le_right _ _
    have hsq : y ^ 2 ≤ y := by
      nlinarith [mul_nonneg hy.le (sub_nonneg.mpr hy1)]
    have hsmall : y ^ 2 * B < ε := by
      have hh := (le_div_iff₀ hd).mp hy2
      have hmul := mul_le_mul_of_nonneg_right hsq hB0
      nlinarith
    refine ⟨y, hy, ?_, ?_⟩
    · intro r
      obtain ⟨h0, hu⟩ := FINITE_POISSON_RESIDUE_LEAKAGE s (a r)
        (ha r) m hm (hB r) hy
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg h0]
      exact hu.trans_lt hsmall
    · obtain ⟨h0, hu⟩ := FINITE_POISSON_RESIDUE_LEAKAGE s b hb m hm hBt hy
      rw [Real.dist_eq, abs_of_nonneg h0]
      exact hu.trans_lt hsmall
  · intro y hy
    have hi := (Complex.continuous_im.tendsto
      (finiteCauchyProfile s b (Complex.mk (m : ℝ) y))).comp (h y hy)
    have hc : Tendsto (fun _ : ℕ => y) atTop (𝓝 y) := tendsto_const_nhds
    simpa only [Function.comp_def, FINITE_CAUCHY_PROFILE_POISSON_READOUT] using hc.mul hi

#print axioms FINITE_CAUCHY_PROFILE_POISSON_READOUT
#print axioms FINITE_POISSON_RESIDUE_LEAKAGE
#print axioms COORDINATE_CONVERGENCE_OF_INTERIOR_PROBES
#print axioms FINITE_CAUCHY_CONVERGENCE_TO_COORDINATE

end MasterPackage.IndependentPoissonResidueEdges
