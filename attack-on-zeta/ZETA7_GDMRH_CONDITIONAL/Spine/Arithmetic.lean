import ZETA7_GDMRH_CONDITIONAL.Spine.CenteredSlice
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false
noncomputable section
open Set Filter Topology AttackOnZetaSeriousCandidateKGRH
open scoped Topology

namespace Zeta7GDMRH

private theorem termContinuous (L n : ℕ) : Continuous (fun σ : ℝ => primeTerm L n σ) := by
  by_cases hn : n = 0
  · subst n
    simpa [primeTerm, progressionPrimeWeight] using
      (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  · have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hpow : Continuous (fun σ : ℝ => (n : ℝ) ^ σ) :=
      continuous_iff_continuousAt.mpr fun σ => Real.continuousAt_const_rpow hnpos.ne'
    change Continuous (fun σ : ℝ => progressionPrimeWeight L n / (n : ℝ) ^ σ)
    exact continuous_const.div hpow (fun σ => (Real.rpow_pos_of_pos hnpos σ).ne')

theorem rationalValueContradictsBoundaryBound {k L : ℕ} (hL : 2 ≤ L)
    (r : ℚ) (hr : oddZeta k = (r : ℝ)) (hqL : r.den ∣ L)
    (B : ℝ) (hB : ∀ᶠ σ : ℝ in nhdsWithin 1 (Ioi 1),
      ‖rationalPhasePrimeSeries k L (oddZeta k) σ‖ ≤ B) : False := by
  have hphi : 0 < (L.totient : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < L))
  have hfinite (N : ℕ) : ∀ᶠ σ : ℝ in nhdsWithin 1 (Ioi 1),
      (L.totient : ℝ) * (∑ n ∈ Finset.range N, primeTerm L n σ) ≤ B := by
    filter_upwards [hB, self_mem_nhdsWithin] with σ hb hσ
    have hσ0 : 1 < σ := hσ
    have hc := rationalPhasePrimeSeries_collapse hL r hr hqL σ
    have hreal : (rationalPhasePrimeSeries k L (oddZeta k) σ).re =
        (L.totient : ℝ) * primeSeries L σ := by
      rw [hc]
      simp
    have hsum : (∑ n ∈ Finset.range N, primeTerm L n σ) ≤ primeSeries L σ :=
      (primeSeries_summable L hL σ hσ0).sum_le_tsum (Finset.range N)
        (fun n _ => primeTerm_nonneg_local L n σ)
    calc
      _ ≤ (L.totient : ℝ) * primeSeries L σ :=
        mul_le_mul_of_nonneg_left hsum hphi.le
      _ = (rationalPhasePrimeSeries k L (oddZeta k) σ).re := hreal.symm
      _ ≤ ‖rationalPhasePrimeSeries k L (oddZeta k) σ‖ := Complex.re_le_norm _
      _ ≤ B := hb
  have hcont (N : ℕ) : Continuous (fun σ : ℝ =>
      (L.totient : ℝ) * ∑ n ∈ Finset.range N, primeTerm L n σ) :=
    continuous_const.mul (continuous_finsetSum _ (fun n _ => termContinuous L n))
  have hpartial (N : ℕ) :
      (∑ n ∈ Finset.range N, progressionPrimeWeight L n / (n : ℝ)) ≤ B / (L.totient : ℝ) := by
    have ht : Tendsto (fun σ : ℝ =>
        (L.totient : ℝ) * ∑ n ∈ Finset.range N, primeTerm L n σ)
        (nhdsWithin 1 (Ioi 1))
        (𝓝 ((L.totient : ℝ) * ∑ n ∈ Finset.range N, primeTerm L n 1)) :=
      (hcont N).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim := le_of_tendsto ht (hfinite N)
    simp only [primeTerm, Real.rpow_one] at hlim
    apply (le_div_iff₀ hphi).mpr
    simpa only [mul_comm] using hlim
  have hdiv := progressionPrimePartialSums_tendsto_atTop L hL
  have hlarge : ∀ᶠ N : ℕ in atTop,
      B / (L.totient : ℝ) + 1 ≤
        ∑ n ∈ Finset.range N, progressionPrimeWeight L n / (n : ℝ) :=
    (tendsto_atTop.1 hdiv) (B / (L.totient : ℝ) + 1)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hlarge
  linarith [hpartial N, hN N le_rfl]

theorem zeta7_irrational_of_centeredDiskCofinal (h : CenteredPrimeDiskCofinalSeven) :
    Irrational (oddZeta 3) := by
  by_contra hnot
  obtain ⟨r, hr⟩ := exists_rat_of_not_irrational hnot
  let J := max 2 r.den
  obtain ⟨j, hj, hD⟩ := h J (le_max_left 2 r.den)
  obtain ⟨D⟩ := hD
  have hden_le : r.den ≤ j := le_trans (le_max_right 2 r.den) hj
  have hden : r.den ∣ j.factorial := Nat.dvd_factorial r.den_pos hden_le
  obtain ⟨B, hB⟩ := boundaryBound_of_centeredSlice D
  exact rationalValueContradictsBoundaryBound D.modulus_ge_two r hr hden B hB

end Zeta7GDMRH
