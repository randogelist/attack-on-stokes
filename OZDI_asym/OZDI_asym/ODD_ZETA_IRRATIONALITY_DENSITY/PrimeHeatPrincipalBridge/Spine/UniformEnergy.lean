import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.Spine.Prefixes
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.Spine.CoeffUnique
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Exact identification of the Taylor error with every residual witness.
The coefficient comparison is internal to the disk. Boundary values, Hardy
factorization, the Gram matrix and its realization play no role here. -/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge

open Filter

theorem cayley_on_disk {z : ℂ} (hz : ‖z‖ < 1) :
    1/2 < (cayley z).re ∧ (cayley z - 1) / cayley z = z := by
  have hn : 1 - z ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he, norm_one] at hz
    exact (lt_irrefl _ hz)
  constructor
  · have hs : Complex.normSq z < 1 := by
      rw [← Complex.sq_norm]
      have ht := mul_pos (sub_pos.mpr hz)
        (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg z))
      nlinarith only [ht]
    rw [cayley, Complex.inv_re, lt_div_iff₀ (Complex.normSq_pos.mpr hn),
      Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im]
    rw [Complex.normSq_apply] at hs
    nlinarith only [hs]
  · rw [cayley, sub_div, div_self (inv_ne_zero hn), one_div, inv_inv, sub_sub_cancel]

variable {N : ℕ} {q : Fin N → ℝ} {E B : ℝ}

/-- The half-plane series in Residual determines all Taylor coefficients. -/
theorem residual_iff_energy :
    Residual q E ↔ HasSum (fun n => ‖errorCoeff q n‖^2) E := by
  constructor
  · rintro ⟨c, he, hv⟩
    have hc : c = errorCoeff q := by
      apply coeff_unique (f := errorFunction q)
      · intro z hz
        obtain ⟨hs, hback⟩ := cayley_on_disk hz
        have h := hv (cayley z) hs
        rw [← diskProfile_eq hs, hback] at h
        exact h
      · exact fun _ hz => error_hasSum q hz
    rwa [← hc]
  · intro he
    refine ⟨errorCoeff q, he, ?_⟩
    intro s hs
    have h := error_hasSum q (disk_norm_lt_one hs)
    rw [errorFunction, diskProfile_eq hs] at h
    exact h

theorem Residual.unique (h : Residual q E) (h' : Residual q B) : E = B :=
  (residual_iff_energy.mp h).unique (residual_iff_energy.mp h')

theorem Residual.nonneg (h : Residual q E) : 0 ≤ E := by
  have hs := residual_iff_energy.mp h
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hs.tendsto_sum_nat
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem Residual.prefix_le (h : Residual q E) (hb : E ≤ B) : PrefixBound q B := by
  intro M
  exact (sum_le_hasSum (Finset.range M) (fun _ _ => sq_nonneg _)
    (residual_iff_energy.mp h)).trans hb

theorem prefixBound_iff_residual :
    PrefixBound q B ↔ ∃ E : ℝ, Residual q E ∧ E ≤ B := by
  constructor
  · intro h
    have hs : Summable (fun n => ‖errorCoeff q n‖^2) :=
      summable_of_sum_range_le (fun _ => sq_nonneg _) h
    exact ⟨_, residual_iff_energy.mpr hs.hasSum,
      le_of_tendsto' hs.hasSum.tendsto_sum_nat h⟩
  · rintro ⟨E, h, hle⟩
    exact h.prefix_le hle

theorem smallPrefixes_iff_smallHardy : SmallPrefixes ↔ SmallHardy := by
  constructor
  · intro h ε hε
    obtain ⟨n, x, hx⟩ := h (ε/2) (half_pos hε)
    obtain ⟨e, he, hle⟩ := prefixBound_iff_residual.mp hx
    exact ⟨n, x, e, he, hle.trans_lt (half_lt_self hε)⟩
  · intro h ε hε
    obtain ⟨n, x, e, he, hlt⟩ := h ε hε
    exact ⟨n, x, he.prefix_le hlt.le⟩

end PrimeRadialHeatIsometry.PrincipalBridge

end
