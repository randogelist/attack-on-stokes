import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CofinalCertificates.Spine.Monomial
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CofinalCertificates.Spine.UnitInterval
import Mathlib.Topology.MetricSpace.Cauchy

/-! # Completion of the polynomial transform in the coefficient space -/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

open Filter
open scoped Topology

theorem polySeq_energy (p : ℕ →₀ ℝ) :
    HasSum (fun k => ‖(polySeq p k : ℂ)‖ ^ 2)
      (∫ t in (0 : ℝ)..1, (polyVal p t) ^ 2) := by
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using poly_isometry p

def polyVector (p : ℕ →₀ ℝ) : CoeffSpace :=
  ofSequence (fun k => (polySeq p k : ℂ)) (polySeq_energy p).summable

@[simp] theorem polyVector_apply (p : ℕ →₀ ℝ) (k : ℕ) :
    polyVector p k = (polySeq p k : ℂ) := rfl

theorem polyVector_norm (p : ℕ →₀ ℝ) :
    ‖polyVector p‖ ^ 2 = ∫ t in (0 : ℝ)..1, (polyVal p t) ^ 2 :=
  (coeff_norm (polyVector p)).unique (polySeq_energy p)

theorem polyVector_sub (p q : ℕ →₀ ℝ) :
    polyVector (p - q) = polyVector p - polyVector q := by
  apply lp.ext
  funext k
  change (polySeq (p - q) k : ℂ) = (polySeq p k : ℂ) - (polySeq q k : ℂ)
  rw [polySeq_sub, Complex.ofReal_sub]

theorem polyVector_distance (p q : ℕ →₀ ℝ) :
    dist (polyVector p) (polyVector q) ^ 2 =
      ∫ t in (0 : ℝ)..1, (polyVal p t - polyVal q t) ^ 2 := by
  rw [dist_eq_norm, ← polyVector_sub, polyVector_norm]
  simp_rw [polyVal_sub]

/-- The polynomial Cauchy estimate gives a norm limit, before any identification
of individual Taylor coefficients. -/
theorem polyVector_limit (p : ℕ → (ℕ →₀ ℝ))
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ j ≥ i,
      (∫ t in (0 : ℝ)..1, (polyVal (p j) t - polyVal (p i) t) ^ 2) ≤ ε) :
    ∃ v : CoeffSpace, Tendsto (fun i => polyVector (p i)) atTop (𝓝 v) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  have hp : 0 < ε ^ 2 := pow_pos hε 2
  obtain ⟨i, hi⟩ := (hc (ε ^ 2 / 2) (half_pos hp)).exists
  refine ⟨i, fun j hij => ?_⟩
  have hd := (hi j hij).trans_lt (half_lt_self hp)
  rw [← polyVector_distance] at hd
  exact lt_of_not_ge fun h => (not_le_of_gt hd) (pow_le_pow_left₀ hε.le h 2)

/-- Coordinate identification and convergence of the scalar integrals determine
the exact energy. The initial coefficient contributes one separately. -/
theorem baseEnergy_of_polynomials (p : ℕ → (ℕ →₀ ℝ))
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ j ≥ i,
      (∫ t in (0 : ℝ)..1, (polyVal (p j) t - polyVal (p i) t) ^ 2) ≤ ε)
    (hid : ∀ n : ℕ, Tendsto (fun i => (polySeq (p i) n : ℂ)) atTop
      (𝓝 (-baseCoeff (n + 1))))
    (hval : Tendsto (fun j => ∫ t in (0 : ℝ)..1, (polyVal (p j) t) ^ 2)
      atTop (𝓝 (∫ t in (0 : ℝ)..1, (fractInv t) ^ 2))) :
    BaseEnergy exactMass := by
  obtain ⟨v, hv⟩ := polyVector_limit p hc
  have hcoord (n : ℕ) : v n = -baseCoeff (n + 1) := by
    have he : Continuous (fun w : CoeffSpace => w n) :=
      (lp.lipschitzWith_one_eval (E := fun _ : ℕ => ℂ) 2 n).continuous
    have ht : Tendsto (fun i => (polySeq (p i) n : ℂ)) atTop (𝓝 (v n)) :=
      (he.tendsto v).comp hv
    exact tendsto_nhds_unique ht (hid n)
  have hnorm : ‖v‖ ^ 2 = ∫ t in (0 : ℝ)..1, (fractInv t) ^ 2 := by
    apply tendsto_nhds_unique (hv.norm.pow 2)
    exact hval.congr' (Eventually.of_forall fun i => (polyVector_norm (p i)).symm)
  unfold BaseEnergy
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, baseCoeff_zero, norm_one,
    one_pow, ← fractInv_energy, add_sub_cancel_left, ← hnorm]
  simpa only [hcoord, norm_neg] using coeff_norm v

end PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

end
