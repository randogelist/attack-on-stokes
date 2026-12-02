
import Spine.Bridges.StokesSpectrum
import Mathlib.MeasureTheory.Integral.MeanInequalities

namespace AttackOnStokes.Bridges.SpectralInterpolation

open MeasureTheory Set FourierTrace StokesSpectrum
open scoped ENNReal InnerProductSpace Interval
noncomputable section

variable {d : ℕ} {α : Type*} [MeasurableSpace α] (M : Model d α)

/-- From unitary coordinates at order s+1 to coordinates at order s+1/2. -/
def half : Symbol M where
  g ξ := M.m ξ ^ (-(1/4:ℝ))
  mem := memLp_top_of_bound (M.meas.pow_const _).aestronglyMeasurable 1 (.of_forall fun ξ => by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (M.one_le ξ)) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (M.one_le ξ) (by norm_num))
  even ξ := by rw [M.even]

abbrev middle := multiplier M (half M)

theorem read_middle (s : ℝ) (u : H M) :
    coefficients M (s+1/2) (middle M u) =ᵐ[M.μ] coefficients M (s+1) u := by
  filter_upwards [multiplier_ae M (half M) u] with ξ h
  unfold coefficients; rw [h,smul_smul]
  dsimp only [half]; rw [← Real.rpow_add (zero_lt_one.trans_le (M.one_le ξ))]
  congr 2; ring

/-- Exact interpolation of adjacent Fourier orders with constant one.
It is valid for both lattice metrics and for real, including half-integer, s. -/
theorem square_middle (u : H M) : ‖middle M u‖^2 ≤ ‖J M u‖*‖u‖ := by
  have E : ‖middle M u‖^2 = ⟪J M u,u⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪(middle M u).1,(middle M u).1⟫_ℝ = ⟪(J M u).1,u.1⟫_ℝ
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [multiplier_ae M (half M) u,multiplier_ae M (lower M) u] with ξ h1 h2
    rw [h1,h2,real_inner_smul_left,real_inner_smul_right,real_inner_smul_left,← mul_assoc]
    dsimp only [half,lower]
    have hp := zero_lt_one.trans_le (M.one_le ξ)
    rw [← Real.rpow_add hp,Real.sqrt_eq_rpow,← Real.rpow_neg hp.le]
    congr 2; ring
  exact E.le.trans (real_inner_le_norm _ _)

private theorem timeNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {T : ℝ} (f : StokesGraph.TimeField V T) : ‖f‖^2 = ∫ t in Icc 0 T, ‖f t‖^2 := by
  rw [← real_inner_self_eq_norm_sq f,L2.inner_def]
  exact integral_congr_ae (.of_forall fun _ => real_inner_self_eq_norm_sq _)

variable {T : ℝ}

/-- Integrating the pointwise Fourier interpolation separates the
uniform strong trace from the integrated high-order energy. -/
theorem fourth_bound (u : StokesGraph.TimeField (H M) T) {A : ℝ} (hA : 0 ≤ A)
    (bound : ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖J M (u t)‖^2 ≤ A) :
    IntegrableOn (fun t => ‖middle M (u t)‖^4) (Icc 0 T) ∧
    (∫ t in Icc 0 T, ‖middle M (u t)‖^4) ≤ A*‖u‖^2 := by
  let μ := volume.restrict (Icc 0 T)
  have h (t : ℝ) : 0 ≤ ‖middle M (u t)‖^2 := sq_nonneg _
  have E : ∀ᵐ t ∂μ, ‖middle M (u t)‖^4 ≤ A*‖u t‖^2 := by
    filter_upwards [bound] with t ht
    calc
      _ = (‖middle M (u t)‖^2)^2 := by ring
      _ ≤ (‖J M (u t)‖*‖u t‖)^2 := pow_le_pow_left₀ (h t) (square_middle M _) _
      _ ≤ _ := by rw [mul_pow]; gcongr
  have hi := ((Lp.memLp u).integrable_norm_pow (p:=2) (by decide)).const_mul A
  have hs : AEStronglyMeasurable (fun t => ‖middle M (u t)‖^4) μ :=
    (((middle M).comp_memLp u).1.norm.pow 4)
  have hI : IntegrableOn (fun t => ‖middle M (u t)‖^4) (Icc 0 T) :=
    hi.mono' hs (by filter_upwards [E] with t ht; rwa [Real.norm_of_nonneg (by positivity)])
  have en : ‖u‖^2 = ∫ t, ‖u t‖^2 ∂μ := timeNorm u
  exact ⟨hI,(integral_mono_ae hI hi E).trans_eq (by rw [integral_const_mul,en])⟩

#print axioms read_middle
#print axioms square_middle
#print axioms fourth_bound
end
end AttackOnStokes.Bridges.SpectralInterpolation
