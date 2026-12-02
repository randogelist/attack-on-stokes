
import Spine.Bridges.SpectralInterpolation
import Spine.Bridges.StokesInhomogeneous

namespace AttackOnStokes.Bridges.GraphInterpolation

open MeasureTheory Set FourierTrace StokesSpectrum
open scoped ENNReal Interval
noncomputable section

variable {d : ℕ} {α : Type*} [MeasurableSpace α] (M : Model d α)

abbrev slab (T : ℝ) := StokesGraph.trajectories (J M) T

def graphEnergy (b : Bool) {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (x : slab M T) :=
  ‖x.1.1‖^2 + ‖(graphEquiv M b hT hν x).2‖^2/ν

theorem graphEnergy_nonneg (b : Bool) {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (x : slab M T) :
    0 ≤ graphEnergy M b hT hν x := add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) hν.le)

def middleSize {T : ℝ} (x : slab M T) (t : ℝ) := ‖SpectralInterpolation.middle M (x.1.2.1 t)‖

theorem middleSize_measurable {T : ℝ} (x : slab M T) : Measurable (middleSize M x) :=
  ((SpectralInterpolation.middle M).continuous.comp_stronglyMeasurable (Lp.stronglyMeasurable _)).norm.measurable

theorem quarter (a : ℝ) (ha : 0 ≤ a) (b : ℝ) : (a^(b/4))^4 = a^b := by
  rw [← Real.rpow_natCast (a^(b/4)) 4,← Real.rpow_mul ha,show b/4*(4:ℕ) = b by ring]

/-- Supremum trace and high-order time energy imply the exact fourth
power bound in the physical half-order interpolation norm. -/
theorem fromBudgets {T : ℝ} (hT : 0 < T) (x : slab M T) {A B : ℝ} (hA : 0 ≤ A)
    (ht : ∀ t ∈ Icc 0 T, ‖StokesEvaluation.trace (scale M) hT x t‖^2 ≤ A)
    (hh : ‖x.1.2.1‖^2 ≤ B) :
    IntegrableOn (fun t => middleSize M x t ^4) (Icc 0 T) ∧
      (∫ t in Icc 0 T, middleSize M x t ^4) ≤ A*B := by
  have he : ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖J M (x.1.2.1 t)‖^2 ≤ A := by
    filter_upwards [StokesEvaluation.trace_ae (scale M) hT x,ae_restrict_mem measurableSet_Icc] with t hp hm
    exact (show ‖J M (x.1.2.1 t)‖^2 = ‖StokesEvaluation.trace (scale M) hT x t‖^2 from
      congrArg (fun z : H M => ‖z‖^2) hp.symm).le.trans (ht t hm)
  obtain ⟨i,h⟩ := SpectralInterpolation.fourth_bound M x.1.2.1 hA he
  exact ⟨i,h.trans (mul_le_mul_of_nonneg_left hh hA)⟩

private theorem sharpUpper {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (x : slab M T) :
    ‖x.1.2.1‖^2 ≤ (1+ν*T)^2 * graphEnergy M true hT hν x / ν := by
  let S := spectrum M true
  let G := graphEnergy M true hT hν x
  have en (n : ℕ) : StokesBand.energy (S.band n) (S.cut n (S.J x.1.1)) ≤ ‖x.1.1‖^2 :=
    (StokesInhomogeneous.energy_exact M n x.1.1).le.trans (pow_le_pow_left₀ (norm_nonneg _) (S.contraction n _) 2)
  have h := StokesInverse.estimate_with_energy S hT hν x _ en
  apply (le_div_iff₀ hν).mpr
  change _ ≤ (1+ν*T)^2*G
  change ‖x.1.2.2‖^2/ν + ν*‖x.1.2.1‖^2 ≤ (1+ν*T)^2*G at h
  linarith only [h,div_nonneg (sq_nonneg ‖x.1.2.2‖) hν.le]

/-- On the full inhomogeneous graph the embedding constant is precisely
(1+νT)^(3/4) ν^(-1/4) in the required upper bound, uniformly in dimension. -/
theorem inhomogeneous {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (x : slab M T) :
    let G := graphEnergy M true hT hν x
    let c := (1+ν*T)^(3/4:ℝ) * ν^(-(1/4:ℝ))
    IntegrableOn (fun t => middleSize M x t^4) (Icc 0 T) ∧
      (∫ t in Icc 0 T, middleSize M x t^4) ≤ c^4 * G^2 := by
  let g := graphEnergy M true hT hν x
  let a := 1+ν*T
  have hg := graphEnergy_nonneg M true hT hν x
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have tr (t : ℝ) (ht : t ∈ Icc 0 T) : ‖StokesEvaluation.trace (scale M) hT x t‖^2 ≤ a*g := by
    have H := StokesInhomogeneous.native_bound M hν hT x t ht
    apply H.trans (mul_le_mul_of_nonneg_right _ hg)
    exact add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left ht.2 hν.le)
  obtain ⟨hi,h⟩ := fromBudgets M hT x (mul_nonneg ha hg) tr (sharpUpper M hT hν x)
  refine ⟨hi,h.trans_eq ?_⟩
  change a*g*(a^2*g/ν) = (a^(3/4:ℝ)*ν^(-(1/4:ℝ)))^4*g^2
  rw [mul_pow,quarter a ha,show -(1/4:ℝ) = (-1:ℝ)/4 by ring,quarter ν hν.le,Real.rpow_neg_one]
  rw [show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
  ring

#print axioms fromBudgets
#print axioms inhomogeneous
end
end AttackOnStokes.Bridges.GraphInterpolation
