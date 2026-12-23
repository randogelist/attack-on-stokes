import BA089.Samples
import RHRedWeakPNT.M40.Prime
import RHRedWeakPNT.M40.Elementary
import RHRedWeakPNT.M40.Spectral
import RHRedWeakPNT.M40.FromGRH

/-! Dirichlet GRH implies acceptance on every prescribed fresh M40 input.
The finite comparisons can be supplied explicitly or by the native check. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace GPArithmetic.M40.BridgeDraft
open GPArithmetic.M149 GPArithmetic.M40.RR

open MeasureTheory

theorem matching_profiles (hg : DirichletLZerosOnLine) (hl : LevelSamples) : CompactMatch := by
  intro q inst hq
  letI : Countable (StripZero q) := strip_countable q
  obtain ⟨he,hme⟩ := elementary_profile q hq
  obtain ⟨ha,hma⟩ := prime_profile q hq
  obtain ⟨hz,hmz⟩ := spectral_profile hg hl q hq
  refine ⟨he.sub ha,hz,?_⟩
  intro n
  have hint (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1)) :
      IntervalIntegrable (fun x => x^(2*n+1)*f x) volume 0 1 :=
    ((continuous_id.pow (2*n+1)).continuousOn.mul hf).intervalIntegrable_of_Icc zero_le_one
  have hd : moment (Eprof q - Aprof q) (2*n+1) =
      moment (Eprof q) (2*n+1) - moment (Aprof q) (2*n+1) := by
    simp only [moment,Pi.sub_apply,mul_sub]
    exact intervalIntegral.integral_sub (hint _ he) (hint _ ha)
  rw [hd,hme n,hma n,hmz n]
  ring

theorem perron_of_grh (hg : DirichletLZerosOnLine) : PerronEstimates :=
  shift_of_match odd_determines (matching_profiles hg (level_samples hg))
    (fixed_bounds hg (level_samples hg))

#print axioms mass_of_grh
#print axioms perron_of_grh

end GPArithmetic.M40.BridgeDraft
end

namespace GPArithmetic.M40
open GPArithmetic.M149 BridgeDraft

theorem allYes_of_dirichlet_with_finite (hf : FiniteComparisons)
    (hg : DirichletLZerosOnLine) : AllYes :=
  close level_samples matching_profiles fixed_bounds hf hg

theorem allYes_of_dirichlet (hg : DirichletLZerosOnLine) : AllYes :=
  allYes_of_dirichlet_with_finite Check.computed_comparisons hg

theorem accepts_of_dirichlet (hg : DirichletLZerosOnLine) (q n : ℕ) (hq : 2 ≤ q) :
    ∃ t, (run t (singleInput (2 ^ A q n) (B q n))).state = .yes :=
  allYes_of_dirichlet hg q n hq

#print axioms allYes_of_dirichlet_with_finite
#print axioms allYes_of_dirichlet
#print axioms accepts_of_dirichlet
end GPArithmetic.M40
