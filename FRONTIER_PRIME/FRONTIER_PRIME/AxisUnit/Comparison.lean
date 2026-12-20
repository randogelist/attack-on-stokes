import FRONTIER_PRIME.AxisUnit.ArchMoments
import FRONTIER_PRIME.AxisUnit.Exterior
import FRONTIER_PRIME.AxisUnit.Foundations
import FRONTIER_PRIME.AxisUnit.Linear

/-! The completed gamma and pole profile. Its moments differ from the
axis by an affine function, invisible to the difference of increments. -/

noncomputable section
namespace FrontierPrime.AU
set_option autoImplicit false

def comparison (r c : ℕ) (t : ℝ) : ℝ :=
  mainProfile t + logProfile t - ((r : ℝ) / 2 + c) * minusProfile t -
    (r : ℝ) / 2 * plusProfile t

def intercept (r c : ℕ) (δ : ℝ) : ℝ :=
  2 - (r : ℝ) - c - δ / 2 +
    (r : ℝ) / 2 * (Real.eulerMascheroniConstant + Real.log Real.pi) +
    (c : ℝ) * (Real.eulerMascheroniConstant + Real.log (2 * Real.pi))

def slope (r : ℕ) : ℝ := 1 / 2 - (r : ℝ) * Real.log 2

private theorem pole_cont : ContinuousOn mainProfile (Set.Icc 0 1) := by
  unfold mainProfile
  fun_prop

theorem comparison_cont (r c : ℕ) : ContinuousOn (comparison r c) (Set.Icc 0 1) := by
  obtain ⟨hl,hm,hp⟩ := arch_cont
  have hm' : ContinuousOn (fun t => ((r : ℝ) / 2 + c) * minusProfile t) (Set.Icc 0 1) :=
    continuousOn_const.mul hm
  have hp' : ContinuousOn (fun t => (r : ℝ) / 2 * plusProfile t) (Set.Icc 0 1) :=
    continuousOn_const.mul hp
  exact ((pole_cont.add hl).sub hm').sub hp'

theorem comparison_read (r c v : ℕ) (hv : 2 ≤ v) :
    readout v (comparison r c) = (v : ℝ) - 1 - UC.arch r c v := by
  unfold comparison
  rw [read_sub, read_sub, read_add, read_mul v _ minusProfile, read_mul v _ plusProfile, main_read v hv, ← arch_read r c v hv]
  ring

theorem comparison_moment (r c k : ℕ) (δ : ℝ) :
    scale k * moment k (comparison r c) =
      UC.axis r c (k+2) δ + intercept r c δ + s k * slope r := by
  obtain ⟨hl,hm,hp⟩ := arch_cont
  have hm' : ContinuousOn (fun t => ((r : ℝ) / 2 + c) * minusProfile t) (Set.Icc 0 1) :=
    continuousOn_const.mul hm
  have hp' : ContinuousOn (fun t => (r : ℝ) / 2 * plusProfile t) (Set.Icc 0 1) :=
    continuousOn_const.mul hp
  have hadd : ContinuousOn (fun t => mainProfile t + logProfile t) (Set.Icc 0 1) :=
    pole_cont.add hl
  have hsub : ContinuousOn (fun t => mainProfile t + logProfile t -
      ((r : ℝ) / 2 + c) * minusProfile t) (Set.Icc 0 1) := hadd.sub hm'
  unfold comparison
  rw [moment_sub k hsub hp',
    moment_sub k hadd hm', moment_add k pole_cont hl,
    moment_mul k _ minusProfile, moment_mul k _ plusProfile,
    mul_sub, mul_sub, mul_add, mul_left_comm (scale k) _ (moment k minusProfile),
    mul_left_comm (scale k) _ (moment k plusProfile),
    main_moment, log_moment, minus_moment, plus_moment]
  unfold s slope intercept UC.axis
  ring

end FrontierPrime.AU
end
