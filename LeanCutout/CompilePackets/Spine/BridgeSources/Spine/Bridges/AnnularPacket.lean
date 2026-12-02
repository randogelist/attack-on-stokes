import Spine.Bridges.StokesSpectrum
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

namespace AttackOnStokes.Bridges.EuclideanPacket
open MeasureTheory Set Filter FourierTrace
open scoped ENNReal Interval Topology InnerProductSpace ComplexConjugate
noncomputable section

variable {d : ℕ} (i j : Fin d) (ε : ℝ)

def bump (ξ : Euclidean d) := max 0 (min (‖ξ‖ - ε/2) (ε-‖ξ‖))

def profile (ξ : Euclidean d) : Velocity d :=
  (bump ε ξ * (ξ i * ξ j)) • EuclideanSpace.single i (1:ℂ) -
    (bump ε ξ * (ξ i)^2) • EuclideanSpace.single j (1:ℂ)

theorem cont : Continuous (profile i j ε) := by unfold profile bump; fun_prop

theorem vanishes (ξ : Euclidean d) (h : ¬(ε/2 < ‖ξ‖ ∧ ‖ξ‖ < ε)) : profile i j ε ξ = 0 := by
  have hb : bump ε ξ = 0 := by
    unfold bump; apply max_eq_left
    rcases not_and_or.mp h with h | h
    · exact (min_le_left _ _).trans (sub_nonpos.mpr (le_of_not_gt h))
    · exact (min_le_right _ _).trans (sub_nonpos.mpr (le_of_not_gt h))
  simp [profile,hb]

theorem compact : HasCompactSupport (profile i j ε) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Euclidean d) ε)
  intro ξ h
  by_contra hn
  have he : ¬ ‖ξ‖ ≤ ε := by simpa [Metric.mem_closedBall,dist_zero_right] using hn
  exact h (vanishes i j ε ξ (fun h => he h.2.le))

private theorem component (ξ : Euclidean d) (k : Fin d) :
    profile i j ε ξ k = (if k=i then (bump ε ξ * (ξ i * ξ j) : ℝ) else 0 : ℂ) -
      (if k=j then (bump ε ξ * (ξ i)^2 : ℝ) else 0 : ℂ) := by
  by_cases hi : k=i <;> by_cases hj : k=j <;> simp [profile,PiLp.single_apply,hi,hj,Complex.real_smul]

theorem reality (ξ : Euclidean d) (k : Fin d) : profile i j ε (-ξ) k = conj (profile i j ε ξ k) := by
  rw [component,component]
  by_cases hi : k=i <;> by_cases hj : k=j <;> by_cases hij : i=j <;> simp_all [bump]

theorem transverse (ξ : Euclidean d) : ∑ k, (ξ k : ℂ) * profile i j ε ξ k = 0 := by
  simp_rw [component,mul_sub]; rw [Finset.sum_sub_distrib]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

theorem nonzero (hij : i ≠ j) (hε : 0 < ε) : profile i j ε ≠ 0 := by
  let c := 3*ε/4
  let ξ : Euclidean d := EuclideanSpace.single i c
  have hc : 0 < c := by dsimp [c]; positivity
  have hn : ‖ξ‖ = c := by simp [ξ,Real.norm_of_nonneg hc.le]
  have hb : 0 < bump ε ξ := by
    unfold bump; rw [hn]; apply lt_of_lt_of_le _ (le_max_right _ _)
    apply lt_min <;> dsimp only [c] <;> linarith
  have hi : ξ i = c := by simp [ξ]
  intro hz; have he := congrFun (congrArg (fun g : Euclidean d → Velocity d => fun k => g ξ k) hz) j
  change profile i j ε ξ j = 0 at he
  rw [component] at he
  simp [hij.symm,hi,hb.ne',hc.ne'] at he

/-- Each positive annulus has a real, even, solenoidal unit vector, in
every dimension with two distinct coordinate directions. -/
theorem exists_unit (hij : i ≠ j) (hε : 0 < ε) :
    ∃ a : solenoidal (euclidean d), ‖a‖=1 ∧
      ∀ᵐ ξ, ¬(ε/2 < ‖ξ‖ ∧ ‖ξ‖ < ε) → a.1 ξ = 0 := by
  let p := profile i j ε
  have hm : MemLp p 2 volume := (cont i j ε).memLp_of_hasCompactSupport (compact i j ε)
  let x := hm.toLp p
  have hx : admissible (euclidean d) x := by
    filter_upwards [hm.coeFn_toLp, (Measure.measurePreserving_neg (volume : Measure (Euclidean d))).quasiMeasurePreserving.ae hm.coeFn_toLp] with ξ h hr
    change (∀ k, x (-ξ) k = conj (x ξ k)) ∧ ∑ k, (ξ k : ℂ)*x ξ k=0
    rw [show x (-ξ)=p (-ξ) from hr, show x ξ=p ξ from h]
    exact ⟨reality i j ε ξ,transverse i j ε ξ⟩
  let y : solenoidal (euclidean d) := ⟨x,hx⟩
  have hy : y ≠ 0 := by
    intro hy
    have hz : x = 0 := congrArg Subtype.val hy
    have hxe : (fun ξ => x ξ) =ᵐ[volume] 0 := by rw [hz]; exact Lp.coeFn_zero _ _ _
    have hae : p =ᵐ[volume] 0 := hm.coeFn_toLp.symm.trans hxe
    exact nonzero i j ε hij hε (Measure.eq_of_ae_eq hae (cont i j ε) continuous_zero)
  refine ⟨‖y‖⁻¹ • y,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  · filter_upwards [Lp.coeFn_smul ‖y‖⁻¹ x,hm.coeFn_toLp] with ξ he hh hout
    change (‖y‖⁻¹ • x) ξ = 0; rw [he]; change ‖y‖⁻¹ • x ξ = 0; rw [show x ξ=p ξ from hh,show p ξ=0 from vanishes i j ε ξ hout,smul_zero]

#print axioms exists_unit
end
end AttackOnStokes.Bridges.EuclideanPacket
