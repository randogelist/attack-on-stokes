import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

namespace AttackOnStokes.Bridges.GraphFourierOrbits

open MeasureTheory Filter Set
open scoped Topology ContDiff
variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Difference quotients converge in L², hence along a common sequence
at almost every frequency. This identifies the graph derivative with
the derivative of the actual Fourier representative. -/
theorem derivativeRepresentative {U : ℝ → Lp E 2 μ} {g : ℝ → Ω → E}
    {dU : Lp E 2 μ} {dg : Ω → E} {x : ℝ}
    (hu : HasDerivAt U dU x) (hg : ∀ᵐ k ∂μ, HasDerivAt (fun h => g h k) (dg k) x)
    (repr : ∀ᶠ h in 𝓝 x, ⇑(U h) =ᵐ[μ] g h) : ⇑dU =ᵐ[μ] dg := by
  let q := fun h : ℝ => h⁻¹ • (U (x+h) - U x)
  obtain ⟨a,ha,hl⟩ := (tendstoInMeasure_of_tendsto_Lp (hasDerivAt_iff_tendsto_slope_zero.mp hu)).exists_seq_tendsto_ae'
  have ht : Tendsto (fun n => x + a n) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (ha.mono_right nhdsWithin_le_nhds)
  have arep := ht.eventually repr
  have hx := repr.self_of_nhds
  have good (n : ℕ) : (fun k => q (a n) k) =ᵐ[μ] fun k => (a n)⁻¹ • (U (x+a n) k - U x k) :=
    (Lp.coeFn_smul _ _).trans ((Filter.EventuallyEq.rfl).smul (Lp.coeFn_sub _ _))
  have allgood := ae_all_iff.mpr good
  have allrepr : ∀ᵐ k ∂μ, ∀ n : ℕ, (⇑(U (x+a n)) =ᵐ[μ] g (x+a n)) → U (x+a n) k = g (x+a n) k := by
    exact ae_all_iff.mpr fun n => by
      by_cases h : ⇑(U (x+a n)) =ᵐ[μ] g (x+a n)
      · exact h.mono fun k h' _ => h'
      · exact ae_of_all _ fun _ h' => (h h').elim
  filter_upwards [hg,hl,allgood,allrepr,hx] with k hd hlim hq hr hx'
  have hlim' := (hasDerivAt_iff_tendsto_slope_zero.mp hd).comp ha
  apply tendsto_nhds_unique hlim
  apply hlim'.congr'
  filter_upwards [arep] with n hn
  change _ = q (a n) k
  rw [hq,hr n hn,hx']
  rfl

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]

/-- A differentiable Fourier translation orbit has the actual frequency
moments in L². This applies to any measured frequency space, including
the periodic lattice, Euclidean space and the time-frequency product. -/
theorem frequencyMoments (U : ℝ → Lp K 2 μ) (k : Ω → ℂ) (v : Ω → K) (m : ℕ)
    (phase : ∀ h : ℝ, ⇑(U h) =ᵐ[μ] fun ξ => Complex.exp ((h : ℂ) * k ξ) • v ξ)
    (smooth : ContDiffAt ℝ m U 0) : MemLp (fun ξ => (k ξ)^m • v ξ) 2 μ := by
  obtain ⟨O,hO,hs⟩ := smooth.contDiffOn (m := (m : WithTop ℕ∞)) le_rfl (by simp)
  let S := interior O
  have ho : IsOpen S := isOpen_interior
  have hm : (0 : ℝ) ∈ S := mem_interior_iff_mem_nhds.mpr hO
  have hsm := hs.mono (interior_subset (s := O))
  let V := fun j => iteratedDerivWithin j U S
  have inductionStep (j : ℕ) (hj : j ≤ m) : ∀ h ∈ S, ⇑(V j h) =ᵐ[μ] fun ξ =>
      ((k ξ)^j * Complex.exp ((h : ℂ) * k ξ)) • v ξ := by
    induction j with
    | zero => intro h _; simpa [V] using phase h
    | succ j ih =>
      intro h hh
      have dj := hsm.differentiableOn_iteratedDerivWithin (m := j) (by exact_mod_cast hj) ho.uniqueDiffOn h hh
      have hd : HasDerivAt (V j) (V (j+1) h) h := by
        change HasDerivAt (iteratedDerivWithin j U S) (iteratedDerivWithin (j+1) U S h) h
        rw [iteratedDerivWithin_succ]
        exact dj.hasDerivWithinAt.hasDerivAt (ho.mem_nhds hh)
      apply derivativeRepresentative (g := fun h ξ => ((k ξ)^j * Complex.exp ((h : ℂ) * k ξ)) • v ξ) hd
      · apply ae_of_all
        intro ξ
        have de := (((Complex.hasDerivAt_exp ((h : ℂ)*k ξ)).comp (h : ℂ) ((hasDerivAt_id (h : ℂ)).mul_const (k ξ))).comp_ofReal.const_mul ((k ξ)^j)).smul_const (v ξ)
        convert de using 1 <;> first | rfl | (congr 1; simp; ring)
      · filter_upwards [ho.mem_nhds hh] with y hy
        exact ih (Nat.le_of_succ_le hj) y hy
  have hh := inductionStep m le_rfl 0 hm
  exact (memLp_congr_ae (by simpa using hh)).mp (Lp.memLp (V m 0))

/-- Bound the coordinate sum by the largest coordinate before taking its power.
For an empty frequency vector the positive moment is zero. -/
theorem coordinateMomentBound {d : ℕ} (a : Fin d → ℝ) (ha : ∀ i, 0 ≤ a i) (m : ℕ) :
    (∑ i, a i) ^ (m + 1) ≤ (d : ℝ) ^ (m + 1) * ∑ i, (a i) ^ (m + 1) := by
  cases d with
  | zero => simp
  | succ d =>
    obtain ⟨j, hj, hmax⟩ := Finset.univ.exists_max_image a Finset.univ_nonempty
    have hsum : (∑ i, a i) ≤ ((d + 1 : ℕ) : ℝ) * a j := by
      simpa using Finset.sum_le_sum (s := Finset.univ) hmax
    calc
      (∑ i, a i) ^ (m + 1) ≤ (((d + 1 : ℕ) : ℝ) * a j) ^ (m + 1) :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => ha i) hsum _
      _ = ((d + 1 : ℕ) : ℝ) ^ (m + 1) * (a j) ^ (m + 1) := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun i _ => pow_nonneg (ha i) (m + 1)) hj)
        (pow_nonneg (Nat.cast_nonneg _) _)

/-- Combine the coordinate derivatives, including the constant coordinate
for an inhomogeneous low block. The radius is exactly the Euclidean
length of the augmented frequency vector. -/
theorem radialFrequencyMoment {d : ℕ} (k : Fin d → Ω → ℂ) (v : Ω → K) (m : ℕ)
    (hk : ∀ i, Measurable (k i)) (hv : MemLp v 2 μ)
    (hc : ∀ i, MemLp (fun ξ => (k i ξ)^m • v ξ) 2 μ) :
    MemLp (fun ξ => (Real.sqrt (∑ i, ‖k i ξ‖^2))^m • v ξ) 2 μ := by
  cases m with
  | zero => simpa using hv
  | succ m =>
    let C : ℝ := (d : ℝ) ^ (m + 1)
    let A := fun i ξ => ‖(k i ξ)^(m+1) • v ξ‖
    have major := (memLp_finsetSum Finset.univ (f := A) (fun i _ => (hc i).norm)).const_mul C
    have meas : Measurable (fun ξ => (Real.sqrt (∑ i, ‖k i ξ‖^2))^(m+1)) := by fun_prop (disch := assumption)
    apply major.mono (meas.aestronglyMeasurable.smul hv.1)
    filter_upwards with ξ
    have hl : Real.sqrt (∑ i, ‖k i ξ‖^2) ≤ ∑ i, ‖k i ξ‖ := by
      exact (Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _,
        Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _⟩)
    have h := (pow_le_pow_left₀ (Real.sqrt_nonneg _) hl (m+1)).trans
      (coordinateMomentBound (fun i => ‖k i ξ‖) (fun _ => norm_nonneg _) m)
    change ‖(Real.sqrt (∑ i, ‖k i ξ‖^2))^(m+1) • v ξ‖ ≤ ‖C * ∑ i, A i ξ‖
    simp only [A,norm_smul,norm_pow,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Finset.sum_nonneg
      fun _ _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))),← Finset.sum_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

end AttackOnStokes.Bridges.GraphFourierOrbits
