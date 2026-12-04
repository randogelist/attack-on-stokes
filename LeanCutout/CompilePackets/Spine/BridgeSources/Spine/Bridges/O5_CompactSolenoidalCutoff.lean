import Spine.Bridges.O5_NativeRegularisation
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # O5 compact solenoidal approximation by cutting off potentials

A fixed smooth unit bump is dilated to larger and larger balls. Its
multiplication on Schwartz space converges in every defining seminorm,
with a quantitative tail bound using one additional spatial weight.

For an antisymmetric Schwartz potential, take the divergence of the
cutoff potential rather than multiply the velocity by the cutoff.
Mixed second derivatives cancel exactly. This yields compactly supported
smooth solenoidal component approximations, with all Schwartz and
finite-exponent Sobolev convergence on the potential-generated class.

The annular Fourier potential supply for arbitrary energy-class
velocities, and its application to time-dependent weak testing, remain
separate. In particular this source does not identify all energy fields
with Schwartz potentials. No native compiler pass is asserted.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.DimensionalGGHMMSM.O5

open MeasureTheory Set Filter
open scoped ENNReal Topology SchwartzMap BigOperators InnerProductSpace ContDiff
open D3_QFB.EnergyPath

noncomputable section

section Cutoff

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

private def fixedBump : ContDiffBump (0 : E) :=
  ⟨1,2,by norm_num,by norm_num⟩

private def fixedCutoff : 𝓢(E,ℝ) :=
  (fixedBump E).hasCompactSupport.toSchwartzMap (fixedBump E).contDiff

def cutoffRadius (N : ℕ) : ℝ := (N:ℝ)+1

private theorem cutoffRadius_pos (N : ℕ) : 0 < cutoffRadius N := by
  unfold cutoffRadius
  positivity

private theorem cutoffRadius_ge_one (N : ℕ) : 1 ≤ cutoffRadius N := by
  unfold cutoffRadius
  positivity

/-- Dilate a single fixed bump, so all derivative bounds have the same
scale and the cutoff is exactly one on the interior ball. -/
def expandingCutoff (N : ℕ) (x : E) : ℝ :=
  fixedCutoff E ((cutoffRadius N)⁻¹ • x)

theorem expandingCutoff_smooth (N : ℕ) : ContDiff ℝ ∞ (expandingCutoff E N) :=
  (fixedBump E).contDiff.comp (contDiff_id.const_smul _)

theorem expandingCutoff_one (N : ℕ) (x : E) (hx : ‖x‖ ≤ cutoffRadius N) :
    expandingCutoff E N x = 1 := by
  apply (fixedBump E).one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (cutoffRadius_pos N).le)]
  change (cutoffRadius N)⁻¹ * ‖x‖ ≤ 1
  calc
    _ ≤ (cutoffRadius N)⁻¹ * cutoffRadius N :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    _ = _ := inv_mul_cancel₀ (cutoffRadius_pos N).ne'

theorem expandingCutoff_compact (N : ℕ) :
    HasCompactSupport (expandingCutoff E N) := by
  apply (isCompact_closedBall (0:E) (2*cutoffRadius N)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra hn
  have hnorm : 2*cutoffRadius N < ‖x‖ := by
    simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using hn
  apply hx
  apply (fixedBump E).zero_of_le_dist
  rw [dist_zero_right,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (cutoffRadius_pos N).le)]
  change 2 ≤ (cutoffRadius N)⁻¹ * ‖x‖
  calc
    2 = (cutoffRadius N)⁻¹ * (2*cutoffRadius N) := by
      field_simp [(cutoffRadius_pos N).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hnorm.le (by positivity)

/-- A uniform derivative bound for every order of the dilated cutoff. -/
theorem expandingCutoff_derivative_bound (N j : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ j (expandingCutoff E N) x‖ ≤
      SchwartzMap.seminorm ℝ 0 j (fixedCutoff E) := by
  unfold expandingCutoff
  rw [iteratedFDeriv_comp_const_smul _ ((fixedCutoff E).smooth j)]
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  have hc : (cutoffRadius N)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (cutoffRadius_ge_one N)
  have hpow : (cutoffRadius N)⁻¹ ^ j ≤ 1 := pow_le_one₀ (by positivity) hc
  exact (mul_le_of_le_one_left (norm_nonneg _) hpow).trans
    ((fixedCutoff E).norm_iteratedFDeriv_le_seminorm ℝ j _)

variable {E} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Compactly supported Schwartz approximation by multiplication with
the actual cutoff. The coefficients of the approximation are linear in f. -/
def cutoffSchwartz (N : ℕ) (f : 𝓢(E,F)) : 𝓢(E,F) :=
  ((expandingCutoff_compact E N).smul_right (f':=(f : E → F))).toSchwartzMap
    ((expandingCutoff_smooth E N).smul (f.smooth ∞))

theorem cutoffSchwartz_apply (N : ℕ) (f : 𝓢(E,F)) (x : E) :
    cutoffSchwartz N f x = expandingCutoff E N x • f x := rfl

theorem cutoffSchwartz_compact (N : ℕ) (f : 𝓢(E,F)) :
    HasCompactSupport (cutoffSchwartz N f : E → F) :=
  (expandingCutoff_compact E N).smul_right

theorem cutoffSchwartz_neg (N : ℕ) (f : 𝓢(E,F)) :
    cutoffSchwartz N (-f) = -cutoffSchwartz N f := by
  ext x
  simp [cutoffSchwartz_apply,smul_neg]

private theorem cutoffError_derivative_bound (N j : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ j (fun y : E => expandingCutoff E N y-1) x‖ ≤
      SchwartzMap.seminorm ℝ 0 j (fixedCutoff E)+1 := by
  have h : ‖iteratedFDeriv ℝ j (fun _ : E => (1:ℝ)) x‖ ≤ 1 := by
    cases j with
    | zero => simp [norm_iteratedFDeriv_zero]
    | succ j => simp [iteratedFDeriv_succ_const]
  rw [show (fun y : E => expandingCutoff E N y-1) =
      expandingCutoff E N - (fun _ : E => (1:ℝ)) from rfl,
    iteratedFDeriv_sub_apply
      (((expandingCutoff_smooth E N).of_le (by simp : (j:ℕ∞ω) ≤ ∞)).contDiffAt)
      (contDiffAt_const (c:=(1:ℝ)))]
  exact (norm_sub_le _ _).trans
    (add_le_add (expandingCutoff_derivative_bound E N j x) h)

private def cutoffErrorCap (f : 𝓢(E,F)) (k n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) *
    (SchwartzMap.seminorm ℝ 0 j (fixedCutoff E)+1) *
    SchwartzMap.seminorm ℝ (k+1) (n-j) f

private theorem cutoffErrorCap_nonneg (f : 𝓢(E,F)) (k n : ℕ) :
    0 ≤ cutoffErrorCap f k n := by
  unfold cutoffErrorCap
  exact Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (map_nonneg _ _) zero_le_one)) (map_nonneg _ _)

/-- The entire derivative error is supported outside the radius-R ball.
One extra Schwartz weight pays for the 1/R tail uniformly in space. -/
theorem cutoffSchwartz_seminorm_bound (N k n : ℕ) (f : 𝓢(E,F)) :
    SchwartzMap.seminorm ℝ k n (cutoffSchwartz N f-f) ≤
      cutoffErrorCap f k n / cutoffRadius N := by
  apply SchwartzMap.seminorm_le_bound _ _ _ _ (div_nonneg
    (cutoffErrorCap_nonneg f k n) (cutoffRadius_pos N).le)
  intro x
  by_cases hx : ‖x‖ < cutoffRadius N
  · have he : ((cutoffSchwartz N f-f : 𝓢(E,F)) : E → F) =ᶠ[𝓝 x]
        (fun _ : E => (0:F)) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
      change expandingCutoff E N y • f y-f y = 0
      rw [expandingCutoff_one E N y hy.le,one_smul,sub_self]
    have hz := (he.iteratedFDeriv ℝ n).self_of_nhds
    rw [hz,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero]
    exact div_nonneg (cutoffErrorCap_nonneg f k n) (cutoffRadius_pos N).le
  have hxR : cutoffRadius N ≤ ‖x‖ := le_of_not_gt hx
  have hf (j : ℕ) :
      ‖x‖^k * ‖iteratedFDeriv ℝ j f x‖ ≤
        SchwartzMap.seminorm ℝ (k+1) j f / cutoffRadius N := by
    apply (le_div_iff₀ (cutoffRadius_pos N)).2
    calc
      _ ≤ ‖x‖^k * ‖iteratedFDeriv ℝ j f x‖ * ‖x‖ :=
        mul_le_mul_of_nonneg_left hxR (by positivity)
      _ = ‖x‖^(k+1)*‖iteratedFDeriv ℝ j f x‖ := by rw [pow_succ]; ring
      _ ≤ _ := f.le_seminorm ℝ (k+1) j x
  have he : ((cutoffSchwartz N f-f : 𝓢(E,F)) : E → F) =
      (fun y => (expandingCutoff E N y-1) • f y) := by
    funext y
    change expandingCutoff E N y • f y-f y = _
    rw [sub_smul,one_smul]
  rw [he]
  have hprod := norm_iteratedFDeriv_smul_le
    ((expandingCutoff_smooth E N).sub contDiff_const) (f.smooth ∞) x
      (show (n:ℕ∞ω) ≤ ∞ by simp)
  calc
    _ ≤ ‖x‖^k * ∑ j ∈ Finset.range (n+1), (n.choose j:ℝ) *
      ‖iteratedFDeriv ℝ j (fun y : E => expandingCutoff E N y-1) x‖ *
      ‖iteratedFDeriv ℝ (n-j) f x‖ :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = ∑ j ∈ Finset.range (n+1), (n.choose j:ℝ) *
      ‖iteratedFDeriv ℝ j (fun y : E => expandingCutoff E N y-1) x‖ *
      (‖x‖^k*‖iteratedFDeriv ℝ (n-j) f x‖) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ ≤ ∑ j ∈ Finset.range (n+1), (n.choose j:ℝ) *
      (SchwartzMap.seminorm ℝ 0 j (fixedCutoff E)+1) *
      (SchwartzMap.seminorm ℝ (k+1) (n-j) f / cutoffRadius N) := by
        apply Finset.sum_le_sum
        intro j _
        gcongr
        · exact cutoffError_derivative_bound N j x
        · exact hf (n-j)
    _ = _ := by
      unfold cutoffErrorCap
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- Actual convergence in all defining Schwartz seminorms, not merely
pointwise cutoff convergence. -/
theorem cutoffSchwartz_tendsto (f : 𝓢(E,F)) :
    Tendsto (fun N => cutoffSchwartz N f) atTop (𝓝 f) := by
  apply ((schwartz_withSeminorms ℝ E F).tendsto_nhds
    (fun N => cutoffSchwartz N f) f).mpr
  rintro ⟨k,n⟩ ε hε
  have h : Tendsto (fun N => cutoffErrorCap f k n / cutoffRadius N)
      atTop (𝓝 0) := by
    simpa only [cutoffRadius,div_eq_mul_inv,one_mul,mul_zero] using
      (tendsto_const_nhds (x:=cutoffErrorCap f k n)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  filter_upwards [h.eventually (Iio_mem_nhds hε)] with N hN
  exact (cutoffSchwartz_seminorm_bound N k n f).trans_lt hN

end Cutoff

section Curl

variable (d : ℕ)

abbrev ScalarSchwartz := 𝓢(Vec d,ℝ)

def coordinateDerivative (i : Fin d) : ScalarSchwartz d →L[ℝ] ScalarSchwartz d :=
  (SchwartzMap.evalCLM ℝ (Vec d) ℝ (EuclideanSpace.single i 1)).comp
    (SchwartzMap.fderivCLM ℝ (Vec d) ℝ)

theorem coordinateDerivative_apply (i : Fin d) (f : ScalarSchwartz d) (x : Vec d) :
    coordinateDerivative d i f x = fderiv ℝ f x (EuclideanSpace.single i 1) := rfl

/-- Exact commutation of the two coordinate derivatives on the
Schwartz potential, via symmetry of the second Fréchet derivative. -/
theorem coordinateDerivative_comm (i j : Fin d) (f : ScalarSchwartz d) :
    coordinateDerivative d i (coordinateDerivative d j f) =
      coordinateDerivative d j (coordinateDerivative d i f) := by
  ext x
  let e (i : Fin d) := EuclideanSpace.single i (1:ℝ)
  let F := SchwartzMap.fderivCLM ℝ (Vec d) ℝ f
  have H (i j : Fin d) :
      coordinateDerivative d i (coordinateDerivative d j f) x =
        fderiv ℝ (fderiv ℝ f) x (e i) (e j) := by
    have h := ((ContinuousLinearMap.apply ℝ ℝ (e j)).hasFDerivAt.comp x
      (F.differentiableAt.hasFDerivAt))
    have hh := congrArg (fun L => L (e i)) h.fderiv
    exact hh
  rw [H i j,H j i]
  exact ((f.contDiffAt 2).isSymmSndFDerivAt (by simp [minSmoothness])) (e i) (e j)

def potentialComponent (A : Fin d → Fin d → ScalarSchwartz d) (i : Fin d) :
    ScalarSchwartz d :=
  ∑ j, coordinateDerivative d j (A i j)

/-- Antisymmetry removes the divergence exactly. This is the actual
Schwartz directional derivative, not an abstract commuting family. -/
theorem potentialComponent_divergence_zero
    (A : Fin d → Fin d → ScalarSchwartz d)
    (hA : ∀ i j,A i j = -A j i) (x : Vec d) :
    ∑ i, coordinateDerivative d i (potentialComponent d A i) x = 0 := by
  let B (i j : Fin d) := coordinateDerivative d i (coordinateDerivative d j (A i j)) x
  have hB (i j : Fin d) : B i j = -B j i := by
    dsimp [B]
    rw [hA i j,map_neg,map_neg,coordinateDerivative_comm d i j]
    rfl
  have he : ∑ i, ∑ j,B i j = -(∑ i,∑ j,B i j) := by
    calc
      _ = ∑ j, ∑ i,B i j := Finset.sum_comm
      _ = ∑ j, ∑ i,-B j i := by simp_rw [hB]
      _ = _ := by simp only [Finset.sum_neg_distrib]
  simpa only [potentialComponent,map_sum,SchwartzMap.sum_apply,B] using
    (show (∑ i,∑ j,B i j) = 0 by linarith)

def cutoffPotential (N : ℕ) (A : Fin d → Fin d → ScalarSchwartz d) :
    Fin d → Fin d → ScalarSchwartz d :=
  fun i j => cutoffSchwartz N (A i j)

theorem cutoffPotential_skew (N : ℕ) (A : Fin d → Fin d → ScalarSchwartz d)
    (hA : ∀ i j,A i j = -A j i) :
    ∀ i j,cutoffPotential d N A i j = -cutoffPotential d N A j i := by
  intro i j
  unfold cutoffPotential
  rw [hA i j,cutoffSchwartz_neg]

theorem cutoffPotential_divergence_zero (N : ℕ)
    (A : Fin d → Fin d → ScalarSchwartz d) (hA : ∀ i j,A i j = -A j i)
    (x : Vec d) :
    ∑ i, coordinateDerivative d i (potentialComponent d (cutoffPotential d N A) i) x = 0 :=
  potentialComponent_divergence_zero d _ (cutoffPotential_skew d N A hA) x

theorem cutoffPotential_component_tendsto
    (A : Fin d → Fin d → ScalarSchwartz d) (i : Fin d) :
    Tendsto (fun N => potentialComponent d (cutoffPotential d N A) i)
      atTop (𝓝 (potentialComponent d A i)) := by
  unfold potentialComponent cutoffPotential
  apply tendsto_finsetSum Finset.univ
  intro j _
  exact ((coordinateDerivative d j).continuous.tendsto _).comp
    (cutoffSchwartz_tendsto (A i j))

/-- Each compact potential derivative has support in the potential's
support, and hence each component of the approximating velocity is
compactly supported. -/
theorem cutoffPotential_component_compact (N : ℕ)
    (A : Fin d → Fin d → ScalarSchwartz d) (i : Fin d) :
    HasCompactSupport (potentialComponent d (cutoffPotential d N A) i : Vec d → ℝ) := by
  have H (j : Fin d) :
      HasCompactSupport (coordinateDerivative d j (cutoffPotential d N A i j) : Vec d → ℝ) := by
    apply (cutoffSchwartz_compact N (A i j)).of_isClosed_subset isClosed_closure
    change tsupport (fun x => fderiv ℝ (cutoffSchwartz N (A i j)) x
      (EuclideanSpace.single j 1)) ⊆ tsupport (cutoffSchwartz N (A i j) : Vec d → ℝ)
    exact tsupport_fderiv_apply_subset ℝ _
  unfold potentialComponent
  rw [SchwartzMap.coe_sum]
  exact HasCompactSupport.sum (fun j _ => H j)

/-- Componentwise convergence also holds in all finite-exponent Lp
spaces, including after any fixed number of Schwartz derivatives. -/
theorem cutoffPotential_component_Lp_tendsto
    (A : Fin d → Fin d → ScalarSchwartz d) (i : Fin d)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Tendsto (fun N => (potentialComponent d (cutoffPotential d N A) i).toLp p volume)
      atTop (𝓝 ((potentialComponent d A i).toLp p volume)) :=
  (SchwartzMap.continuous_toLp.continuousAt.tendsto).comp
    (cutoffPotential_component_tendsto d A i)

end Curl

#check @cutoffSchwartz_tendsto
#check @cutoffPotential_divergence_zero
#check @cutoffPotential_component_compact
#check @cutoffPotential_component_Lp_tendsto

end
end AttackOnStokes.Bridges.DimensionalGGHMMSM.O5
