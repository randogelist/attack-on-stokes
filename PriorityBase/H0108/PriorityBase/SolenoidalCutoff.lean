import ModifiedNSE.Euclidean

/-! Compactly supported, exactly solenoidal Euclidean data obtained by
cutting off a smooth antisymmetric potential. -/
namespace PriorityBase.SolenoidalCutoff
open ModifiedNSE.Euclidean Metric Set Filter
open scoped ContDiff Topology
noncomputable section
variable {d : ℕ}

abbrev Potential (d : ℕ) := Fin d → Fin d → Space d → ℝ

/-- Row-wise divergence of a matrix potential on Euclidean space. -/
def flux (A : Potential d) : Field d := fun x =>
  WithLp.toLp 2 fun i => ∑ j, fderiv ℝ (A i j) x (basis j)

private theorem partial_smooth {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin d) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ f x (basis j)) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem smooth_flux {A : Potential d} (h : ∀ i j, ContDiff ℝ ∞ (A i j)) :
    ContDiff ℝ ∞ (flux A) := by
  apply (contDiff_piLp 2).mpr
  intro i
  change ContDiff ℝ ∞ (fun x => ∑ j : Fin d, fderiv ℝ (A i j) x (basis j))
  exact ContDiff.sum (fun j _ => partial_smooth (h i j) j)

private theorem mixed {f : Space d → ℝ} (h : ContDiff ℝ ∞ f)
    (x : Space d) (i j : Fin d) :
    fderiv ℝ (fun y => fderiv ℝ f y (basis j)) x (basis i) =
    fderiv ℝ (fun y => fderiv ℝ f y (basis i)) x (basis j) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := h.fderiv_right (by simp)
  rw [fderiv_clm_apply (hd.differentiable (by simp) x) (differentiableAt_const (basis i)),
      fderiv_clm_apply (hd.differentiable (by simp) x) (differentiableAt_const (basis j))]
  simp only [fderiv_const_apply, add_apply, zero_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.map_zero, zero_add]
  exact (h.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by exact WithTop.coe_le_coe.mpr (le_top (a := (2 : ℕ∞))))).contDiffAt.isSymmSndFDerivAt (by simp) _ _

theorem divergence_flux {A : Potential d} (h : ∀ i j, ContDiff ℝ ∞ (A i j))
    (skew : ∀ i j, A i j = -A j i) (x : Space d) : divergence (flux A) x = 0 := by
  let B (i j : Fin d) := fderiv ℝ (fun y => fderiv ℝ (A i j) y (basis j)) x (basis i)
  have terms (i : Fin d) : spatialDerivative (flux A) i x i = ∑ j, B i j := by
    let π := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i
    have chain := π.hasFDerivAt.comp x ((smooth_flux h).differentiable (by simp) x).hasFDerivAt
    have eq := congrArg (fun L : Space d →L[ℝ] ℝ => L (basis i)) chain.fderiv
    change fderiv ℝ (fun y => ∑ j, fderiv ℝ (A i j) y (basis j)) x (basis i) =
      spatialDerivative (flux A) i x i at eq
    rw [← eq, fderiv_fun_sum (fun j _ => (partial_smooth (h i j) j).differentiable (by simp) x)]
    simp [B]
  have anti (i j : Fin d) : B i j = -B j i := by
    dsimp only [B]
    rw [mixed (h i j) x, skew i j]
    simp [fderiv_neg, ← Pi.neg_def]
  have trans : (∑ i, ∑ j, B i j) = -(∑ i, ∑ j, B i j) := by
    calc
      _ = ∑ i, ∑ j, -B j i := Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => anti i j
      _ = _ := by simp_rw [Finset.sum_neg_distrib]; rw [Finset.sum_comm]
  unfold divergence
  simp_rw [terms]
  linarith

/-- Localize a potential with an actual smooth bump. Derivatives of the bump
are retained in the velocity, so the resulting field is solenoidal globally. -/
def cutoffPotential (b : ContDiffBump (0 : Space d)) (A : Potential d) : Potential d :=
  fun i j x => b x * A i j x

theorem flux_eq_on_ball (b : ContDiffBump (0 : Space d)) (A : Potential d)
    {x : Space d} (hx : x ∈ ball 0 b.rIn) : flux (cutoffPotential b A) x = flux A x := by
  ext i
  change (∑ j, fderiv ℝ (cutoffPotential b A i j) x (basis j)) = ∑ j, fderiv ℝ (A i j) x (basis j)
  apply Finset.sum_congr rfl
  intro j _
  have near : cutoffPotential b A i j =ᶠ[𝓝 x] A i j := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    simp [cutoffPotential, b.one_of_mem_closedBall (ball_subset_closedBall hy)]
  rw [near.fderiv_eq]

theorem flux_zero_off (b : ContDiffBump (0 : Space d)) (A : Potential d)
    {x : Space d} (hx : x ∉ closedBall 0 b.rOut) : flux (cutoffPotential b A) x = 0 := by
  ext i
  change (∑ j, fderiv ℝ (cutoffPotential b A i j) x (basis j)) = 0
  apply Finset.sum_eq_zero
  intro j _
  have near : cutoffPotential b A i j =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
    have hdist : b.rOut ≤ dist y 0 := (lt_of_not_ge (fun h => hy (mem_closedBall.mpr h))).le
    simp [cutoffPotential, b.zero_of_le_dist hdist]
  simp [near.fderiv_eq]

def datum (b : ContDiffBump (0 : Space d)) (A : Potential d)
    (h : ∀ i j, ContDiff ℝ ∞ (A i j)) (skew : ∀ i j, A i j = -A j i) : Datum d where
  value := (HasCompactSupport.intro (isCompact_closedBall (0 : Space d) b.rOut)
    (fun x hx => flux_zero_off b A hx)).toSchwartzMap
    (smooth_flux (fun i j => b.contDiff.mul (h i j)))
  divergence_free := divergence_flux (fun i j => b.contDiff.mul (h i j)) (by
    intro i j
    funext x
    simp [cutoffPotential, skew i j, Pi.neg_apply])

theorem datum_eq_on_ball (b : ContDiffBump (0 : Space d)) (A : Potential d)
    (h : ∀ i j, ContDiff ℝ ∞ (A i j)) (skew : ∀ i j, A i j = -A j i)
    {x : Space d} (hx : x ∈ ball 0 b.rIn) : (datum b A h skew).value x = flux A x :=
  flux_eq_on_ball b A hx

theorem datum_zero_off (b : ContDiffBump (0 : Space d)) (A : Potential d)
    (h : ∀ i j, ContDiff ℝ ∞ (A i j)) (skew : ∀ i j, A i j = -A j i)
    {x : Space d} (hx : x ∉ closedBall 0 b.rOut) : (datum b A h skew).value x = 0 :=
  flux_zero_off b A hx

/-- Dilation of one fixed bump profile, with both radii scaled by R. -/
def scaledBump (b : ContDiffBump (0 : Space d)) (R : ℝ) (hR : 0 < R) :
    ContDiffBump (0 : Space d) :=
  ⟨R * b.rIn, R * b.rOut, mul_pos hR b.rIn_pos, mul_lt_mul_of_pos_left b.rIn_lt_rOut hR⟩

private theorem scaledBump_eq (b : ContDiffBump (0 : Space d)) (R : ℝ) (hR : 0 < R) :
    ⇑(scaledBump b R hR) = fun x => b (R⁻¹ • x) := by
  funext x
  rw [(scaledBump b R hR).apply, b.apply]
  simp only [scaledBump, sub_zero, mul_inv_rev, smul_smul, mul_div_mul_left _ _ hR.ne']


private theorem grad_scaled (b : ContDiffBump (0 : Space d)) (R : ℝ) (hR : 0 < R)
    (x : Space d) (j : Fin d) :
    fderiv ℝ (scaledBump b R hR) x (basis j) =
    R⁻¹ * fderiv ℝ b (R⁻¹ • x) (basis j) := by
  rw [scaledBump_eq]
  let L : Space d →L[ℝ] Space d := R⁻¹ • ContinuousLinearMap.id ℝ _
  change fderiv ℝ (⇑b ∘ L) x (basis j) = _
  rw [fderiv_comp _ ((b.contDiff (n := 1)).differentiable one_ne_zero _) L.differentiableAt, L.fderiv]
  simp [L]

theorem flux_product (b : ContDiffBump (0 : Space d)) {A : Potential d}
    (h : ∀ i j, ContDiff ℝ ∞ (A i j)) (x : Space d) (i : Fin d) :
    flux (cutoffPotential b A) x i = b x * flux A x i +
      ∑ j, A i j x * fderiv ℝ b x (basis j) := by
  change (∑ j, fderiv ℝ (fun y => b y * A i j y) x (basis j)) =
    b x * (∑ j, fderiv ℝ (A i j) x (basis j)) + _
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [fderiv_fun_mul ((b.contDiff (n := 1)).differentiable one_ne_zero x) ((h i j).differentiable (by simp) x)]
  rfl

/-- Componentwise cutoff correction for a dilated fixed profile. The derivative
term is O(1/R) for bounded potentials, uniformly throughout Euclidean space. -/
theorem scaled_flux_error (b : ContDiffBump (0 : Space d)) {R L M : ℝ} (hR : 0 < R)
    {A : Potential d} (h : ∀ i j, ContDiff ℝ ∞ (A i j))
    (grad : ∀ x j, |fderiv ℝ b x (basis j)| ≤ L)
    (bound : ∀ i j x, |A i j x| ≤ M) (x : Space d) (i : Fin d) :
    |flux (cutoffPotential (scaledBump b R hR) A) x i -
      scaledBump b R hR x * flux A x i| ≤ (d : ℝ) * (M * (R⁻¹ * L)) := by
  rw [flux_product _ h, add_sub_cancel_left]
  calc
    _ ≤ ∑ j, |A i j x * fderiv ℝ (scaledBump b R hR) x (basis j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin d, M * (R⁻¹ * L) := by
      apply Finset.sum_le_sum
      intro j _
      rw [grad_scaled, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hR)]
      exact mul_le_mul (bound i j x) (mul_le_mul_of_nonneg_left (grad _ _) (inv_nonneg.mpr hR.le))
        (mul_nonneg (inv_nonneg.mpr hR.le) (abs_nonneg _)) ((abs_nonneg _).trans (bound i j x))
    _ = _ := by simp

/-- A fixed profile has a single gradient bound for all its dilations. -/
theorem exists_gradient_bound (b : ContDiffBump (0 : Space d)) :
    ∃ L ≥ (0 : ℝ), ∀ x j, |fderiv ℝ b x (basis j)| ≤ L := by
  let f := fderiv ℝ b
  have smooth : Continuous f := (b.contDiff (n := 1)).continuous_fderiv one_ne_zero
  have compact : HasCompactSupport f := b.hasCompactSupport.fderiv ℝ
  obtain ⟨C, hC⟩ := compact.exists_bound_of_continuousOn smooth.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x j => ?_⟩
  have bound : ‖f x‖ ≤ max C 0 := by
    by_cases hx : x ∈ tsupport f
    · exact (hC x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact le_max_right _ _
  have hx := (f x).le_opNorm (basis j)
  simpa [f, basis, Real.norm_eq_abs] using hx.trans (mul_le_mul_of_nonneg_right bound (norm_nonneg _))

private theorem norm_le_card_mul {v : Space d} {C : ℝ} (h : ∀ i, |v i| ≤ C) :
    ‖v‖ ≤ (d : ℝ) * C := by
  have expand : v = ∑ i, EuclideanSpace.single i (v i) := by
    ext j
    simp
  calc
    ‖v‖ = ‖∑ i, EuclideanSpace.single i (v i)‖ := congrArg norm expand
    _ ≤ ∑ i, ‖EuclideanSpace.single i (v i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, C := Finset.sum_le_sum fun i _ => by simpa [Real.norm_eq_abs] using h i
    _ = _ := by simp

/-- All dilations of the same cutoff obey one quantitative velocity bound.
The correction to the simply multiplied field is bounded by d² M L/R. -/
theorem scaled_datum_bound (b : ContDiffBump (0 : Space d)) {A : Potential d}
    (h : ∀ i j, ContDiff ℝ ∞ (A i j)) (skew : ∀ i j, A i j = -A j i)
    {M U : ℝ} (hA : ∀ i j x, |A i j x| ≤ M) (hu : ∀ x, ‖flux A x‖ ≤ U) :
    ∃ L ≥ (0 : ℝ), ∀ R (hR : 0 < R) x,
      ‖(datum (scaledBump b R hR) A h skew).value x‖ ≤ U + (d : ℝ)^2 * M * (R⁻¹ * L) := by
  obtain ⟨L, hL, grad⟩ := exists_gradient_bound b
  refine ⟨L, hL, fun R hR x => ?_⟩
  let g := scaledBump b R hR
  let v := flux (cutoffPotential g A) x
  have err := norm_le_card_mul (v := v - g x • flux A x) (fun i => scaled_flux_error b hR h grad hA x i)
  have old : ‖g x • flux A x‖ ≤ U := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg g.nonneg]
    exact (mul_le_mul_of_nonneg_right g.le_one (norm_nonneg _)).trans (by simpa using hu x)
  change ‖v‖ ≤ _
  calc
    ‖v‖ ≤ ‖v - g x • flux A x‖ + ‖g x • flux A x‖ := norm_le_norm_sub_add _ _
    _ ≤ (d : ℝ) * ((d : ℝ) * (M * (R⁻¹ * L))) + U := add_le_add err old
    _ = _ := by ring

end
end PriorityBase.SolenoidalCutoff
