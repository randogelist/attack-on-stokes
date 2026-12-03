import PriorityBase.SolenoidalCutoff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! Compactly supported solenoidal approximation of native Schwartz data by
cutting off a radial skew potential. -/
namespace PriorityBase.SchwartzApproximation
open ModifiedNSE.Euclidean PriorityBase.SolenoidalCutoff Set MeasureTheory Filter Metric
open scoped ContDiff Topology Interval

noncomputable section
variable {d : ℕ}

private def spatialPart {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Space d × ℝ → F) (z : Space d × ℝ) : Space d →L[ℝ] F :=
  (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ (Space d) ℝ)

private theorem partial_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space d × ℝ → F} (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (spatialPart f) :=
  (h.fderiv_right (by simp)).clm_comp contDiff_const

private theorem partial_deriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space d × ℝ → F} (h : ContDiff ℝ ∞ f) (x : Space d) (t : ℝ) :
    HasFDerivAt (fun y => f (y,t)) (spatialPart f (x,t)) x :=
  ((h.differentiable (by simp) (x,t)).hasFDerivAt).comp x
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))

private theorem int_deriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : Space d × ℝ → F} (h : ContDiff ℝ ∞ f) (x : Space d) :
    HasFDerivAt (fun y => ∫ t in (0:ℝ)..1, f (y,t))
      (∫ t in (0:ℝ)..1, spatialPart f (x,t)) x := by
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod isCompact_Icc).exists_bound_of_continuousOn
    (f := spatialPart f) (s := closedBall x 1 ×ˢ Icc (0:ℝ) 1) (partial_smooth h).continuous.continuousOn
  have slice (y : Space d) : Continuous (fun t : ℝ => (y,t)) := continuous_const.prodMk continuous_id
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (s := closedBall x 1)
    (bound := fun _ => C) (closedBall_mem_nhds _ one_pos)
  · exact .of_forall fun y => (h.continuous.comp (slice y)).aestronglyMeasurable
  · exact (h.continuous.comp (slice x)).intervalIntegrable _ _
  · exact ((partial_smooth h).continuous.comp (slice x)).aestronglyMeasurable
  · exact .of_forall fun t ht y hy => hC (y,t) ⟨hy,by simpa [uIoc_of_le zero_le_one] using (Ioc_subset_Icc_self (by simpa [uIoc_of_le zero_le_one] using ht : t ∈ Ioc (0:ℝ) 1))⟩
  · exact intervalIntegrable_const
  · exact .of_forall fun t _ y _ => partial_deriv h y t

private theorem int_smooth_aux (m : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : Space d × ℝ → F} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ m (fun y => ∫ t in (0:ℝ)..1, f (y,t)) := by
  induction m generalizing F with
  | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x => (int_deriv h x).continuousAt)
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one]
    refine contDiff_succ_iff_fderiv.mpr ⟨fun x => (int_deriv h x).differentiableAt, fun hbad => False.elim (WithTop.coe_ne_top hbad), ?_⟩
    rw [show fderiv ℝ (fun y => ∫ t in (0:ℝ)..1, f (y,t)) =
        fun y => ∫ t in (0:ℝ)..1, spatialPart f (y,t) from funext fun y => (int_deriv h y).fderiv]
    exact ih (partial_smooth h)


/-- The spatial skew integrand of the radial Poincaré homotopy. -/
private def kernel (n : ℕ) (a : Datum (n+3)) (i j : Fin (n+3))
    (z : Space (n+3) × ℝ) : ℝ :=
  z.2 ^ (n+1) * (z.1 j * a.value (z.2 • z.1) i - z.1 i * a.value (z.2 • z.1) j)

private theorem kernel_smooth (n : ℕ) (a : Datum (n+3)) (i j : Fin (n+3)) :
    ContDiff ℝ ∞ (kernel n a i j) := by
  have coord (k : Fin (n+3)) : ContDiff ℝ ∞ (fun x : Space (n+3) => x k) :=
    (EuclideanSpace.proj k : Space (n+3) →L[ℝ] ℝ).contDiff
  exact (contDiff_snd.pow _).mul (((coord j).comp contDiff_fst |>.mul
    ((coord i).comp (a.value.smooth'.comp (contDiff_snd.smul contDiff_fst)))).sub
    (((coord i).comp contDiff_fst).mul ((coord j).comp (a.value.smooth'.comp (contDiff_snd.smul contDiff_fst)))))

def potential (n : ℕ) (a : Datum (n+3)) : Potential (n+3) :=
  fun i j x => ∫ t in (0:ℝ)..1, kernel n a i j (x,t)

theorem smooth_potential (n : ℕ) (a : Datum (n+3)) (i j : Fin (n+3)) :
    ContDiff ℝ ∞ (potential n a i j) := contDiff_infty.mpr fun m => int_smooth_aux m (kernel_smooth n a i j)

theorem skew_potential (n : ℕ) (a : Datum (n+3)) (i j : Fin (n+3)) :
    potential n a i j = -potential n a j i := by
  funext x
  change _ = -(∫ t in (0:ℝ)..1, kernel n a j i (x,t))
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp [kernel]; ring

private theorem kernel_partial (n : ℕ) (a : Datum (n+3)) (i j : Fin (n+3))
    (x : Space (n+3)) (t : ℝ) :
    spatialPart (kernel n a i j) (x,t) (basis j) = t^(n+1) *
      (a.value (t • x) i + x j * (t * spatialDerivative a.value j (t • x) i) -
       ((if j = i then 1 else 0) * a.value (t • x) j +
        x i * (t * spatialDerivative a.value j (t • x) j))) := by
  let L : Space (n+3) →L[ℝ] Space (n+3) := t • ContinuousLinearMap.id ℝ _
  let π := fun l : Fin (n+3) => (EuclideanSpace.proj l : Space (n+3) →L[ℝ] ℝ)
  let y := t • x
  have partialF (l : Fin (n+3)) := (π l).hasFDerivAt.comp x
    (((a.value.smooth'.differentiable (by simp) y).hasFDerivAt).comp x L.hasFDerivAt)
  have f := (((π j).hasFDerivAt.mul (partialF i)).sub
    ((π i).hasFDerivAt.mul (partialF j))).const_mul (t^(n+1))
  have eq := congrArg (fun D : Space (n+3) →L[ℝ] ℝ => D (basis j))
    ((partial_deriv (kernel_smooth n a i j) x t).unique f)
  by_cases hij : i = j
  · subst j; simpa [π, L, y, basis, spatialDerivative, smul_eq_mul, add_comm] using eq
  · simp [π, L, y, basis, spatialDerivative, smul_eq_mul, hij, Ne.symm hij] at eq ⊢
    rw [eq, add_comm (x.ofLp j * _)]; rfl


private theorem radial_sum (a : Datum d) (x y : Space d) (i : Fin d) :
    ∑ j, x j * spatialDerivative a.value j y i = (fderiv ℝ a.value y x) i := by
  let L := fderiv ℝ a.value y
  have hx : ∑ j, x j • basis j = x := by
    ext k
    simp [basis, Pi.single_apply, mul_ite]
  calc
    _ = (EuclideanSpace.proj i : Space d →L[ℝ] ℝ) (L (∑ j, x j • basis j)) := by
      simp [L, spatialDerivative]
    _ = _ := by rw [hx]; rfl

private theorem kernel_sum (n : ℕ) (a : Datum (n+3)) (i : Fin (n+3))
    (x : Space (n+3)) (t : ℝ) :
    ∑ j, spatialPart (kernel n a i j) (x,t) (basis j) = t^(n+1) *
      (((n:ℝ)+2) * a.value (t • x) i + t * (fderiv ℝ a.value (t • x) x) i) := by
  have term (j : Fin (n+3)) := kernel_partial n a i j x t
  simp_rw [term, show ∀ j : Fin (n+3), x j * (t * spatialDerivative a.value j (t • x) i) =
    t * (x j * spatialDerivative a.value j (t • x) i) by intro j; ring]
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [radial_sum, ← divergence, a.divergence_free]
  push_cast
  ring


/-- The radial skew potential reproduces the original field exactly. -/
theorem flux_potential (n : ℕ) (a : Datum (n+3)) : flux (potential n a) = a.value := by
  funext x
  ext i
  change (∑ j, fderiv ℝ (potential n a i j) x (basis j)) = a.value x i
  let G (j : Fin (n+3)) (t : ℝ) := spatialPart (kernel n a i j) (x,t)
  have hc j : Continuous (G j) := (partial_smooth (kernel_smooth n a i j)).continuous.comp
    (continuous_const.prodMk continuous_id)
  have hf j : fderiv ℝ (potential n a i j) x (basis j) = ∫ t in (0:ℝ)..1, G j t (basis j) := by
    change fderiv ℝ (fun y => ∫ t in (0:ℝ)..1, kernel n a i j (y,t)) x (basis j) = _
    rw [(int_deriv (kernel_smooth n a i j) x).fderiv]
    exact ContinuousLinearMap.intervalIntegral_apply ((hc j).intervalIntegrable _ _) _
  have cs (j) : Continuous (fun t => G j t (basis j)) := (hc j).clm_apply continuous_const
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => t^(n+2) * a.value (t • x) i)
      (∑ j, G j t (basis j)) t := by
    rw [show (∑ j, G j t (basis j)) = _ from kernel_sum n a i x t]
    let π := (EuclideanSpace.proj i : Space (n+3) →L[ℝ] ℝ)
    have h := (hasDerivAt_pow (n+2) t).mul
      ((π.hasFDerivAt.comp (t • x) (a.value.smooth'.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t
        ((hasDerivAt_id t).smul_const x))
    change HasDerivAt _ _ _
    apply h.congr_deriv
    change ↑(n+2) * t ^ (n+2-1) * a.value (t • x) i +
      t^(n+2) * (fderiv ℝ a.value (t • x) ((1:ℝ) • x)) i = _
    simp only [one_smul, show n+2-1 = n+1 by omega, Nat.cast_add, Nat.cast_ofNat]
    ring
  simp_rw [hf]
  rw [← intervalIntegral.integral_finsetSum (fun j _ => (cs j).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((continuous_finsetSum _ (fun j _ => cs j)).intervalIntegrable _ _)]
  simp


/-- One moment of the Schwartz bound suffices to control the entire potential. -/
theorem potential_bound (n : ℕ) (a : Datum (n+3)) {M : ℝ}
    (hm : ∀ x, ‖x‖ * ‖a.value x‖ ≤ M) :
    ∀ i j x, |potential n a i j x| ≤ 2*M := by
  intro i j x
  have coord (v : Space (n+3)) (k : Fin (n+3)) : |v k| ≤ ‖v‖ :=
    (Real.norm_eq_abs _).ge.trans (PiLp.norm_apply_le v k)
  have bound (t : ℝ) (ht : t ∈ Ι (0:ℝ) 1) : ‖kernel n a i j (x,t)‖ ≤ 2*M := by
    have hu : t ∈ Ioc (0:ℝ) 1 := by simpa [uIoc_of_le zero_le_one] using ht
    let y := t • x
    have term (k l : Fin (n+3)) : |x k * a.value y l| ≤ ‖x‖ * ‖a.value y‖ := by
      rw [abs_mul]
      exact mul_le_mul (coord x k) (coord _ l) (abs_nonneg _) (norm_nonneg _)
    have wt : t^(n+1) ≤ t := by
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hu.1.le hu.2 (n := n)) hu.1.le).trans (by simp)
    have moment : t * ‖x‖ * ‖a.value y‖ ≤ M := by
      simpa [y, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1.le] using hm y
    change ‖t^(n+1) * (x j * a.value y i - x i * a.value y j)‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hu.1.le _)]
    calc
      _ ≤ t * (‖x‖ * ‖a.value y‖ + ‖x‖ * ‖a.value y‖) :=
        mul_le_mul wt ((abs_sub _ _).trans (add_le_add (term j i) (term i j))) (abs_nonneg _) hu.1.le
      _ ≤ _ := by linarith
  simpa [potential, Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const bound

private theorem norm_le_card_mul {v : Space d} {C : ℝ} (h : ∀ i, |v i| ≤ C) :
    ‖v‖ ≤ (d : ℝ) * C := by
  have expand : v = ∑ i, EuclideanSpace.single i (v i) := by ext j; simp
  calc
    ‖v‖ = ‖∑ i, EuclideanSpace.single i (v i)‖ := congrArg norm expand
    _ ≤ ∑ i, ‖EuclideanSpace.single i (v i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, C := Finset.sum_le_sum fun i _ => by simpa [Real.norm_eq_abs] using h i
    _ = _ := by simp


/-- Every native solenoidal Schwartz datum in dimension at least three has
compactly supported solenoidal approximants equal to it on the radius-R ball
and converging uniformly with error at most C/R. -/
theorem exists_compact_approximation {d : ℕ} (hd : 3 ≤ d) (a : Datum d) :
    ∃ C ≥ (0 : ℝ), ∀ R, 0 < R → ∃ b : Datum d,
      (∀ x, R*2 < ‖x‖ → b.value x = 0) ∧
      (∀ x, ‖x‖ < R → b.value x = a.value x) ∧
      ∀ x, ‖b.value x - a.value x‖ ≤ C / R := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n+3 := ⟨d-3, by omega⟩
  let A := potential n a
  let p : ContDiffBump (0 : Space (n+3)) := ⟨1,2,by norm_num,by norm_num⟩
  obtain ⟨M, hM, hdec⟩ := a.value.decay 1 0
  simp only [pow_one, norm_iteratedFDeriv_zero] at hdec
  obtain ⟨L, hL, grad⟩ := exists_gradient_bound p
  let D : ℝ := ((n+3:ℕ):ℝ)
  let C := D^2 * (2*M) * L + M
  have hC : 0 ≤ C := by dsimp [C,D]; positivity
  refine ⟨C, hC, fun R hR => ?_⟩
  let g := scaledBump p R hR
  let b := datum g A (smooth_potential n a) (skew_potential n a)
  have inner (x) (hx : ‖x‖ < R) : b.value x = a.value x := by
    have mem : x ∈ ball 0 g.rIn := by simpa [g, scaledBump, p, dist_zero_right] using hx
    exact (datum_eq_on_ball _ _ _ _ mem).trans (congrFun (flux_potential n a) x)
  refine ⟨b, fun x hx => datum_zero_off _ _ _ _ ?_, inner, fun x => ?_⟩
  · simpa [g, scaledBump, p, dist_zero_right, not_le] using hx
  by_cases hx : ‖x‖ < R
  · rw [inner x hx, sub_self, norm_zero]
    exact div_nonneg hC hR.le
  have tail : ‖a.value x‖ ≤ M/R := (le_div_iff₀ hR).mpr <| by
    calc
      _ = R * ‖a.value x‖ := mul_comm _ _
      _ ≤ ‖x‖ * ‖a.value x‖ := mul_le_mul_of_nonneg_right (le_of_not_gt hx) (norm_nonneg _)
      _ ≤ M := hdec x
  have cutoff_err : ‖b.value x - g x • a.value x‖ ≤ D * (D * ((2*M) * (R⁻¹ * L))) := by
    apply norm_le_card_mul
    intro i
    have err := scaled_flux_error p hR (smooth_potential n a) grad (potential_bound n a hdec) x i
    rw [flux_potential] at err
    exact err
  have tail_err : ‖g x • a.value x - a.value x‖ ≤ M/R := by
    rw [show g x • a.value x - a.value x = (g x - 1) • a.value x by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr g.le_one)]
    exact (mul_le_mul_of_nonneg_right (by linarith [g.nonneg (x := x)] : -(g x - 1) ≤ 1) (norm_nonneg _)).trans (by simpa using tail)
  calc
    _ ≤ ‖b.value x - g x • a.value x‖ + ‖g x • a.value x - a.value x‖ := by simpa [dist_eq_norm] using dist_triangle (b.value x) (g x • a.value x) (a.value x)
    _ ≤ _ := add_le_add cutoff_err tail_err
    _ = _ := by dsimp [C]; ring

end
end PriorityBase.SchwartzApproximation
