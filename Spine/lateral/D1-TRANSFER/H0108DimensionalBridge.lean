import VorticityComparison
import WeakMomentum
import NonlinearComparison
import EuclideanContract3D
import PeriodicContract3D
import PriorityBase.H0108

open ModifiedNSE MethbokeAddon MethbokeAddon.NSEABReduction
open scoped ENNReal

namespace D1Transfer

/-- Only the whole-space moment upgrade is needed to apply the literal
H0108 obstruction reduction to both dimensional three-dimensional claims. -/
theorem dimensional_three_iff_obstruction_transfers (ν : ℝ) (hν : 0 < ν)
    (admitMoments : R3Ehrenfest.NSE_A ν →
      ∀ a : R3Ehrenfest.SmoothDatum,
        ∃ (u : SingularClosure.Velocity) (p : SingularClosure.Pressure),
          R3Ehrenfest.GlobalSmoothNSE ν a u p ∧
            ∀ m : ℕ, Physical.CompactWindowBounds
              (fun t => Euclidean.fieldMoment m (u t)) ⊤) :
    (AllDimensions.NSE_A 3 ν ↔ AllDimensions.NSE_B 3 ν) ↔
      ((WholeSpaceObstruction ν → PeriodicObstruction ν) ∧
       (PeriodicObstruction ν → WholeSpaceObstruction ν)) := by
  have ha := dimensional_euclidean_three_iff_literal_of_moments ν admitMoments
  have hb := dimensional_periodic_three_iff_literal ν
  exact (iff_congr ha hb).trans (PriorityBase.nseAB_iff_two_obstruction_transfers ν hν)

#print axioms dimensional_three_iff_obstruction_transfers

/-- A transfer of literal periodic obstructions to whole space proves
the forward dimensional implication without a Euclidean moment upgrade. -/
theorem dimensional_three_A_implies_B_of_periodic_obstruction_transfer {ν : ℝ} (hν : 0 < ν)
    (transfer : PeriodicObstruction ν → WholeSpaceObstruction ν) :
    AllDimensions.NSE_A 3 ν → AllDimensions.NSE_B 3 ν := by
  intro hA
  apply (dimensional_periodic_three_iff_literal ν).mpr
  by_contra hnB
  have hR := transfer ((not_NSE_B_iff_obstruction ν hν).mp hnB)
  exact ((not_NSE_A_iff_obstruction ν).mpr hR) (dimensional_three_implies_literal ν hA)

/-- In the opposite obstruction direction the literal whole-space
conclusion is available before the Fourier-moment upgrade. -/
theorem dimensional_three_B_implies_literal_A_of_wholeSpace_obstruction_transfer
    {ν : ℝ} (hν : 0 < ν) (transfer : WholeSpaceObstruction ν → PeriodicObstruction ν) :
    AllDimensions.NSE_B 3 ν → R3Ehrenfest.NSE_A ν := by
  intro hB
  by_contra hnA
  have hT := transfer ((not_NSE_A_iff_obstruction ν).mp hnA)
  exact ((not_NSE_B_iff_obstruction ν hν).mpr hT) ((dimensional_periodic_three_iff_literal ν).mp hB)

#print axioms dimensional_three_A_implies_B_of_periodic_obstruction_transfer
#print axioms dimensional_three_B_implies_literal_A_of_wholeSpace_obstruction_transfer


open SingularClosure WeakFouriermanB

/-- The native Galerkin restart time gives an explicit lower bound
on the remaining lifetime of a periodic front from any enstrophy bound. -/
theorem periodic_terminal_dissipation_exceeds {ν R : ℝ} (hν : 0 < ν) (hR : 0 ≤ R)
    {a : Field} {u : Velocity} {p : Pressure} {τ : ℝ≥0∞}
    (front : MaximalClassicalFront ν a u p τ) (hτ : τ < ⊤) (s : ℝ)
    (hs : 0 ≤ s) (hsτ : s < τ.toReal) (hcross : τ.toReal < s + localGalerkinTime ν R) :
    R < physicalDissipation (u s) := by
  let h := localGalerkinTime ν R
  have hh : 0 < h := localGalerkinTime_pos hν hR
  by_contra! hsmall
  let T := (s + τ.toReal) / 2
  have hsT : s < T := by dsimp [T]; linarith
  have hTτ : T < τ.toReal := by dsimp [T]; linarith
  have hT : 0 < T := hs.trans_lt hsT
  have window := front.finite_front T hT
    ((ENNReal.ofReal_lt_iff_lt_toReal hT.le hτ.ne).mpr hTτ)
  have datum := initial_front_smooth_slices ν T a u p window s ⟨hs,hsT⟩
  obtain ⟨v,q,step⟩ := local_initial_classical_front_exists ν R hν hR (u s) datum hsmall
  obtain ⟨U,P,extn,_⟩ := initial_front_extend_from_restart ν T s h a u v p q
    hν window ⟨hs,hsT⟩ hh step (hTτ.trans hcross)
  have hle := front.no_extension (s+h) U P (add_pos_of_nonneg_of_pos hs hh) extn
  have hlt : τ < ENNReal.ofReal (s+h) := by
    calc
      τ = ENNReal.ofReal τ.toReal := (ENNReal.ofReal_toReal hτ.ne).symm
      _ < ENNReal.ofReal (s+h) := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr hcross
  exact hlt.not_ge hle

theorem periodic_terminal_H1_exceeds {ν : ℝ} (hν : 0 < ν) {R : ℝ} (hR : 0 ≤ R) :
    ∃ h > 0, ∀ {a : Field} {u : Velocity} {p : Pressure} {τ : ℝ≥0∞},
      MaximalClassicalFront ν a u p τ → τ < ⊤ → ∀ s : ℝ,
      0 ≤ s → s < τ.toReal → τ.toReal < s + h → R < physicalH1Square (u s) := by
  refine ⟨localGalerkinTime ν R, localGalerkinTime_pos hν hR, ?_⟩
  intro a u p τ front hτ s hs hsτ hcross
  have hD := periodic_terminal_dissipation_exceeds hν hR front hτ s hs hsτ hcross
  have he : 0 ≤ physicalEnergy (u s) := by
    rw [physicalEnergy_eq_integral_norm_sq]
    exact MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
  unfold physicalH1Square
  linarith only [hD, he]

/-- A single sequence of bounded slices approaching the putative endpoint
would already rule out a finite periodic maximal front. -/
theorem periodic_front_excludes_good_slices {ν : ℝ} (hν : 0 < ν)
    {a : Field} {u : Velocity} {p : Pressure} {τ : ℝ≥0∞}
    (front : MaximalClassicalFront ν a u p τ) (hτ : τ < ⊤)
    (R : ℝ) (s : ℕ → ℝ) (hs : ∀ n, 0 ≤ s n ∧ s n < τ.toReal)
    (ht : Filter.Tendsto s Filter.atTop (nhds τ.toReal)) :
    ∀ᶠ n in Filter.atTop, R < physicalH1Square (u (s n)) := by
  obtain ⟨h,hh,exceeds⟩ := periodic_terminal_H1_exceeds hν (le_max_right R 0)
  have he := ht.eventually (lt_mem_nhds (show τ.toReal - h < τ.toReal by linarith))
  filter_upwards [he] with n hn
  have hnear : τ.toReal - h < s n := hn
  exact (le_max_left R 0).trans_lt (exceeds front hτ (s n) (hs n).1 (hs n).2 (by linarith))

#print axioms periodic_terminal_H1_exceeds
#print axioms periodic_front_excludes_good_slices


open MeasureTheory Filter
open scoped Topology ContDiff

/-- Distributional convergence of smooth velocity components passes a
uniform, cutoff-weighted directional enstrophy bound to the smooth limit.
Only velocity is tested for convergence. -/
theorem local_directional_energy_of_velocity_tests
    (v : ℕ → Vec → ℝ) (u χ : Vec → ℝ) (e : Vec) (M : ℝ)
    (hv : ∀ n, ContDiff ℝ ∞ (v n)) (hu : ContDiff ℝ ∞ u)
    (hc : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) (hn : ∀ x, 0 ≤ χ x)
    (hweak : ∀ φ : Vec → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Tendsto (fun n => ∫ x, φ x * v n x) atTop (𝓝 (∫ x, φ x * u x)))
    (hb : ∀ᶠ n in atTop, (∫ x, χ x * (fderiv ℝ (v n) x e)^2) ≤ M) :
    (∫ x, χ x * (fderiv ℝ u x e)^2) ≤ M := by
  let D (f : Vec → ℝ) (x : Vec) := fderiv ℝ f x e
  have ds {f : Vec → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (D f) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  let w (x : Vec) := χ x * D u x
  have hw : ContDiff ℝ ∞ w := hc.mul (ds hu)
  have kw : HasCompactSupport w := hk.mul_right
  have kdw : HasCompactSupport (D w) := kw.fderiv_apply ℝ e
  have ibp {f : Vec → ℝ} (hf : ContDiff ℝ ∞ f) :
      (∫ x, w x * D f x) = -(∫ x, D w x * f x) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (((ds hw).continuous.mul hf.continuous).integrable_of_hasCompactSupport kdw.mul_right)
      ((hw.continuous.mul (ds hf).continuous).integrable_of_hasCompactSupport kw.mul_right)
      ((hw.continuous.mul hf.continuous).integrable_of_hasCompactSupport kw.mul_right)
      (fun x _ => hw.differentiable (by simp) x)
      (fun x _ => hf.differentiable (by simp) x)
  let E (f : Vec → ℝ) := ∫ x, χ x * (D f x)^2
  have cross : Tendsto (fun n => ∫ x, w x * D (v n) x) atTop (𝓝 (E u)) := by
    have huE : E u = ∫ x, w x * D u x := by simp only [E,w,pow_two,mul_assoc]
    rw [huE, ibp hu]
    simp_rw [ibp (hv _)]
    exact (hweak (D w) (ds hw) kdw).neg
  have ei {f : Vec → ℝ} (hf : ContDiff ℝ ∞ f) :
      Integrable (fun x => χ x * (D f x)^2) :=
    (hc.continuous.mul ((ds hf).continuous.pow 2)).integrable_of_hasCompactSupport hk.mul_right
  have bound (n : ℕ) : 2 * (∫ x, w x * D (v n) x) ≤ E u + E (v n) := by
    rw [← integral_const_mul]
    unfold E
    rw [← integral_add (ei hu) (ei (hv n))]
    apply integral_mono
    · exact ((hw.continuous.mul (ds (hv n)).continuous).integrable_of_hasCompactSupport kw.mul_right).const_mul 2
    · exact (ei hu).add (ei (hv n))
    · intro x
      dsimp only [w]
      nlinarith only [mul_nonneg (hn x) (sq_nonneg (D u x - D (v n) x))]
  have hh : ∀ᶠ n in atTop, 2 * (∫ x, w x * D (v n) x) ≤ E u + M := by
    filter_upwards [hb] with n hh
    exact (bound n).trans (add_le_add_right hh _)
  have hlim := le_of_tendsto ((tendsto_const_nhds (x := (2 : ℝ))).mul cross) hh
  change E u ≤ M
  linarith only [hlim]

#print axioms local_directional_energy_of_velocity_tests


/-- Local comparison on the fixed radius-three cutoff controls exactly
the physical dissipation used by the periodic restart theorem. Each of the
nine squared gradient entries may use the same upper bound. -/
theorem periodic_slice_dissipation_of_local_velocity_tests
    (v : ℕ → Field) (u : Field) (M : ℝ)
    (hv : ∀ n, ContDiff ℝ ∞ (v n)) (hu : SmoothSigmaZero u)
    (hweak : ∀ (j : Fin 3) (φ : Vec → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Tendsto (fun n => ∫ x, φ x * v n x j) atTop (𝓝 (∫ x, φ x * u x j)))
    (hb : ∀ i j : Fin 3, ∀ᶠ n in atTop,
      (∫ x, unitCubeSobolevBump x * (coordinateDerivative (v n) i x j)^2) ≤ M) :
    physicalDissipation u ≤ 9 * M := by
  let L (j : Fin 3) : Vec →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) j
  have projD {f : Field} (hf : ContDiff ℝ ∞ f) (i j : Fin 3) (x : Vec) :
      fderiv ℝ (fun y => f y j) x (unitVector i) = coordinateDerivative f i x j := by
    have H := ((L j).hasFDerivAt.comp x ((hf.differentiable (by simp) x).hasFDerivAt)).fderiv
    exact congrArg (fun A : Vec →L[ℝ] ℝ => A (unitVector i)) H
  let g (i j : Fin 3) (x : Vec) := (coordinateDerivative u i x j)^2
  have smoothD (i : Fin 3) : ContDiff ℝ ∞ (fun x => fderiv ℝ u x (unitVector i)) :=
    (hu.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  have cg (i j : Fin 3) : Continuous (g i j) :=
    ((L j).continuous.comp (smoothD i).continuous).pow 2
  have int (i j : Fin 3) : IntegrableOn (g i j) unitCube :=
    (cg i j).continuousOn.integrableOn_compact isCompact_unitCube
  have bound (i j : Fin 3) : (∫ x in unitCube, g i j x) ≤ M := by
    have test := local_directional_energy_of_velocity_tests (fun n x => v n x j)
      (fun x => u x j) unitCubeSobolevBump (unitVector i) M
      (fun n => (L j).contDiff.comp (hv n)) ((L j).contDiff.comp hu.smooth)
      unitCubeSobolevBump.contDiff unitCubeSobolevBump.hasCompactSupport
      (fun _ => unitCubeSobolevBump.nonneg) (hweak j) (by simpa only [projD (hv _)] using hb i j)
    simp only [projD hu.smooth] at test
    have hi : Integrable (fun x => unitCubeSobolevBump x * g i j x) :=
      (unitCubeSobolevBump.continuous.mul (cg i j)).integrable_of_hasCompactSupport
        unitCubeSobolevBump.hasCompactSupport.mul_right
    calc
      _ = ∫ x in unitCube, unitCubeSobolevBump x * g i j x := by
        apply setIntegral_congr_fun isCompact_unitCube.measurableSet
        intro x hx
        simp only [unitCubeSobolevBump_eq_one hx, one_mul]
      _ ≤ ∫ x, unitCubeSobolevBump x * g i j x := setIntegral_le_integral hi
        (Eventually.of_forall (fun _ => mul_nonneg unitCubeSobolevBump.nonneg (sq_nonneg _)))
      _ ≤ M := test
  have hD : physicalDissipation u ≤ 9 * M := by
    change (∫ x in unitCube, ∑ i : Fin 3, ∑ j : Fin 3, g i j x) ≤ _
    rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum _ (fun j _ => int i j))]
    simp_rw [integral_finsetSum Finset.univ (fun j _ => int _ j)]
    calc
      _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, M :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => bound i j))
      _ = _ := by simp; ring
  exact hD

#print axioms periodic_slice_dissipation_of_local_velocity_tests


/-- The measured enstrophy of comparison fields on one preterminal slice
bounds how soon a finite periodic endpoint can occur after that slice. -/
theorem periodic_local_comparison_remaining_time
    {ν : ℝ} (hν : 0 < ν) {a : Field} {u : Velocity} {p : Pressure} {τ : ℝ≥0∞}
    (front : MaximalClassicalFront ν a u p τ) (hτ : τ < ⊤)
    (s : ℝ) (hs : 0 ≤ s ∧ s < τ.toReal)
    (v : ℕ → Field) (M : ℝ) (hv : ∀ n, ContDiff ℝ ∞ (v n))
    (hweak : ∀ (j : Fin 3) (φ : Vec → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Tendsto (fun n => ∫ x, φ x * v n x j) atTop (𝓝 (∫ x, φ x * u s x j)))
    (hb : ∀ i j : Fin 3, ∀ᶠ n in atTop,
      (∫ x, unitCubeSobolevBump x * (coordinateDerivative (v n) i x j)^2) ≤ M) :
    localGalerkinTime ν (max (9*M) 0) ≤ τ.toReal - s := by
  have hT := ENNReal.toReal_pos front.lifetime_pos.ne' hτ.ne
  have win := maximal_classical_front_restrict_le ν τ.toReal a u p τ front hT
    (by rw [ENNReal.ofReal_toReal hτ.ne])
  have slice := initial_front_smooth_slices ν τ.toReal a u p win s hs
  have small := periodic_slice_dissipation_of_local_velocity_tests v (u s) M hv slice hweak hb
  by_contra! hshort
  have large := periodic_terminal_dissipation_exceeds hν (le_max_right (9*M) 0) front hτ s
    hs.1 hs.2 (by linarith only [hshort])
  exact large.not_ge (small.trans (le_max_left _ _))

#print axioms periodic_local_comparison_remaining_time

/-- A finite periodic obstruction excludes a common cutoff-gradient bound
even for approximations tested only at a sequence of preterminal slices.
The spatial approximation limit is taken separately at each chosen time. -/
theorem periodic_local_comparison_excludes_finite_front
    {ν : ℝ} (hν : 0 < ν) {a : Field} {u : Velocity} {p : Pressure} {τ : ℝ≥0∞}
    (front : MaximalClassicalFront ν a u p τ) (hτ : τ < ⊤)
    (s : ℕ → ℝ) (hs : ∀ k, 0 ≤ s k ∧ s k < τ.toReal)
    (ht : Tendsto s atTop (𝓝 τ.toReal))
    (v : ℕ → ℕ → Field) (M : ℝ) (hv : ∀ k n, ContDiff ℝ ∞ (v k n))
    (hweak : ∀ (k : ℕ) (j : Fin 3) (φ : Vec → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Tendsto (fun n => ∫ x, φ x * v k n x j) atTop (𝓝 (∫ x, φ x * u (s k) x j)))
    (hb : ∀ᶠ k in atTop, ∀ i j : Fin 3, ∀ᶠ n in atTop,
      (∫ x, unitCubeSobolevBump x * (coordinateDerivative (v k n) i x j)^2) ≤ M) :
    False := by
  let R := max (9*M) 0
  have hR : 0 ≤ R := le_max_right _ _
  have hh := localGalerkinTime_pos hν hR
  have near := ht.eventually (lt_mem_nhds (show τ.toReal - localGalerkinTime ν R < τ.toReal by linarith))
  obtain ⟨k,hnear,hbound⟩ := (near.and hb).exists
  have near' : τ.toReal - localGalerkinTime ν R < s k := hnear
  have duration := periodic_local_comparison_remaining_time hν front hτ (s k)
    (hs k) (v k) M (hv k) (hweak k) hbound
  change localGalerkinTime ν R ≤ τ.toReal - s k at duration
  linarith only [duration, near']

#print axioms periodic_local_comparison_excludes_finite_front



private theorem periodic_field_bounded (b : Field) (hb : SmoothSigmaZero b) : ∃ B, ∀ x, ‖b x‖ ≤ B := by
  obtain ⟨B,hB⟩ := isCompact_unitCube.exists_bound_of_continuousOn hb.smooth.continuous.continuousOn
  refine ⟨B, ?_⟩
  intro x
  let y : Vec := WithLp.toLp 2 (fun i => Int.fract (x i))
  have hq : Periodic.quotientPoint y = Periodic.quotientPoint x := by
    funext j
    exact AddCircle.coe_fract _
  rw [← periodic_eq_of_same_quotient b hb.periodic hq]
  exact hB y (fun i => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)

/-- The global comparison solutions supplied by the whole-space hypothesis
can be chosen with uniformly bounded initial velocities. Their Gaussian
heat evolutions converge on every bounded cylinder to the heat evolution
of the native periodic lift. -/
theorem localized_wholeSpace_heat_comparison_of_A {ν : ℝ} (hA : AllDimensions.NSE_A 3 ν)
    (b : Field) (hb : SmoothSigmaZero b) :
    ∃ (a : ℕ → Euclidean.Datum 3) (v : ℕ → Euclidean.Velocity 3) (q : ℕ → Euclidean.Pressure 3),
      (∀ n, Euclidean.Evolution ν (a n) (v n) (q n) ⊤) ∧
      (∀ n, tsupport (a n).value ⊆ Metric.closedBall 0 (3*((n:ℝ)+1))) ∧
      (∀ n, Set.EqOn (v n 0) b (Metric.closedBall 0 ((n:ℝ)+1))) ∧
      (∃ C : ℝ, ∀ n x, ‖v n 0 x‖ ≤ C) ∧
      (0 ≤ ν → ∀ D H ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x : Vec, ‖x‖ ≤ D →
        ∀ t ∈ Set.Icc (0:ℝ) H,
          ‖(∫ z, v n 0 (x + Real.sqrt (2*ν*t) • z) ∂(ProbabilityTheory.stdGaussian Vec)) -
            (∫ z, b (x + Real.sqrt (2*ν*t) • z) ∂(ProbabilityTheory.stdGaussian Vec))‖ < ε) := by
  obtain ⟨B,hB⟩ := periodic_field_bounded b hb
  obtain ⟨C,data⟩ := Localization.exists_uniformly_bounded_localized_data b hb.smooth hb.divergence_free hB
  choose a heq hsup hbound using fun n : ℕ => data ((n:ℝ)+1) (by positivity)
  have sols (n : ℕ) := hA (a n)
  choose v q hsol using sols
  have eq (n : ℕ) : Set.EqOn (v n 0) b (Metric.closedBall 0 ((n:ℝ)+1)) := (hsol n).initial ▸ heq n
  have bounded (n : ℕ) (x : Vec) : ‖v n 0 x‖ ≤ C := (hsol n).initial ▸ hbound n x
  refine ⟨a,v,q,hsol,hsup,eq,⟨C,bounded⟩,?_⟩
  intro hν D H ε hε
  apply Localization.localized_heat_convergence _ b _ hb.smooth.continuous bounded hB eq hν D hε
  intro n
  rw [(hsol n).initial]
  exact (a n).value.continuous

#print axioms localized_wholeSpace_heat_comparison_of_A

/-- For an actual admissible periodic field, whole-space regularity
supplies a family of global Euclidean evolutions. On every fixed compact
set their initial velocities eventually agree exactly with the lift. -/
theorem localized_wholeSpace_comparison_of_A {ν : ℝ} (hA : AllDimensions.NSE_A 3 ν)
    (b : Field) (hb : SmoothSigmaZero b) :
    ∃ (a : ℕ → Euclidean.Datum 3) (v : ℕ → Euclidean.Velocity 3) (q : ℕ → Euclidean.Pressure 3),
      (∀ n, Euclidean.Evolution ν (a n) (v n) (q n) ⊤) ∧
      (∀ n, tsupport (a n).value ⊆ Metric.closedBall 0 (3*((n:ℝ)+1))) ∧
      ∀ K : Set Vec, IsCompact K → ∀ᶠ n in atTop, Set.EqOn (v n 0) b K := by
  obtain ⟨a,v,q,hsol,hsup,heq,_,_⟩ := localized_wholeSpace_heat_comparison_of_A hA b hb
  refine ⟨a,v,q,hsol,hsup,?_⟩
  intro K hk
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (f := fun x : Vec => x) continuous_id.continuousOn
  obtain ⟨N,hN⟩ := exists_nat_ge C
  filter_upwards [eventually_ge_atTop N] with n hn
  apply (heq n).mono
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (hC x hx).trans ((hN.trans (Nat.cast_le.mpr hn)).trans (by linarith))

#print axioms localized_wholeSpace_comparison_of_A

/-- The selected global whole-space solutions yield the same limiting
first quadratic heat correction as the periodic lift on smooth compact
spatial tests. Only the initial velocities enter this Picard iterate. -/
theorem localized_first_nonlinear_comparison_of_A {ν : ℝ} (hA : AllDimensions.NSE_A 3 ν)
    (b : Field) (hb : SmoothSigmaZero b) :
    ∃ (a : ℕ → Euclidean.Datum 3) (v : ℕ → Euclidean.Velocity 3) (q : ℕ → Euclidean.Pressure 3),
      (∀ n, Euclidean.Evolution ν (a n) (v n) (q n) ⊤) ∧
      (∀ n, tsupport (a n).value ⊆ Metric.closedBall 0 (3*((n:ℝ)+1))) ∧
      (∀ n, Set.EqOn (v n 0) b (Metric.closedBall 0 ((n:ℝ)+1))) ∧
      ∀ (t : ℝ) (φ : Field), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        Tendsto (fun n => Localization.firstNonlinearPairing ν t (v n 0) φ)
          atTop (𝓝 (Localization.firstNonlinearPairing ν t b φ)) := by
  obtain ⟨a,v,q,hs,ks,eq,⟨C,hC⟩,_⟩ := localized_wholeSpace_heat_comparison_of_A hA b hb
  refine ⟨a,v,q,hs,ks,eq,?_⟩
  intro t φ hφ kφ
  apply Localization.firstNonlinearPairing_tendsto ν t _ b _ hC _ φ hφ kφ
  · intro n
    rw [(hs n).initial]
    exact (a n).value.continuous
  · intro y
    obtain ⟨N,hN⟩ := exists_nat_ge ‖y‖
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    apply Eq.symm
    apply eq n
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hN.trans ((Nat.cast_le.mpr hn).trans (by linarith))

#print axioms localized_first_nonlinear_comparison_of_A
/-- Pressure-free momentum balance on the lifted native periodic front. -/
theorem periodic_front_weak_momentum {ν T : ℝ} {a : Field} {u : Velocity} {p : Pressure}
    (front : InitialClassicalFront ν T a u p) {s : ℝ} (hs : s ∈ Set.Ico 0 T)
    (φ : Field) (hφ : ContDiff ℝ ∞ φ) (kφ : HasCompactSupport φ)
    (divφ : ∀ x, Euclidean.divergence φ x = 0) :
    WeakMomentum.velocityPair (timeDerivative u s) φ =
      WeakMomentum.transportPair (u s) φ + ν * WeakMomentum.velocityPair (u s) (Euclidean.laplacian φ) := by
  have slice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × Vec → F}
      (hf : ContDiffOn ℝ ∞ f (initialFrontSpacetime T)) :
      ContDiff ℝ ∞ (fun x => f (s,x)) := contDiffOn_univ.mp
    (hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => hs))
  exact WeakMomentum.weak_momentum_of_equation (slice front.velocity_smooth) (slice front.pressure_smooth)
    hφ kφ (front.divergence_free s hs) divφ (front.equation s hs)

/-- For each compact solenoidal test the actual initial accelerations of
global localized evolutions eventually have exactly the periodic pairing. -/
theorem localized_initial_acceleration_of_A {ν T : ℝ} (hA : AllDimensions.NSE_A 3 ν)
    {b : Field} {u : Velocity} {p : Pressure} (hT : 0 < T)
    (front : InitialClassicalFront ν T b u p) :
    ∃ (a : ℕ → Euclidean.Datum 3) (v : ℕ → Euclidean.Velocity 3) (q : ℕ → Euclidean.Pressure 3),
      (∀ n, Euclidean.Evolution ν (a n) (v n) (q n) ⊤) ∧
      (∀ n, tsupport (a n).value ⊆ Metric.closedBall 0 (3*((n:ℝ)+1))) ∧
      ∀ φ : Field, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, Euclidean.divergence φ x = 0) →
        ∀ᶠ n in atTop, WeakMomentum.velocityPair (timeDerivative (v n) 0) φ =
          WeakMomentum.velocityPair (timeDerivative u 0) φ := by
  have h0 : (0 : ℝ) ∈ Set.Ico 0 T := ⟨le_rfl, hT⟩
  have hb := initial_front_smooth_slices ν T b u p front 0 h0
  rw [front.initial] at hb
  obtain ⟨a,v,q,hs,ks,eq⟩ := localized_wholeSpace_comparison_of_A hA b hb
  refine ⟨a,v,q,hs,ks,?_⟩
  intro φ hφ kφ dφ
  filter_upwards [eq (tsupport φ) kφ] with n hn
  have he := WeakMomentum.euclidean_weak_momentum (hs n) (s := 0)
    ⟨le_rfl, ENNReal.ofReal_lt_top⟩ φ hφ kφ dφ
  have hp := periodic_front_weak_momentum front h0 φ hφ kφ dφ
  rw [front.initial] at hp
  obtain ⟨ht,hl⟩ := WeakMomentum.tested_terms_congr hφ hn
  exact he.trans ((congrArg₂ (fun r s : ℝ => r + ν * s) ht hl).trans hp.symm)

#print axioms periodic_front_weak_momentum
#print axioms localized_initial_acceleration_of_A

/-- Along a finite periodic front the native nonlinear momentum rate
integrates to the tested velocity increment on any closed prefix. -/
theorem periodic_front_momentum_increment {ν T : ℝ} {a : Field} {u : Velocity} {p : Pressure}
    (front : InitialClassicalFront ν T a u p) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t < T)
    (φ : Field) (hφ : ContDiff ℝ ∞ φ) (kφ : HasCompactSupport φ)
    (dφ : ∀ x, Euclidean.divergence φ x = 0) :
    IntervalIntegrable (fun r => WeakMomentum.momentumRate ν (u r) φ) volume s t ∧
    WeakMomentum.velocityPair (u t) φ - WeakMomentum.velocityPair (u s) φ =
      ∫ r in s..t, WeakMomentum.momentumRate ν (u r) φ := by
  have act {r : ℝ} (hr : r ∈ Set.Icc s t) : r ∈ Set.Ico 0 T := ⟨hs.trans hr.1, hr.2.trans_lt ht⟩
  apply WeakMomentum.velocityPair_increment hs hst φ hφ kφ
    (front.velocity_smooth.mono (fun _ hz => act hz.1))
  intro r hr
  exact periodic_front_weak_momentum front (act ⟨hr.1.le,hr.2.le⟩) φ hφ kφ dφ

private theorem velocity_difference_on_initial_support {ν T : ℝ} {a : Euclidean.Datum 3}
    {b : Field} {u v : Velocity} {p q : Pressure} (front : InitialClassicalFront ν T b u p)
    (e : Euclidean.Evolution ν a v q ⊤) (φ : Field) (hφ : ContDiff ℝ ∞ φ) (kφ : HasCompactSupport φ)
    (dφ : ∀ x, Euclidean.divergence φ x = 0) (hn : Set.EqOn (v 0) b (tsupport φ)) :
    ∀ t ∈ Set.Ico (0:ℝ) T, WeakMomentum.velocityPair (v t) φ - WeakMomentum.velocityPair (u t) φ =
      ∫ r in 0..t, WeakMomentum.momentumRate ν (v r) φ - WeakMomentum.momentumRate ν (u r) φ := by
  have hi : WeakMomentum.velocityPair (v 0) φ = WeakMomentum.velocityPair (u 0) φ := by
    rw [front.initial]
    exact WeakMomentum.velocityPair_congr hn
  intro t ht
  rcases ht.1.eq_or_lt with he | hp
  · subst t
    simp [hi]
  · obtain ⟨hv,ev⟩ := WeakMomentum.euclidean_momentum_increment e le_rfl hp
      ENNReal.ofReal_lt_top φ hφ kφ dφ
    obtain ⟨hu,eu⟩ := periodic_front_momentum_increment front le_rfl hp ht.2 φ hφ kφ dφ
    rw [intervalIntegral.integral_sub hv hu, ← ev, ← eu, hi]
    ring

/-- For each compact solenoidal test, a single radius threshold works
throughout the smooth periodic lifetime. The tested difference at time t
is exactly the integrated difference of the two physical momentum rates. -/
theorem localized_velocity_difference_of_A {ν T : ℝ} (hA : AllDimensions.NSE_A 3 ν)
    {b : Field} {u : Velocity} {p : Pressure} (hT : 0 < T)
    (front : InitialClassicalFront ν T b u p) :
    ∃ (a : ℕ → Euclidean.Datum 3) (v : ℕ → Euclidean.Velocity 3) (q : ℕ → Euclidean.Pressure 3),
      (∀ n, Euclidean.Evolution ν (a n) (v n) (q n) ⊤) ∧
      (∀ n, tsupport (a n).value ⊆ Metric.closedBall 0 (3*((n:ℝ)+1))) ∧
      ∀ φ : Field, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, Euclidean.divergence φ x = 0) →
        ∀ᶠ n in atTop, ∀ t ∈ Set.Ico (0:ℝ) T,
          WeakMomentum.velocityPair (v n t) φ - WeakMomentum.velocityPair (u t) φ =
            ∫ r in 0..t, WeakMomentum.momentumRate ν (v n r) φ - WeakMomentum.momentumRate ν (u r) φ := by
  have h0 : (0 : ℝ) ∈ Set.Ico 0 T := ⟨le_rfl, hT⟩
  have hb := initial_front_smooth_slices ν T b u p front 0 h0
  rw [front.initial] at hb
  obtain ⟨a,v,q,hs,ks,eq⟩ := localized_wholeSpace_comparison_of_A hA b hb
  refine ⟨a,v,q,hs,ks,?_⟩
  intro φ hφ kφ dφ
  filter_upwards [eq (tsupport φ) kφ] with n hn
  exact velocity_difference_on_initial_support front (hs n) φ hφ kφ dφ hn


#print axioms periodic_front_momentum_increment
#print axioms localized_velocity_difference_of_A

/-- The signed loss in the three vorticity tests of the localized velocity.
Each test is formed from the terminal periodic slice and held fixed during
the integration. -/
noncomputable def vorticityTestDeficit (ν : ℝ) (u v : Velocity) (s : ℝ) : ℝ :=
  -(∑ k : Fin 3, ∫ r in 0..s,
    WeakMomentum.momentumRate ν (v r) (Vorticity.restartTest (u s) k) -
      WeakMomentum.momentumRate ν (u r) (Vorticity.restartTest (u s) k))

noncomputable def vorticityComparisonBudget (ν : ℝ) (u v : Velocity) (s : ℝ) : ℝ :=
  Vorticity.cutoffEnstrophy (v s) + 2 * vorticityTestDeficit ν u v s

/-- If whole-space regularity holds, a finite periodic endpoint forces a
quantitative lower bound on the enstrophy and three integrated test errors
of the actual localized solutions. No velocity convergence premise is needed. -/
theorem finite_front_localized_vorticity_budget_of_A {ν : ℝ} (hν : 0 < ν)
    (hA : AllDimensions.NSE_A 3 ν) {b : Field} {u : Velocity} {p : Pressure} {τ : ℝ≥0∞}
    (front : MaximalClassicalFront ν b u p τ) (hτ : τ < ⊤) :
    ∃ (a : ℕ → Euclidean.Datum 3) (v : ℕ → Euclidean.Velocity 3) (q : ℕ → Euclidean.Pressure 3),
      (∀ n, Euclidean.Evolution ν (a n) (v n) (q n) ⊤) ∧
      (∀ n, tsupport (a n).value ⊆ Metric.closedBall 0 (3*((n:ℝ)+1))) ∧
      (∀ n, Set.EqOn (v n 0) b (Metric.closedBall 0 ((n:ℝ)+1))) ∧
      ∀ n : ℕ, 2 ≤ n → ∀ s ∈ Set.Ico (0:ℝ) τ.toReal,
        physicalDissipation (u s) ≤ vorticityComparisonBudget ν u (v n) s ∧
        localGalerkinTime ν (max (vorticityComparisonBudget ν u (v n) s) 0) ≤ τ.toReal - s := by
  have hT := ENNReal.toReal_pos front.lifetime_pos.ne' hτ.ne
  have win := maximal_classical_front_restrict_le ν τ.toReal b u p τ front hT
    (by rw [ENNReal.ofReal_toReal hτ.ne])
  have hb := initial_front_smooth_slices ν τ.toReal b u p win 0 ⟨le_rfl,hT⟩
  rw [win.initial] at hb
  obtain ⟨a,v,q,sol,supp,init,_,_⟩ := localized_wholeSpace_heat_comparison_of_A hA b hb
  refine ⟨a,v,q,sol,supp,init,?_⟩
  intro n hnSize s hs
  have hu := initial_front_smooth_slices ν τ.toReal b u p win s hs
  let φ (k : Fin 3) := Vorticity.restartTest (u s) k
  let err (n : ℕ) (k : Fin 3) :=
    ∫ r in 0..s, WeakMomentum.momentumRate ν (v n r) (φ k) - WeakMomentum.momentumRate ν (u r) (φ k)
  have hn (k : Fin 3) :
      WeakMomentum.velocityPair (v n s) (φ k) - WeakMomentum.velocityPair (u s) (φ k) = err n k := by
    obtain ⟨sm,ks,ds⟩ := Vorticity.restartTest_admissible hu.smooth k
    apply velocity_difference_on_initial_support win (sol n) (φ k) sm ks ds _ s hs
    exact (init n).mono ((Vorticity.restartTest_support _ _).trans
      (Metric.closedBall_subset_closedBall (by have := (Nat.cast_le (α := ℝ)).mpr hnSize; push_cast at this; linarith)))
  have hv : ContDiff ℝ ∞ (v n s) := contDiffOn_univ.mp
    ((sol n).velocity_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨hs.1, ENNReal.ofReal_lt_top⟩))
  have small := Vorticity.dissipation_le_comparison_and_test_errors hu hv
  have neg (k : Fin 3) :
      WeakMomentum.velocityPair (u s) (φ k) - WeakMomentum.velocityPair (v n s) (φ k) = -err n k := by
    rw [← hn k]
    ring
  change physicalDissipation (u s) ≤ Vorticity.cutoffEnstrophy (v n s) + 2 * ∑ k : Fin 3,
      (WeakMomentum.velocityPair (u s) (φ k) - WeakMomentum.velocityPair (v n s) (φ k)) at small
  simp only [neg, Finset.sum_neg_distrib, mul_neg, ← sub_eq_add_neg] at small
  have hbudget : physicalDissipation (u s) ≤ vorticityComparisonBudget ν u (v n) s := by
    simpa only [vorticityComparisonBudget, vorticityTestDeficit, mul_neg, ← sub_eq_add_neg] using small
  refine ⟨hbudget, ?_⟩
  let R := max (vorticityComparisonBudget ν u (v n) s) 0
  by_contra! hshort
  have large := periodic_terminal_dissipation_exceeds hν (le_max_right _ 0) front hτ s hs.1 hs.2
    (show τ.toReal < s + localGalerkinTime ν R by linarith only [hshort])
  exact large.not_ge (hbudget.trans (le_max_left _ _))

#print axioms finite_front_localized_vorticity_budget_of_A

/-- A hypothetical finite endpoint forces the integrated vorticity test
deficit to diverge even for one fixed global comparison with datum
supported in the radius-nine ball. -/
theorem finite_front_forces_fixed_localized_deficit {ν : ℝ} (hν : 0 < ν)
    (hA : AllDimensions.NSE_A 3 ν) {b : Field} {u : Velocity} {p : Pressure} {τ : ℝ≥0∞}
    (front : MaximalClassicalFront ν b u p τ) (hτ : τ < ⊤) :
    ∃ (a : Euclidean.Datum 3) (v : Euclidean.Velocity 3) (q : Euclidean.Pressure 3),
      Euclidean.Evolution ν a v q ⊤ ∧ tsupport a.value ⊆ Metric.closedBall 0 9 ∧
      Set.EqOn a.value b (Metric.closedBall 0 3) ∧
      ∀ L : ℝ, ∃ δ > 0, ∀ s ∈ Set.Ico (0:ℝ) τ.toReal, τ.toReal - δ < s →
        L < vorticityTestDeficit ν u v s := by
  obtain ⟨a,v,q,sol,supp,init,bound⟩ := finite_front_localized_vorticity_budget_of_A hν hA front hτ
  refine ⟨a 2, v 2, q 2, sol 2, by convert supp 2 using 1; norm_num, ?_, ?_⟩
  · have hi := init 2
    rw [(sol 2).initial] at hi
    convert hi using 1
    norm_num
  let T := τ.toReal
  have hT : 0 < T := ENNReal.toReal_pos front.lifetime_pos.ne' hτ.ne
  have hc := (Vorticity.euclidean_cutoffEnstrophy_continuousOn (sol 2)).mono
    (show Set.Icc (T/2) T ⊆ Set.Ioi 0 from fun _ hs => (half_pos hT).trans_le hs.1)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  intro L
  let R := max (C + 2*L) 0
  have hr : 0 ≤ R := le_max_right _ _
  let h := localGalerkinTime ν R
  refine ⟨min (T/2) h, lt_min (half_pos hT) (localGalerkinTime_pos hν hr), ?_⟩
  intro s hs hnear
  have hlow : T/2 ≤ s := by linarith only [hnear, min_le_left (T/2) h]
  have hcross : T < s + localGalerkinTime ν R := by linarith only [hnear, min_le_right (T/2) h]
  have large := periodic_terminal_dissipation_exceeds hν hr front hτ s hs.1 hs.2 hcross
  have H := (bound 2 le_rfl s hs).1
  change physicalDissipation (u s) ≤ Vorticity.cutoffEnstrophy (v 2 s) + 2 * vorticityTestDeficit ν u (v 2) s at H
  have he := (le_abs_self _).trans (hC s ⟨hlow, hs.2.le⟩)
  linarith only [H, he, large, (le_max_left (C+2*L) 0 : C+2*L ≤ R)]

#print axioms finite_front_forces_fixed_localized_deficit

end D1Transfer
