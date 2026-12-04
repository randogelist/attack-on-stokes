import PlanarExpandingSquares
import PlanarFourierSums
import ModifiedNSE.DimensionInitial

namespace D1Transfer.PlanarSquares
open ModifiedNSE MeasureTheory Set
open scoped ContDiff

private abbrev X := Euclidean.Space 2
private abbrev Q := Periodic.Torus 2
private noncomputable abbrev K := 2 * Real.pi
private noncomputable abbrev proj (i : Fin 2) : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
private noncomputable abbrev lapField (v : Physical.Field 2) (q : Q) : X :=
  WithLp.toLp 2 (fun i => torusComponentLaplacian v i q)

private theorem torus_cont {E : Type*} [TopologicalSpace E] {f : Q → E}
    (h : Continuous (fun x : X => f (Periodic.quotientPoint x))) : Continuous f := by
  let q : (Fin 2 → ℝ) → Q := fun x j => (x j : UnitAddCircle)
  have circ : IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  have quot : IsOpenQuotientMap q := IsOpenQuotientMap.piMap (fun _ : Fin 2 => circ)
  exact quot.continuous_comp_iff.mp (h.comp (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)))

private theorem twice_smooth (f : Q → ℝ)
    (sf : ContDiff ℝ ∞ (fun x : X => f (Periodic.quotientPoint x))) (j : Fin 2) :
    ContDiff ℝ ∞ (fun x : X => Periodic.coordinateDerivative
      (Periodic.coordinateDerivative f j) j (Periodic.quotientPoint x)) :=
  coordinate_smooth _ (coordinate_smooth f sf j) j

private theorem lap_cont {v : Physical.Field 2}
    (sm : ContDiff ℝ ∞ (fun x : X => v (Periodic.quotientPoint x))) : Continuous (lapField v) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  exact torus_cont (continuous_finsetSum _ (fun j _ =>
    (twice_smooth (fun y => v y i) ((proj i).contDiff.comp sm) j).continuous))

private theorem coefficient_laplacian {v : Physical.Field 2}
    (sm : ContDiff ℝ ∞ (fun x : X => v (Periodic.quotientPoint x))) (i : Fin 2) (k : Mode 2) :
    Physical.coeff (lapField v) k i = ((-(K^2 * (latticeSq k : ℝ)) : ℝ) : ℂ) * Physical.coeff v k i := by
  let f (z : Q) := v z i
  let D (j : Fin 2) := Periodic.coordinateDerivative (Periodic.coordinateDerivative f j) j
  let F (g : Q → ℝ) := UnitAddTorus.mFourierCoeff (fun y => (g y : ℂ)) k
  have sf : ContDiff ℝ ∞ (fun x : X => f (Periodic.quotientPoint x)) := (proj i).contDiff.comp sm
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm
  have mult (g : Q → ℝ) (sg : ContDiff ℝ ∞ (fun x : X => g (Periodic.quotientPoint x))) (j : Fin 2) :
      F (Periodic.coordinateDerivative g j) = (((K * (k j : ℝ) : ℝ) : ℂ) * Complex.I) * F g :=
    DimensionInitial.coefficient_coordinateDerivative g (sg.comp e.contDiff) j k
  have hd (j : Fin 2) : F (D j) = ((-(K^2*(k j : ℝ)^2) : ℝ) : ℂ) * F f := by
    rw [show D j = _ from rfl, mult _ (coordinate_smooth f sf j), mult f sf]
    push_cast
    linear_combination ((2*(Real.pi:ℂ))*(k j:ℂ))^2 * F f * Complex.I_sq
  have cont (j : Fin 2) : Continuous (D j) := torus_cont (twice_smooth f sf j).continuous
  have whole : Physical.coeff (lapField v) k i = F (D 0) + F (D 1) := by
    change (∫ y, UnitAddTorus.mFourier (-k) y • ((torusComponentLaplacian v i y : ℝ) : ℂ)
      ∂Measure.pi (fun _ : Fin 2 => AddCircle.haarAddCircle)) = _
    simp only [torusComponentLaplacian,Fin.sum_univ_two,Complex.ofReal_add,smul_add]
    apply integral_add
    all_goals
      apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
      exact (UnitAddTorus.mFourier (-k)).continuous.smul (Complex.continuous_ofReal.comp (cont _))
  rw [whole,hd,hd]
  simp only [latticeSq,Fin.sum_univ_two,Int.cast_add,Int.cast_pow,Complex.ofReal_neg,
    Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_pow]
  change _ = _ * F f
  ring

private theorem component_bessel (v : Physical.Field 2) (hv : Continuous v) (i : Fin 2)
    (s : Finset (Mode 2)) : ∑ k ∈ s, ‖Physical.coeff v k i‖^2 ≤ ∫ q, ‖v q‖^2 := by
  let f (q : Q) : ℂ := (v q i : ℝ)
  have hc : Continuous f := Complex.continuous_ofReal.comp ((proj i).continuous.comp hv)
  have b := InitialEnergy.scalar_cutoff_le f (hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) s
  simp only [Complex.normSq_eq_norm_sq] at b
  apply b.trans
  apply integral_mono ((hc.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hv.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  intro q
  exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [f] using PiLp.norm_apply_le (v q) i) 2

/-- At every smooth slice the physical absolute Fourier sum is controlled by
ordinary cell energy and the physical Laplacian, with no radius-dependent constant. -/
theorem square_slice_fourier_bound {R : ℝ} (hR : 1 ≤ R) {v : Physical.Field 2}
    (sm : ContDiff ℝ ∞ (fun x : X => v (Periodic.quotientPoint x))) (i : Fin 2) (s : Finset (Mode 2)) :
    ((K*R)⁻¹ * ∑ k ∈ s, ‖Physical.coeff v k i‖)^2 ≤ (128/K^2) *
      ((∫ x in cell R, ‖squareSlice R v x‖^2) +
        ∫ x in cell R, ‖Euclidean.laplacian (squareSlice R v) x‖^2) := by
  let c := (K*R)⁻¹
  have pos : 0 < R := by linarith
  have hk : 0 < K := by dsimp [K]; positivity
  have hc : 0 < c := inv_pos.mpr (mul_pos hk pos)
  have hn (k : Mode 2) : 0 ≤ (latticeSq k : ℝ) := by unfold latticeSq; positivity
  have hl (k : Mode 2) : ((latticeSq k : ℝ) / R^2) * ‖Physical.coeff v k i‖ =
      c^2 * ‖Physical.coeff (lapField v) k i‖ := by
    rw [coefficient_laplacian sm, norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_neg,
      abs_of_nonneg (mul_nonneg (sq_nonneg K) (hn k))]
    dsimp only [c]
    field_simp
  have sum := square_fourier_sum_bound hR s (fun k => Physical.coeff v k i)
  have bound : (∑ k ∈ s, ((1 + (latticeSq k : ℝ)/R^2)*‖Physical.coeff v k i‖)^2) ≤
      2*((∫ q, ‖v q‖^2) + c^4 * ∫ q, ‖lapField v q‖^2) := by
    calc
      _ ≤ ∑ k ∈ s, 2 * (‖Physical.coeff v k i‖^2 + c^4 * ‖Physical.coeff (lapField v) k i‖^2) := by
        apply Finset.sum_le_sum
        intro k _
        rw [add_mul,one_mul,hl]
        nlinarith only [sq_nonneg (‖Physical.coeff v k i‖ - c^2 * ‖Physical.coeff (lapField v) k i‖)]
      _ = 2 * ((∑ k ∈ s, ‖Physical.coeff v k i‖^2) + c^4 * ∑ k ∈ s, ‖Physical.coeff (lapField v) k i‖^2) := by
        simp only [Finset.mul_sum,Finset.sum_add_distrib,mul_add]
      _ ≤ _ := by
        gcongr
        · exact component_bessel v (torus_cont sm.continuous) i s
        · exact component_bessel _ (lap_cont sm) i s
  have he (x : X) : Euclidean.laplacian (squareSlice R v) x = c^2 • squareSlice R (lapField v) x := by
    ext j
    rw [square_laplacian_component R v sm j x]
    change c^3 * torusComponentLaplacian v j _ = c^2 * (c * torusComponentLaplacian v j _)
    ring
  have lap : (∫ x in cell R, ‖Euclidean.laplacian (squareSlice R v) x‖^2) = c^4 * ∫ q, ‖lapField v q‖^2 := by
    simp_rw [he,norm_smul,Real.norm_of_nonneg (sq_nonneg c),mul_pow,← pow_mul]
    rw [integral_const_mul,energy_integral pos]
  rw [lap,energy_integral pos,mul_pow]
  calc
    _ ≤ c^2 * ((64*R^2) * (2*((∫ q, ‖v q‖^2) + c^4 * ∫ q, ‖lapField v q‖^2))) :=
      mul_le_mul_of_nonneg_left (sum.trans (mul_le_mul_of_nonneg_left bound (by positivity))) (sq_nonneg c)
    _ = _ := by dsimp only [c]; field_simp; ring

#print axioms square_slice_fourier_bound
private theorem eval_le_absolute_sum {v : Physical.Field 2} (hv : Continuous v) (i : Fin 2)
    (hs : Summable (fun k => ‖Physical.coeff v k i‖)) (q : Q) :
    |v q i| ≤ ∑' k, ‖Physical.coeff v k i‖ := by
  let f : C(Q,ℂ) := ⟨fun z => (v z i : ℝ), Complex.continuous_ofReal.comp ((proj i).continuous.comp hv)⟩
  have hc : Summable (UnitAddTorus.mFourierCoeff f) := hs.of_norm
  have h := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hc q
  have he (k : Mode 2) : ‖UnitAddTorus.mFourierCoeff f k • UnitAddTorus.mFourier k q‖ ≤
      ‖Physical.coeff v k i‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (((UnitAddTorus.mFourier k).norm_coe_le_norm q).trans
      (UnitAddTorus.mFourier_norm (n := k)).le)
  have hn := (norm_tsum_le_tsum_norm (hs.of_nonneg_of_le (fun _ => norm_nonneg _) he)).trans
    (Summable.tsum_le_tsum (fun k => he k) (hs.of_nonneg_of_le (fun _ => norm_nonneg _) he) hs)
  rw [h.tsum_eq] at hn
  simpa [f,Real.norm_eq_abs] using hn

/-- Any uniform bound on the rescaled finite Fourier sums controls the full
absolute Fourier series and the physical velocity at each point. -/
theorem square_slice_absolute_bound {R B : ℝ} (hR : 0 < R) {v : Physical.Field 2}
    (sm : ContDiff ℝ ∞ (fun x : X => v (Periodic.quotientPoint x))) (i : Fin 2)
    (fin : ∀ s : Finset (Mode 2), ((K*R)⁻¹ * ∑ k ∈ s, ‖Physical.coeff v k i‖)^2 ≤ B) :
    Summable (fun k => ‖Physical.coeff v k i‖) ∧
      ((K*R)⁻¹ * ∑' k, ‖Physical.coeff v k i‖)^2 ≤ B ∧
      ∀ x : X, |squareSlice R v x i|^2 ≤ B := by
  let c := (K*R)⁻¹
  have hc : 0 < c := by dsimp [c,K]; positivity
  have nn (k : Mode 2) : 0 ≤ ‖Physical.coeff v k i‖ := norm_nonneg _
  have bound (s : Finset (Mode 2)) : ∑ k ∈ s, ‖Physical.coeff v k i‖ ≤ Real.sqrt (B) / c := by
    apply (le_div_iff₀ hc).mpr
    rw [mul_comm]
    exact Real.le_sqrt_of_sq_le (fin s)
  have hs := summable_of_sum_le nn bound
  have absSum : (c * ∑' k, ‖Physical.coeff v k i‖)^2 ≤ B :=
    le_of_tendsto ((tendsto_const_nhds.mul hs.hasSum).pow 2) (Filter.Eventually.of_forall fin)
  refine ⟨hs,absSum,fun x => ?_⟩
  change |c * v (Periodic.quotientPoint (c • x)) i|^2 ≤ B
  rw [abs_mul,abs_of_pos hc]
  exact (pow_le_pow_left₀ (mul_nonneg hc.le (abs_nonneg _)) (mul_le_mul_of_nonneg_left
    (eval_le_absolute_sum (torus_cont sm.continuous) i hs _) hc.le) 2).trans absSum

/-- At fixed viscosity one integrable time majorant bounds the squared absolute
Fourier sum and each squared physical velocity component everywhere. Its integral
on [0,H] is bounded by the same affine function of H on all expanding squares. -/
theorem square_fourier_window_budget {ν : ℝ} (hν : 0 < ν) (a : Euclidean.Datum 2) :
    ∃ E B : ℝ, ∀ R ≥ 1, ∀ {u : Physical.Velocity 2} {p : Periodic.Pressure 2},
      (∀ T : ℝ, 0 < T → Periodic.ClassicalOn ν (squareDatum R a) u p T) →
      ∃ G : ℝ → ℝ, (∀ H ≥ 0, IntervalIntegrable G volume 0 H ∧ (∫ t in 0..H, G t) ≤ E*H+B) ∧
        ∀ t ≥ 0, ∀ i : Fin 2,
          let c := (K*R)⁻¹
          let v := u (c^2*t)
          Summable (fun k => ‖Physical.coeff v k i‖) ∧
            (c * ∑' k, ‖Physical.coeff v k i‖)^2 ≤ G t ∧
            ∀ x : X, |squareVelocity R u t x i|^2 ≤ G t := by
  obtain ⟨C,hC⟩ := initial_H1 a
  obtain ⟨D,hD⟩ := square_laplacian_budget hν a
  let L := 128 / K^2
  have hL : 0 ≤ L := by dsimp [L,K]; positivity
  refine ⟨L*C,L*D,?_⟩
  intro R hR u p front
  let c := (K*R)⁻¹
  have pos : 0 < R := by linarith
  let J (t : ℝ) := ∫ x in cell R, ‖Euclidean.laplacian (squareVelocity R u t) x‖^2
  let G (t : ℝ) := L * (C + J t)
  refine ⟨G,?_,?_⟩
  · intro H hH
    have hj : IntervalIntegrable J volume 0 H := square_laplacian_intervalIntegrable front hH
    have hconst : IntervalIntegrable (fun _ : ℝ => C) volume 0 H := intervalIntegrable_const
    refine ⟨(hconst.add hj).const_mul L,?_⟩
    simp only [G,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hconst hj,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    have hb := hD R hR front H hH
    change (∫ t in 0..H, J t) ≤ D at hb
    nlinarith only [mul_le_mul_of_nonneg_left hb hL]
  · intro t ht i
    let v := u (c^2*t)
    have sm := smooth_slice front (mul_nonneg (sq_nonneg c) ht)
    have en := (square_energy_le_initial hν pos front ht).trans (le_trans
      (le_add_of_nonneg_right (show 0 ≤ ∫ x in cell R, gradientSquare (squareSlice R (squareDatum R a)) x from
        integral_nonneg (fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))) (hC R hR))
    have fin (s : Finset (Mode 2)) : (c * ∑ k ∈ s, ‖Physical.coeff v k i‖)^2 ≤ G t :=
      (square_slice_fourier_bound hR sm i s).trans (mul_le_mul_of_nonneg_left (add_le_add en (le_refl (J t))) hL)
    exact square_slice_absolute_bound pos sm i fin

#print axioms square_fourier_window_budget

end D1Transfer.PlanarSquares
