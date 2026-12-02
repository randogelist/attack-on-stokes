import PlanarPeriodicRestart
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

namespace D1Transfer.PlanarSquares
open ModifiedNSE MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal

private abbrev X := Euclidean.Space 2
private abbrev Q := Periodic.Torus 2
private noncomputable abbrev k := 2 * Real.pi
private def vec (x y : ℝ) : X := WithLp.toLp 2 ![x,y]
private noncomputable abbrev proj (i : Fin 2) : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i

private theorem sinPer : Function.Periodic (fun x : ℝ => Real.sin (k*x)) 1 := by
  intro x
  dsimp only
  rw [mul_add, mul_one]
  exact Real.sin_periodic _
private theorem cosPer : Function.Periodic (fun x : ℝ => Real.cos (k*x)) 1 := by
  intro x
  dsimp only
  rw [mul_add, mul_one]
  exact Real.cos_periodic _

private noncomputable def S (x : UnitAddCircle) := sinPer.lift x
private noncomputable def C (x : UnitAddCircle) := cosPer.lift x
private theorem S_coe (x : ℝ) : S (x : UnitAddCircle) = Real.sin (k*x) := sinPer.lift_coe x
private theorem C_coe (x : ℝ) : C (x : UnitAddCircle) = Real.cos (k*x) := cosPer.lift_coe x

private noncomputable def foldPoint (R : ℝ) (y : Q) : X := vec (R*S (y 0)) (R*S (y 1))

/-- Unit-torus initial velocity for a physical square of side 2πR. -/
noncomputable def squareDatum (R : ℝ) (a : Euclidean.Datum 2) (y : Q) : X :=
  (k*R) • vec (C (y 1) * a.value (foldPoint R y) 0) (C (y 0) * a.value (foldPoint R y) 1)

private theorem smoothVec {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : F → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (fun x => vec (f x) (g x)) := by
  apply (PiLp.contDiff_toLp (p := 2) (𝕜 := ℝ)).comp
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact hf
  · exact hg

private theorem fold_lift (R : ℝ) (x : X) : foldPoint R (Periodic.quotientPoint x) =
    vec (R*Real.sin (k*x 0)) (R*Real.sin (k*x 1)) := by
  simp [foldPoint, Periodic.quotientPoint, S_coe]

private theorem datum_smooth (R : ℝ) (a : Euclidean.Datum 2) :
    ContDiff ℝ ∞ (fun x : X => squareDatum R a (Periodic.quotientPoint x)) := by
  have sm (i : Fin 2) : ContDiff ℝ ∞ (fun x : X => k*x i) := contDiff_const.mul (proj i).contDiff
  have f : ContDiff ℝ ∞ (fun x : X => foldPoint R (Periodic.quotientPoint x)) := by
    simp_rw [fold_lift]
    exact smoothVec (contDiff_const.mul (sm 0).sin) (contDiff_const.mul (sm 1).sin)
  have c (i : Fin 2) : ContDiff ℝ ∞ (fun x : X => C ((Periodic.quotientPoint x) i)) := by
    change ContDiff ℝ ∞ (fun x : X => C (x i : UnitAddCircle))
    simp_rw [C_coe]
    exact (sm i).cos
  have v (i : Fin 2) := (proj i).contDiff.comp ((a.value.smooth ⊤).comp f)
  exact (contDiff_const (c := k*R)).smul (smoothVec ((c 1).mul (v 0)) ((c 0).mul (v 1)))

private theorem datum_mean (R : ℝ) (a : Euclidean.Datum 2) : (∫ y, squareDatum R a y) = 0 := by
  let h : Q := fun _ => ((1/2 : ℝ) : UnitAddCircle)
  have reflection (x : UnitAddCircle) :
      S (((1/2 : ℝ) : UnitAddCircle) - x) = S x ∧ C (((1/2 : ℝ) : UnitAddCircle) - x) = -C x := by
    obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective x
    change S (((1/2 : ℝ) : UnitAddCircle) - (r : UnitAddCircle)) = _ ∧ C _ = _
    rw [← AddCircle.coe_sub, S_coe, S_coe, C_coe, C_coe, show k*(1/2-r) = Real.pi-k*r by dsimp [k]; ring]
    exact ⟨Real.sin_pi_sub _,Real.cos_pi_sub _⟩
  have odd (y : Q) : squareDatum R a (h-y) = -squareDatum R a y := by
    have H (i : Fin 2) := reflection (y i)
    have he : foldPoint R (h-y) = foldPoint R y := by
      unfold foldPoint
      simp only [Pi.sub_apply,h,(H _).1]
    unfold squareDatum
    rw [he]
    simp only [Pi.sub_apply,h,(H _).2,neg_mul]
    ext i
    fin_cases i <;> simp [vec, PiLp.smul_apply, PiLp.neg_apply]
  have : (volume : Measure UnitAddCircle).IsNegInvariant := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
    infer_instance
  have : (volume : Measure Q).IsNegInvariant :=
    ⟨(volume_preserving_pi (ι := Fin 2) (α' := fun _ => UnitAddCircle) (β' := fun _ => UnitAddCircle) (fun _ => Measure.measurePreserving_neg (volume : Measure UnitAddCircle))).map_eq⟩
  have H := integral_sub_left_eq_self (μ := volume) (squareDatum R a) h
  simp_rw [odd] at H
  rw [integral_neg] at H
  ext i
  exact eq_zero_of_neg_eq (congrArg (fun z : X => z i) H)

private theorem hasDeriv_S (b : UnitAddCircle) :
    HasDerivAt (fun r : ℝ => S (b + (r : UnitAddCircle))) (k * C b) 0 := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective b
  change HasDerivAt (fun r : ℝ => S ((x : UnitAddCircle) + (r : UnitAddCircle))) _ _
  simp_rw [← AddCircle.coe_add, S_coe, C_coe]
  simpa [mul_comm] using (((hasDerivAt_id (0:ℝ)).const_add x).const_mul k).sin

private theorem hasDeriv_vec {f g : ℝ → ℝ} {a b : ℝ}
    (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0) :
    HasDerivAt (fun t => vec (f t) (g t)) (vec a b) 0 := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm
  have H : HasDerivAt (fun t => ![f t,g t]) ![a,b] 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hf
    · exact hg
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 H

theorem squareDatum_admissible (R : ℝ) (a : Euclidean.Datum 2) : Periodic.Admissible (squareDatum R a) := by
  refine ⟨datum_smooth R a, ?_, datum_mean R a⟩
  intro y
  let line (j : Fin 2) (r : ℝ) := Function.update y j (y j + (r : UnitAddCircle))
  have hz (j : Fin 2) : line j 0 = y := by simp [line]
  have axis (j : Fin 2) : HasDerivAt (fun r => foldPoint R (line j r))
      ((R * (k*C (y j))) • Euclidean.basis j) 0 := by
    fin_cases j
    · have h := hasDeriv_vec ((hasDeriv_S (y 0)).const_mul R) (hasDerivAt_const (0:ℝ) (R * S (y 1)))
      convert h using 1
      · funext r
        simp [foldPoint, line]
      · ext i
        fin_cases i <;> simp [vec, Euclidean.basis, PiLp.smul_apply]
    · have h := hasDeriv_vec (hasDerivAt_const (0:ℝ) (R * S (y 0))) ((hasDeriv_S (y 1)).const_mul R)
      convert h using 1
      · funext r
        simp [foldPoint, line]
      · ext i
        fin_cases i <;> simp [vec, Euclidean.basis, PiLp.smul_apply]
  let d (j : Fin 2) := Euclidean.spatialDerivative a.value j (foldPoint R y) j
  have hd (j : Fin 2) : HasDerivAt (fun r => a.value (foldPoint R (line j r)) j)
      ((R * (k*C (y j))) * d j) 0 := by
    have H := (proj j).hasFDerivAt.comp_hasDerivAt 0
      (((a.value.smooth ⊤).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 (axis j))
    simpa [hz, Function.comp_def, map_smul, smul_eq_mul, proj, d, Euclidean.spatialDerivative] using H
  have first : Periodic.coordinateDerivative (fun z => squareDatum R a z 0) 0 y =
      (k*R) * (C (y 1) * ((R*(k*C (y 0)))*d 0)) := by
    have h := (((hd 0).const_mul (C (y 1))).const_mul (k*R)).deriv
    simpa only [Periodic.coordinateDerivative, squareDatum, vec, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, WithLp.ofLp_toLp, Function.update_of_ne (by decide : (1:Fin 2) ≠ 0), line] using h
  have second : Periodic.coordinateDerivative (fun z => squareDatum R a z 1) 1 y =
      (k*R) * (C (y 0) * ((R*(k*C (y 1)))*d 1)) := by
    have h := (((hd 1).const_mul (C (y 0))).const_mul (k*R)).deriv
    simpa [Periodic.coordinateDerivative, squareDatum, vec, PiLp.smul_apply, line] using h
  have div := a.divergence_free (foldPoint R y)
  change (∑ j : Fin 2, d j) = 0 at div
  rw [Fin.sum_univ_two] at div
  rw [Periodic.divergence, Fin.sum_univ_two, first, second]
  linear_combination ((k*R)*R*k*C (y 0)*C (y 1))*div

#print axioms squareDatum_admissible

private noncomputable def chart (h : ℝ) (x : X) :=
  vec (x 0 * Real.sinc (h*x 0)) (x 1 * Real.sinc (h*x 1))

private noncomputable def traceValue (h : ℝ) (a : Euclidean.Datum 2) (x : X) :=
  vec (Real.cos (h*x 1) * a.value (chart h x) 0)
      (Real.cos (h*x 0) * a.value (chart h x) 1)

private theorem trace_zero (a : Euclidean.Datum 2) (x : X) : traceValue 0 a x = a.value x := by
  have hc : chart 0 x = x := by ext i; fin_cases i <;> simp [chart, vec, Real.sinc_zero]
  ext i
  fin_cases i <;> simp [traceValue, hc, vec]

private theorem continuous_vec {E : Type} [TopologicalSpace E] {f g : E → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => vec (f x) (g x)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact hf
  · exact hg

private theorem trace_continuous (a : Euclidean.Datum 2) :
    Continuous (fun z : ℝ × X => traceValue z.1 a z.2) := by
  have c (i : Fin 2) := (proj i).continuous.comp (continuous_snd (X := ℝ) (Y := X))
  have p (i : Fin 2) := continuous_fst.mul (c i)
  have f : Continuous (fun z : ℝ × X => chart z.1 z.2) :=
    continuous_vec ((c 0).mul (Real.continuous_sinc.comp (p 0))) ((c 1).mul (Real.continuous_sinc.comp (p 1)))
  have v (i : Fin 2) := (proj i).continuous.comp ((a.value.smooth ⊤).continuous.comp f)
  exact continuous_vec ((Real.continuous_cos.comp (p 1)).mul (v 0)) ((Real.continuous_cos.comp (p 0)).mul (v 1))

private theorem trace_formula {R : ℝ} (hR : 0 < R) (a : Euclidean.Datum 2) (x : X) :
    (k*R)⁻¹ • squareDatum R a (Periodic.quotientPoint ((k*R)⁻¹ • x)) = traceValue R⁻¹ a x := by
  have hk : k ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have phase (v : ℝ) : k*((k*R)⁻¹*v) = R⁻¹*v := by field_simp
  have coord (v : ℝ) : R*Real.sin (R⁻¹*v) = v * Real.sinc (R⁻¹*v) := by
    by_cases hz : v = 0
    · simp [hz]
    · rw [Real.sinc_of_ne_zero (mul_ne_zero (inv_ne_zero hR.ne') hz)]
      field_simp
  have F : foldPoint R (Periodic.quotientPoint ((k*R)⁻¹ • x)) = chart R⁻¹ x := by
    simp only [fold_lift, chart, PiLp.smul_apply, smul_eq_mul, phase, coord]
  simp only [squareDatum, smul_smul, one_smul, inv_mul_cancel₀ (mul_ne_zero hk hR.ne'), F, Periodic.quotientPoint,
    C_coe, PiLp.smul_apply, smul_eq_mul, phase, traceValue]

/-- At fixed viscosity choose global native periodic solutions whose initial physical
velocities approach the given whole-space datum locally uniformly on expanding squares. -/
theorem expanding_square_solutions {ν : ℝ} (hν : 0 < ν) (a : Euclidean.Datum 2) :
    ∃ (u : ℝ → Physical.Velocity 2) (p : ℝ → Periodic.Pressure 2),
      (∀ R T : ℝ, 0 < T → Periodic.ClassicalOn ν (squareDatum R a) (u R) (p R) T) ∧
      TendstoLocallyUniformly (fun R x => (k*R)⁻¹ • u R 0 (Periodic.quotientPoint ((k*R)⁻¹ • x)))
        a.value atTop := by
  choose u p H using fun R => PlanarRestart.planar_periodic_regular hν (squareDatum_admissible R a)
  refine ⟨u,p,H,tendstoLocallyUniformly_iff_forall_tendsto.mpr ?_⟩
  intro x
  have c := (((a.value.smooth ⊤).continuous.comp continuous_snd).prodMk (trace_continuous a)).continuousAt (x := ((0:ℝ),x))
  change Tendsto _ _ (𝓝 (a.value x, traceValue 0 a x)) at c
  rw [trace_zero] at c
  have invMap : Tendsto (Prod.map (fun R : ℝ => R⁻¹) (id : X → X)) (atTop ×ˢ 𝓝 x) (𝓝 ((0:ℝ),x)) := by
    rw [nhds_prod_eq]
    exact tendsto_inv_atTop_zero.prodMap tendsto_id
  apply ((c.mono_right (nhds_le_uniformity _)).comp invMap).congr'
  filter_upwards [Filter.Eventually.prod_inl (eventually_gt_atTop (0:ℝ)) (𝓝 x)] with z hz
  simp only [Function.comp_apply, (H z.1 1 zero_lt_one).initial, trace_formula hz]
  rfl

#print axioms expanding_square_solutions

private theorem norm_mono_coords {v w : X} (h : ∀ i, |v i| ≤ |w i|) : ‖v‖ ≤ ‖w‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (h i) 2

private theorem trace_norm_le (h : ℝ) (a : Euclidean.Datum 2) (x : X) :
    ‖traceValue h a x‖ ≤ ‖a.value (chart h x)‖ := by
  apply norm_mono_coords
  intro i
  fin_cases i <;> change |Real.cos _ * _| ≤ |_|
  all_goals rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)

/-- A physical fundamental square, partitioned by its four folded centers. -/
def cell (R : ℝ) : Set X := {x | ∀ i, -(Real.pi*R/2) ≤ x i ∧ x i ≤ 3*Real.pi*R/2}

private noncomputable def center (R : ℝ) (b : Fin 2 → Bool) : X :=
  WithLp.toLp 2 (fun i => if b i then Real.pi * R else 0)

private theorem nearest_fold {R : ℝ} (hR : 0 < R) {x : X} (hx : x ∈ cell R) :
    ∃ b, ‖x - center R b‖ ≤ (Real.pi/2)*‖chart R⁻¹ x‖ := by
  let b (i : Fin 2) := decide (Real.pi*R/2 < x i)
  refine ⟨b, ?_⟩
  rw [← Real.norm_of_nonneg (show 0 ≤ Real.pi/2 by positivity), ← norm_smul]
  apply norm_mono_coords
  intro i
  have hc : chart R⁻¹ x i = R * Real.sin (x i / R) := by
    have form : chart R⁻¹ x i = x i * Real.sinc (R⁻¹ * x i) := by fin_cases i <;> rfl
    rw [form, show R⁻¹ * x i = x i / R by ring]
    by_cases hz : x i = 0
    · simp [hz]
    · rw [Real.sinc_of_ne_zero (div_ne_zero hz hR.ne')]
      field_simp
  have p := Real.pi_pos
  have near (v : ℝ) (hv : |v / R| ≤ Real.pi/2) : |v| ≤ Real.pi/2 * |R*Real.sin (v/R)| := by
    have h := Real.mul_abs_le_abs_sin hv
    rw [abs_div, abs_of_pos hR] at h
    rw [abs_mul, abs_of_pos hR]
    field_simp at h
    nlinarith
  obtain ⟨lo,hi⟩ := hx i
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hc, center,
    abs_mul (Real.pi / 2), abs_of_pos (half_pos p)]
  by_cases hb : Real.pi*R/2 < x i
  · simp only [b, decide_eq_true hb, if_true]
    have h := near (x i - Real.pi*R) (by rw [abs_le, le_div_iff₀ hR, div_le_iff₀ hR]; constructor <;> linarith)
    rwa [show (x i - Real.pi*R)/R = x i/R - Real.pi by field_simp,
      Real.sin_sub_pi, mul_neg, abs_neg] at h
  · simp only [b, decide_eq_false hb, Bool.false_eq_true, if_false, sub_zero]
    apply near
    rw [abs_le, le_div_iff₀ hR, div_le_iff₀ hR]
    constructor <;> linarith


private theorem uniform_cell_integral {E : Type*} [NormedAddCommGroup E] {K : ℝ}
    {good : ℝ → Prop} (f : ℝ → X → E)
    (decay : ∀ R, 0 < R → good R → ∀ x, (1+‖chart R⁻¹ x‖)^2 * ‖f R x‖ ≤ K) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ R, 0 < R → good R →
      (∫⁻ x in cell R, ENNReal.ofReal (‖f R x‖^2)) ≤ B := by
  let D := (Real.pi/2)^2*K
  let w (x : X) := D^2 / (1+‖x‖)^4
  let W (x : X) := ENNReal.ofReal (w x)
  have int : Integrable w := by
    have H := integrable_one_add_norm (E := X) (μ := (volume : Measure X)) (r := 4) (by norm_num)
    convert H.const_mul (D^2) using 1
    funext x
    simp [w, Real.rpow_neg (by positivity : 0 ≤ 1 + ‖x‖), div_eq_mul_inv]
  have finite : (∫⁻ x, W x) < ⊤ := by
    change (∫⁻ x, ENNReal.ofReal (w x)) < ⊤
    rw [← lintegral_enorm_of_nonneg (fun x => show 0 ≤ w x by dsimp [w]; positivity)]
    exact int.hasFiniteIntegral
  let B := ∑ _b : Fin 2 → Bool, ∫⁻ x, W x
  refine ⟨B, ENNReal.sum_lt_top.mpr (fun _ _ => finite), ?_⟩
  intro R hR hg
  let major (b : Fin 2 → Bool) (x : X) := W (x-center R b)
  have hm (b : Fin 2 → Bool) : Measurable (major b) := by
    dsimp [major,W,w]
    fun_prop
  calc
    _ ≤ ∫⁻ x in cell R, ∑ b, major b x := by
      apply setLIntegral_mono (Finset.measurable_fun_sum _ fun b _ => hm b)
      intro x hx
      obtain ⟨b,hb⟩ := nearest_fold hR hx
      apply le_trans _ (Finset.single_le_sum (f := fun b => major b x) (fun _ _ => bot_le) (Finset.mem_univ b))
      apply ENNReal.ofReal_le_ofReal
      have h := decay R hR hg x
      have H : 1+‖x-center R b‖ ≤ (Real.pi/2)*(1+‖chart R⁻¹ x‖) := by linarith [Real.pi_gt_three]
      have hpow := pow_le_pow_left₀ (by positivity) H 2
      have bound : (1+‖x-center R b‖)^2 * ‖f R x‖ ≤ D := by
        calc
          _ ≤ ((Real.pi/2)*(1+‖chart R⁻¹ x‖))^2 * ‖f R x‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
          _ = (Real.pi/2)^2 * ((1+‖chart R⁻¹ x‖)^2 * ‖f R x‖) := by ring
          _ ≤ D := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      change ‖f R x‖^2 ≤ D^2 / (1+‖x-center R b‖)^4
      rw [le_div_iff₀ (by positivity)]
      convert pow_le_pow_left₀ (by positivity) bound 2 using 1
      ring
    _ ≤ ∫⁻ x, ∑ b, major b x := setLIntegral_le_lintegral _ _
    _ = B := by
      rw [lintegral_finsetSum _ (fun b _ => hm b)]
      apply Finset.sum_congr rfl
      intro b _
      simpa only [major, sub_eq_add_neg] using lintegral_add_right_eq_self (μ := (volume : Measure X)) W (-center R b)

/-- Uniform ordinary-volume kinetic energy of the initial physical fields over
a full period cell. The bound depends only on the Schwartz datum. -/
theorem square_initial_energy (a : Euclidean.Datum 2) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ R, 0 < R →
      (∫⁻ x in cell R, ENNReal.ofReal (‖(k*R)⁻¹ • squareDatum R a
        (Periodic.quotientPoint ((k*R)⁻¹ • x))‖^2)) ≤ B := by
  obtain ⟨B,hB,H⟩ := @uniform_cell_integral X _ _ (fun _ => True)
    (fun R x => (k*R)⁻¹ • squareDatum R a (Periodic.quotientPoint ((k*R)⁻¹ • x))) (by
      intro R hR _ x
      rw [trace_formula hR]
      apply (mul_le_mul_of_nonneg_left (trace_norm_le _ _ _) (sq_nonneg _)).trans
      simpa only [norm_iteratedFDeriv_zero] using
        SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (2,0)) (k := 2) (n := 0)
          le_rfl le_rfl a.value (chart R⁻¹ x))
  exact ⟨B,hB,fun R hR => H R hR trivial⟩

#print axioms square_initial_energy

noncomputable def physicalDatum (R : ℝ) (a : Euclidean.Datum 2) (x : X) :=
  (k*R)⁻¹ • squareDatum R a (Periodic.quotientPoint ((k*R)⁻¹ • x))

private theorem chart_trig {R : ℝ} (hR : 0 < R) (x : X) :
    chart R⁻¹ x = vec (R*Real.sin (R⁻¹*x 0)) (R*Real.sin (R⁻¹*x 1)) := by
  have coord (v : ℝ) : v*Real.sinc (R⁻¹*v) = R*Real.sin (R⁻¹*v) := by
    by_cases hz : v = 0
    · simp [hz]
    · rw [Real.sinc_of_ne_zero (mul_ne_zero (inv_ne_zero hR.ne') hz)]
      field_simp
  simp only [chart,coord]

private theorem gradient_component_le {R : ℝ} (hR : 1 ≤ R) (a : Euclidean.Datum 2) (x : X)
    (j i : Fin 2) : |Euclidean.spatialDerivative (physicalDatum R a) j x i| ≤
      ‖a.value (chart R⁻¹ x)‖ + ‖fderiv ℝ a.value (chart R⁻¹ x)‖ := by
  have pos : 0 < R := by linarith
  let e := Euclidean.basis j
  let line (t : ℝ) := x+t • e
  have hline : HasDerivAt line e 0 := by
    simpa [line] using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add x
  have hl : line 0 = x := by simp [line]
  have axis (l : Fin 2) := (proj l).hasFDerivAt.comp_hasDerivAt 0 hline
  let phase (l : Fin 2) (t : ℝ) := R⁻¹ * line t l
  have hp (l : Fin 2) : HasDerivAt (phase l) (R⁻¹*e l) 0 := (axis l).const_mul _
  have sinD (l : Fin 2) : HasDerivAt (fun t => R*Real.sin (phase l t))
      (Real.cos (phase l 0)*e l) 0 := by
    rw [show Real.cos (phase l 0)*e l = R*(Real.cos (phase l 0)*(R⁻¹*e l)) by field_simp]
    exact (hp l).sin.const_mul R
  let dz := vec (Real.cos (phase 0 0)*e 0) (Real.cos (phase 1 0)*e 1)
  have hc : HasDerivAt (fun t => chart R⁻¹ (line t)) dz 0 := by
    simp_rw [chart_trig pos]
    exact hasDeriv_vec (sinD 0) (sinD 1)
  let z := chart R⁻¹ x
  let dv := fderiv ℝ a.value z dz
  have ha : HasDerivAt (fun t => a.value (chart R⁻¹ (line t))) dv 0 := by
    exact (by simpa only [hl] using (a.value.smooth ⊤).differentiable (by simp) (chart R⁻¹ (line 0)) :
      DifferentiableAt ℝ a.value z).hasFDerivAt.comp_hasDerivAt_of_eq 0 hc (by rw [hl])
  have hav := (proj i).hasFDerivAt.comp_hasDerivAt 0 ha
  let l : Fin 2 := if i = 0 then 1 else 0
  have rep (t : ℝ) : physicalDatum R a (line t) i =
      Real.cos (phase l t) * a.value (chart R⁻¹ (line t)) i := by
    unfold physicalDatum
    rw [trace_formula pos]
    fin_cases i <;> simp [traceValue, vec, l, phase]
  have hn : ‖e‖ = 1 := by simp [e, Euclidean.basis, EuclideanSpace.single, PiLp.norm_single]
  have comp_le (v : X) (m : Fin 2) : |v m| ≤ ‖v‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v m
  have hd : ‖dz‖ ≤ 1 := by
    rw [← hn]
    apply norm_mono_coords
    intro m
    fin_cases m <;> change |Real.cos _ * _| ≤ |_|
    all_goals rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  have hdv : |dv i| ≤ ‖fderiv ℝ a.value z‖ :=
    (comp_le dv i).trans (((fderiv ℝ a.value z).le_opNorm dz).trans (mul_le_of_le_one_right (norm_nonneg _) hd))
  have hs : DifferentiableAt ℝ (physicalDatum R a) x := by
    have H := (datum_smooth R a).comp ((contDiff_const (c := (k*R)⁻¹)).smul (contDiff_id (E := X)))
    exact ((contDiff_const (c := (k*R)⁻¹)).smul H).differentiable (by simp) x
  have left := (proj i).hasFDerivAt.comp_hasDerivAt 0 (hs.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hl.symm)
  have both := (hp l).cos.mul hav
  have eq : Euclidean.spatialDerivative (physicalDatum R a) j x i =
      (-Real.sin (phase l 0)*(R⁻¹*e l))*a.value z i + Real.cos (phase l 0)*dv i := by
    change HasDerivAt (fun t => Real.cos (phase l t) * a.value (chart R⁻¹ (line t)) i)
      ((-Real.sin (phase l 0)*(R⁻¹*e l))*a.value (chart R⁻¹ (line 0)) i + Real.cos (phase l 0)*dv i) 0 at both
    rw [← funext rep, hl] at both
    exact left.unique both
  rw [eq]
  apply (abs_add_le ..).trans
  apply add_le_add
  · rw [abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) _).trans (comp_le _ _)
    rw [abs_mul, abs_neg, abs_mul, abs_inv, abs_of_pos pos]
    exact mul_le_one₀ (Real.abs_sin_le_one _) (by positivity)
      (mul_le_one₀ (inv_le_one_of_one_le₀ hR) (abs_nonneg _) ((comp_le e l).trans hn.le))
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans hdv


/-- Each component of the initial physical gradient has an L² bound on a
full period square that is uniform over all R ≥ 1. -/
theorem square_initial_gradient (a : Euclidean.Datum 2) (j i : Fin 2) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ R, 1 ≤ R →
      (∫⁻ x in cell R, ENNReal.ofReal (|Euclidean.spatialDerivative (physicalDatum R a) j x i|^2)) ≤ B := by
  let m : ℕ × ℕ := (2,1)
  let K := 2 ^ m.1 * (Finset.Iic m).sup (fun n => SchwartzMap.seminorm ℝ n.1 n.2) a.value
  obtain ⟨B,hB,H⟩ := @uniform_cell_integral ℝ _ (K+K) (fun R => 1 ≤ R)
    (fun R x => Euclidean.spatialDerivative (physicalDatum R a) j x i) (by
      intro R _ hR x
      let z := chart R⁻¹ x
      have h₀ : (1+‖z‖)^2 * ‖a.value z‖ ≤ K := by
        simpa only [norm_iteratedFDeriv_zero] using SchwartzMap.one_add_le_sup_seminorm_apply
          (𝕜 := ℝ) (m := m) (k := 2) (n := 0) le_rfl (by decide) a.value z
      have h₁ : (1+‖z‖)^2 * ‖fderiv ℝ a.value z‖ ≤ K := by
        simpa only [norm_iteratedFDeriv_one] using SchwartzMap.one_add_le_sup_seminorm_apply
          (𝕜 := ℝ) (m := m) (k := 2) (n := 1) le_rfl le_rfl a.value z
      apply (mul_le_mul_of_nonneg_left (gradient_component_le hR a x j i) (sq_nonneg _)).trans
      rw [mul_add]
      exact add_le_add h₀ h₁)
  exact ⟨B,hB,fun R hR => H R (by linarith) hR⟩

#print axioms square_initial_gradient
end D1Transfer.PlanarSquares