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

noncomputable def chart (h : ℝ) (x : X) :=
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


theorem uniform_cell_integral {E : Type*} [NormedAddCommGroup E] {K : ℝ}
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

theorem physicalDatum_component {R : ℝ} (hR : 0 < R) (a : Euclidean.Datum 2)
    (i : Fin 2) (x : X) : physicalDatum R a x i =
      Real.cos (R⁻¹ * x (if i = 0 then 1 else 0)) * a.value (chart R⁻¹ x) i := by
  unfold physicalDatum
  rw [trace_formula hR]
  fin_cases i <;> simp [traceValue, vec]

theorem chart_trig {R : ℝ} (hR : 0 < R) (x : X) :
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

private def unitBox (c : ℝ) : Set X := {x | ∀ i, c ≤ x i ∧ x i ≤ c+1}

private theorem unitBox_integral (c : ℝ) (f : Q → ℝ) :
    (∫ x in unitBox c, f (Periodic.quotientPoint x)) = ∫ y, f y := by
  let G (x : Fin 2 → ℝ) := f (fun i => x i)
  let a : Fin 2 → ℝ := fun _ => c
  let b : Fin 2 → ℝ := fun _ => c+1
  let box := Icc a b
  have he : (WithLp.ofLp (p := 2)) ⁻¹' box = unitBox c := by
    ext x
    exact ⟨fun h i => ⟨h.1 i,h.2 i⟩,fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩
  have ae : {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc (a i) (a i+1)} =ᵐ[volume] box := by
    rw [volume_pi]
    simpa [box, a, b, Set.pi] using (Measure.univ_pi_Ioc_ae_eq_Icc
      (μ := fun _ : Fin 2 => (volume : Measure ℝ)) (f := a) (g := b))
  calc
    _ = ∫ x in box, G x := by
      rw [← he]
      exact (PiLp.volume_preserving_ofLp (Fin 2)).setIntegral_preimage_emb
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurableEmbedding G box
    _ = ∫ x in {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc (a i) (a i+1)}, G x := setIntegral_congr_set ae.symm
    _ = _ := by
      have h := UnitAddTorus.integral_preimage f a
      change (∫ x, f x ∂Measure.pi (fun _ : Fin 2 => AddCircle.haarAddCircle)) = _ at h
      simpa [G,volume_pi,AddCircle.volume_eq_smul_haarAddCircle] using h.symm

private theorem cell_integral {R : ℝ} (hR : 0 < R) (f : Q → ℝ) :
    (∫ x in cell R, f (Periodic.quotientPoint ((k*R)⁻¹ • x))) = (k*R)^2 * ∫ y, f y := by
  open scoped Pointwise in
  have eq : (k*R)⁻¹ • cell R = unitBox (-1/4) := by
    ext x
    have pos : 0 < k*R := mul_pos (by dsimp [k]; positivity) hR
    rw [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero pos.ne'), inv_inv]
    change (∀ i, -(Real.pi*R/2) ≤ ((k*R) • x) i ∧ ((k*R) • x) i ≤ 3*Real.pi*R/2) ↔ _
    have lo : -(Real.pi*R/2) = (k*R)*(-1/4) := by dsimp [k]; ring
    have hi : 3*Real.pi*R/2 = (k*R)*(-1/4+1) := by dsimp [k]; ring
    simp only [lo,hi,PiLp.smul_apply,smul_eq_mul,mul_le_mul_iff_right₀ pos,unitBox,mem_ofPred_eq]
  have h := Measure.setIntegral_comp_smul_of_pos (volume : Measure X)
    (fun x => f (Periodic.quotientPoint x)) (cell R)
    (show 0 < (k*R)⁻¹ by dsimp [k]; positivity)
  rw [eq,unitBox_integral] at h
  simpa only [show Module.finrank ℝ X = 2 by simp, inv_pow, inv_inv, smul_eq_mul] using h

private noncomputable abbrev unitInterval := (volume : Measure ℝ).restrict (Ioc 0 1)

private theorem pair_integral (f : Q → ℝ) :
    (∫ z : ℝ × ℝ, f (Periodic.quotientPoint (vec z.1 z.2)) ∂unitInterval.prod unitInterval) = ∫ y, f y := by
  let G (y : Fin 2 → ℝ) := f (fun i => y i)
  have he := (measurePreserving_finTwoArrow unitInterval).integral_comp'
    (fun z : ℝ × ℝ => f (Periodic.quotientPoint (vec z.1 z.2)))
  have hp (y : Fin 2 → ℝ) : vec (MeasurableEquiv.finTwoArrow y).1 (MeasurableEquiv.finTwoArrow y).2 = WithLp.toLp 2 y := by
    ext i
    fin_cases i <;> rfl
  have H (y : Fin 2 → ℝ) : f (Periodic.quotientPoint (vec (MeasurableEquiv.finTwoArrow y).1 (MeasurableEquiv.finTwoArrow y).2)) = G y := by
    rw [hp]
    rfl
  calc
    _ = ∫ x, G x ∂Measure.pi (fun _ : Fin 2 => unitInterval) := by simpa only [Function.comp_def,H] using he.symm
    _ = ∫ x in {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc (0:ℝ) 1}, G x := by
      have hs : {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc (0:ℝ) 1} = univ.pi (fun _ => Ioc (0:ℝ) 1) := by ext; simp [Set.pi]
      rw [hs,volume_pi,Measure.restrict_pi_pi]
    _ = _ := by
      have h := UnitAddTorus.integral_preimage f (0:Fin 2 → ℝ)
      change (∫ x, f x ∂Measure.pi (fun _ : Fin 2 => AddCircle.haarAddCircle)) = _ at h
      simpa [G,volume_pi,AddCircle.volume_eq_smul_haarAddCircle] using h.symm


/-- Physical velocity slice on a square of side 2πR. -/
noncomputable def squareSlice (R : ℝ) (v : Physical.Field 2) (x : X) : X :=
  (k*R)⁻¹ • v (Periodic.quotientPoint ((k*R)⁻¹ • x))

noncomputable def gradientSquare (v : X → X) (x : X) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, (Euclidean.spatialDerivative v j x i)^2

private noncomputable def torusGradient (v : Physical.Field 2) (q : Q) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, (Periodic.coordinateDerivative (fun y => v y i) j q)^2

private theorem gradient_scaled (R : ℝ) (v : Physical.Field 2)
    (hv : ContDiff ℝ ∞ (fun x : X => v (Periodic.quotientPoint x))) (x : X) :
    gradientSquare (squareSlice R v) x = (k*R)⁻¹^4 * torusGradient v (Periodic.quotientPoint ((k*R)⁻¹ • x)) := by
  let c := (k*R)⁻¹
  let V (y : X) := v (Periodic.quotientPoint y)
  let A : X →L[ℝ] X := c • ContinuousLinearMap.id ℝ X
  have hd := (hv.differentiable (by simp) (c • x)).hasFDerivAt
  have H := (A.hasFDerivAt.comp x (hd.comp x A.hasFDerivAt)).fderiv
  change fderiv ℝ (squareSlice R v) x = _ at H
  have component (i j : Fin 2) : Euclidean.spatialDerivative (squareSlice R v) j x i =
      c^2 * Periodic.coordinateDerivative (fun y => v y i) j (Periodic.quotientPoint (c • x)) := by
    have d := (proj i).hasFDerivAt.comp (c • x) hd
    rw [planar_coordinateDerivative_eq_fderiv _ _ _ d.differentiableAt]
    unfold Euclidean.spatialDerivative
    rw [H]
    change _ = c^2 * fderiv ℝ (proj i ∘ V) (c • x) (Euclidean.basis j)
    rw [d.fderiv]
    simp [A, ContinuousLinearMap.comp_apply, PiLp.smul_apply, smul_eq_mul, proj]
    ring
  simp only [gradientSquare,torusGradient,component, Fin.sum_univ_two,c]
  ring

private theorem grad_integral {R : ℝ} (hR : 0 < R) (v : Physical.Field 2)
    (hv : ContDiff ℝ ∞ (fun x : X => v (Periodic.quotientPoint x))) :
    (∫ x in cell R, gradientSquare (squareSlice R v) x) = (k*R)⁻¹^2 * ∫ q, torusGradient v q := by
  simp_rw [gradient_scaled R v hv]
  rw [integral_const_mul,cell_integral hR]
  have hk : k*R ≠ 0 := by dsimp [k]; positivity
  field_simp

private theorem torus_gradient_le {ν T : ℝ} {a : Physical.Field 2} {u : Physical.Velocity 2}
    {p : Periodic.Pressure 2} (hν : 0 < ν) (front : Periodic.ClassicalOn ν a u p T)
    {s : ℝ} (hs : s ∈ Ico 0 T) : (∫ q, torusGradient (u s) q) ≤ ∫ q, torusGradient (u 0) q := by
  have sm (r : ℝ) (hr : r ∈ Ico 0 T) : ContDiff ℝ ∞ (fun x : X => u r (Periodic.quotientPoint x)) :=
    contDiffOn_univ.mp (front.smooth_velocity.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨hr,trivial⟩))
  let D (t : ℝ) (i j : Fin 2) (x : X) := fderiv ℝ (fun y : X => u t (Periodic.quotientPoint y) i) x (Euclidean.basis j)
  have he (r : ℝ) (hr : r ∈ Ico 0 T) (x : X) :
      torusGradient (u r) (Periodic.quotientPoint x) =
        D r 0 0 x ^ 2 + D r 0 1 x ^ 2 + D r 1 0 x ^ 2 + D r 1 1 x ^ 2 := by
    have e (i j : Fin 2) := planar_coordinateDerivative_eq_fderiv (fun y => u r y i) x j
      (((proj i).contDiff.comp (sm r hr)).differentiable (by simp) x)
    simp only [torusGradient,Fin.sum_univ_two,e,D]
    ring
  rw [← pair_integral, ← pair_integral]
  simp_rw [he s hs, he 0 ⟨le_rfl,hs.1.trans_lt hs.2⟩]
  exact planar_periodic_native_gradient_sq_le_initial front hν hs

/-- At physical time t, the ordinary-volume gradient integral on one full
period cell is bounded by the initial physical gradient integral. -/
theorem square_gradient_le_initial {ν R : ℝ} (hν : 0 < ν) (hR : 0 < R) {a : Physical.Field 2}
    {u : Physical.Velocity 2} {p : Periodic.Pressure 2}
    (front : ∀ T : ℝ, 0 < T → Periodic.ClassicalOn ν a u p T) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in cell R, gradientSquare (squareSlice R (u ((k*R)⁻¹^2*t))) x) ≤
      ∫ x in cell R, gradientSquare (squareSlice R a) x := by
  let s := (k*R)⁻¹^2*t
  have hs : 0 ≤ s := mul_nonneg (sq_nonneg _) ht
  have f := front (s+1) (by linarith)
  have sm (r : ℝ) (hr : r ∈ Ico 0 (s+1)) : ContDiff ℝ ∞ (fun x : X => u r (Periodic.quotientPoint x)) :=
    contDiffOn_univ.mp (f.smooth_velocity.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨hr,trivial⟩))
  have hm : s ∈ Ico 0 (s+1) := ⟨hs, by linarith⟩
  rw [← f.initial, grad_integral hR _ (sm s hm), grad_integral hR _ (sm 0 ⟨le_rfl,by linarith⟩)]
  exact mul_le_mul_of_nonneg_left (torus_gradient_le hν f hm) (sq_nonneg _)

#print axioms square_gradient_le_initial
theorem energy_integral {R : ℝ} (hR : 0 < R) (v : Physical.Field 2) :
    (∫ x in cell R, ‖squareSlice R v x‖^2) = ∫ y, ‖v y‖^2 := by
  let c := (k*R)⁻¹
  have hc : 0 < c := by dsimp [c,k]; positivity
  have h (x : X) : ‖squareSlice R v x‖^2 = c^2 * ‖v (Periodic.quotientPoint (c • x))‖^2 := by
    simp only [squareSlice,norm_smul,Real.norm_eq_abs,abs_of_pos hc,mul_pow,c]
  simp_rw [h]
  rw [integral_const_mul,cell_integral hR (fun y => ‖v y‖^2)]
  dsimp only [c]
  have hk : k*R ≠ 0 := by dsimp [k]; positivity
  field_simp

theorem square_energy_le_initial {ν R : ℝ} (hν : 0 < ν) (hR : 0 < R) {a : Physical.Field 2}
    {u : Physical.Velocity 2} {p : Periodic.Pressure 2}
    (front : ∀ T : ℝ, 0 < T → Periodic.ClassicalOn ν a u p T) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in cell R, ‖squareSlice R (u ((k*R)⁻¹^2*t)) x‖^2) ≤ ∫ x in cell R, ‖squareSlice R a x‖^2 := by
  let s := (k*R)⁻¹^2*t
  have hs : 0 ≤ s := mul_nonneg (sq_nonneg _) ht
  have f := front (s+1) (by linarith)
  rw [energy_integral hR, energy_integral hR, ← pair_integral, ← pair_integral]
  exact planar_periodic_kinetic_le_initial f hν.le (show s ∈ Ico 0 (s+1) from ⟨hs, by linarith⟩)

theorem compact_cell (R : ℝ) : IsCompact (cell R) := by
  let box : Set (Fin 2 → ℝ) := Set.univ.pi (fun _ => Icc (-(Real.pi*R/2)) (3*Real.pi*R/2))
  have h : (WithLp.toLp 2) '' box = cell R := by
    ext x
    exact ⟨fun ⟨y,hy,eq⟩ => eq ▸ fun i => hy i (mem_univ i), fun hx => ⟨WithLp.ofLp x,fun i _ => hx i,rfl⟩⟩
  rw [← h]
  exact (isCompact_univ_pi (fun _ : Fin 2 => isCompact_Icc)).image (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ))

private theorem integral_of_envelope {R : ℝ} {f : X → ℝ} (hf : Continuous f)
    (hn : ∀ x, 0 ≤ f x) {B : ℝ≥0∞} (hB : B < ⊤)
    (H : (∫⁻ x in cell R, ENNReal.ofReal (f x)) ≤ B) :
    (∫ x in cell R, f x) ≤ B.toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hf.aestronglyMeasurable]
  exact ENNReal.toReal_mono hB.ne H

theorem initial_H1 (a : Euclidean.Datum 2) : ∃ C : ℝ, ∀ R, 1 ≤ R →
    (∫ x in cell R, ‖squareSlice R (squareDatum R a) x‖^2) +
      (∫ x in cell R, gradientSquare (squareSlice R (squareDatum R a)) x) ≤ C := by
  obtain ⟨B,hB,energy⟩ := square_initial_energy a
  choose D hD grad using fun (i j : Fin 2) => square_initial_gradient a j i
  refine ⟨B.toReal + ∑ i, ∑ j, (D i j).toReal, ?_⟩
  intro R hR
  let V := squareSlice R (squareDatum R a)
  have sm : ContDiff ℝ ∞ V := (contDiff_const (c := (k*R)⁻¹)).smul
    ((datum_smooth R a).comp ((contDiff_const (c := (k*R)⁻¹)).smul contDiff_id))
  have c (i j : Fin 2) : Continuous (fun x => (Euclidean.spatialDerivative V j x i)^2) :=
    ((proj i).continuous.comp (((sm.fderiv_right (m := 0) (by simp)).clm_apply (contDiff_const (c := Euclidean.basis j))).continuous)).pow 2
  apply add_le_add
  · exact integral_of_envelope (sm.continuous.norm.pow 2) (fun _ => sq_nonneg _) hB (energy R (by linarith))
  · have int (i j : Fin 2) := (c i j).continuousOn.integrableOn_compact (μ := volume) (compact_cell R)
    unfold gradientSquare
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => int i j)]
    apply Finset.sum_le_sum
    intro i _
    rw [integral_finsetSum _ (fun j _ => int i j)]
    apply Finset.sum_le_sum
    intro j _
    apply integral_of_envelope (c i j) (fun _ => sq_nonneg _) (hD i j)
    have eq : V = physicalDatum R a := rfl
    rw [eq]
    exact (by simpa only [sq_abs] using grad i j R hR : (∫⁻ x in cell R, ENNReal.ofReal
      ((Euclidean.spatialDerivative (physicalDatum R a) j x i)^2)) ≤ D i j)

/-- Global periodic approximants with a radius- and time-independent physical
H¹ bound over an entire expanding period cell, and the prescribed local initial limit. -/
theorem expanding_square_uniform_H1 {ν : ℝ} (hν : 0 < ν) (a : Euclidean.Datum 2) :
    ∃ (u : ℝ → Physical.Velocity 2) (p : ℝ → Periodic.Pressure 2) (C : ℝ),
      (∀ R T : ℝ, 0 < T → Periodic.ClassicalOn ν (squareDatum R a) (u R) (p R) T) ∧
      TendstoLocallyUniformly (fun R => squareSlice R (u R 0)) a.value atTop ∧
      ∀ R ≥ 1, ∀ t ≥ 0, let v := squareSlice R (u R ((k*R)⁻¹^2*t))
        (∫ x in cell R, ‖v x‖^2) + (∫ x in cell R, gradientSquare v x) ≤ C := by
  obtain ⟨u,p,front,lim⟩ := expanding_square_solutions hν a
  obtain ⟨C,hC⟩ := initial_H1 a
  refine ⟨u,p,C,front,lim,?_⟩
  intro R hR t ht
  have pos : 0 < R := by linarith
  exact (add_le_add (square_energy_le_initial hν pos (front R) ht)
    (square_gradient_le_initial hν pos (front R) ht)).trans (hC R hR)

#print axioms expanding_square_uniform_H1
noncomputable def squareVelocity (R : ℝ) (u : Physical.Velocity 2) (t : ℝ) :=
  squareSlice R (u ((k*R)⁻¹^2*t))

noncomputable def squarePressure (R : ℝ) (p : Periodic.Pressure 2) (t : ℝ) (x : X) :=
  (k*R)⁻¹^2 * p ((k*R)⁻¹^2*t) (Periodic.quotientPoint ((k*R)⁻¹ • x))

private noncomputable abbrev spatialD (j : Fin 2) (f : X → ℝ) (x : X) := fderiv ℝ f x (Euclidean.basis j)
private noncomputable def scalarLift (c b : ℝ) (f : Q → ℝ) (x : X) :=
  b * f (Periodic.quotientPoint (c • x))

private theorem scalar_partial (c b : ℝ) (f : Q → ℝ)
    (hf : ContDiff ℝ ∞ (fun x : X => f (Periodic.quotientPoint x))) (j : Fin 2) :
    spatialD j (scalarLift c b f) = scalarLift c (b*c) (fun q => Periodic.coordinateDerivative f j q) := by
  funext x
  let A := c • ContinuousLinearMap.id ℝ X
  have H := (hf.differentiable (by simp) (c • x)).hasFDerivAt
  have D := ((H.comp x A.hasFDerivAt).const_mul b).fderiv
  unfold spatialD scalarLift
  dsimp only
  rw [planar_coordinateDerivative_eq_fderiv f (c • x) j (hf.differentiable (by simp) _)]
  change fderiv ℝ (fun x => b * f (Periodic.quotientPoint (A x))) x (Euclidean.basis j) = _
  change fderiv ℝ (fun x => b * f (Periodic.quotientPoint (A x))) x = _ at D
  rw [D]
  simp [A,smul_eq_mul,mul_assoc]

theorem coordinate_smooth (f : Q → ℝ)
    (hf : ContDiff ℝ ∞ (fun x : X => f (Periodic.quotientPoint x))) (j : Fin 2) :
    ContDiff ℝ ∞ (fun x : X => Periodic.coordinateDerivative f j (Periodic.quotientPoint x)) := by
  simp_rw [fun x => planar_coordinateDerivative_eq_fderiv f x j (hf.differentiable (by simp) x)]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

/-- The native scalar Laplacian on one velocity component on the unit torus. -/
noncomputable def torusComponentLaplacian (v : Physical.Field 2) (i : Fin 2) (q : Q) :=
  ∑ j : Fin 2, Periodic.coordinateDerivative
    (Periodic.coordinateDerivative (fun w => v w i) j) j q

theorem square_laplacian_component (R : ℝ) (v : Physical.Field 2)
    (sm : ContDiff ℝ ∞ (fun x : X => v (Periodic.quotientPoint x))) (i : Fin 2) (x : X) :
    Euclidean.laplacian (squareSlice R v) x i =
      (k*R)⁻¹ ^ 3 * torusComponentLaplacian v i (Periodic.quotientPoint ((k*R)⁻¹ • x)) := by
  let c := (k*R)⁻¹
  let V := squareSlice R v
  let f (z : Q) := v z i
  have sv : ContDiff ℝ ∞ V := (contDiff_const (c := c)).smul
    (sm.comp ((contDiff_const (c := c)).smul contDiff_id))
  have sf : ContDiff ℝ ∞ (fun y : X => f (Periodic.quotientPoint y)) := (proj i).contDiff.comp sm
  have component {g : X → X} (hg : Differentiable ℝ g) (j : Fin 2) :
      spatialD j (fun y => g y i) = fun y => Euclidean.spatialDerivative g j y i := by
    funext y
    exact congrArg (fun L : X →L[ℝ] ℝ => L (Euclidean.basis j))
      ((proj i).hasFDerivAt.comp y (hg y).hasFDerivAt).fderiv
  have second (j : Fin 2) : Euclidean.spatialDerivative (Euclidean.spatialDerivative V j) j x i =
      c^3 * Periodic.coordinateDerivative (Periodic.coordinateDerivative f j) j
        (Periodic.quotientPoint (c • x)) := by
    have dsm := ((sv.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiff_const (c := Euclidean.basis j))).differentiable (by simp)
    rw [← congrFun (component (g := Euclidean.spatialDerivative V j) dsm j) x,
      ← component (sv.differentiable (by simp)) j]
    change spatialD j (spatialD j (scalarLift c c f)) x = _
    rw [scalar_partial c c f sf j, scalar_partial c (c*c) _ (coordinate_smooth f sf j) j]
    simp only [scalarLift]
    ring
  change (∑ j, Euclidean.spatialDerivative (Euclidean.spatialDerivative V j) j x) i = _
  simp only [Fin.sum_univ_two,PiLp.add_apply,second,torusComponentLaplacian,f,c,mul_add]

private theorem scale_time {v : ℝ → ℝ} {c t : ℝ} (ht : 0 ≤ t)
    (hv : DifferentiableWithinAt ℝ v (Ici 0) (c^2*t)) :
    derivWithin (fun r : ℝ => c*v (c^2*r)) (Ici 0) t = c^3 * derivWithin v (Ici 0) (c^2*t) := by
  have H := hv.hasDerivWithinAt.comp t (((hasDerivAt_id t).const_mul (c^2)).hasDerivWithinAt)
    (show MapsTo (fun r : ℝ => c^2*r) (Ici 0) (Ici 0) from fun r hr => show 0 ≤ c^2*r from mul_nonneg (sq_nonneg c) hr)
  have D := (H.const_mul c).derivWithin (uniqueDiffOn_Ici 0 t ht)
  change derivWithin (fun r : ℝ => c*v (c^2*r)) (Ici 0) t = _ at D
  rw [D]
  ring

private theorem square_component_momentum {ν R : ℝ} {a : Physical.Field 2} {u : Physical.Velocity 2}
    {p : Periodic.Pressure 2} (front : ∀ T : ℝ, 0 < T → Periodic.ClassicalOn ν a u p T)
    {t : ℝ} (ht : 0 ≤ t) (x : X) :
    let U := squareVelocity R u
    let P := squarePressure R p
    (∑ j, spatialD j (fun y => U t y j) x) = 0 ∧
    ∀ i, derivWithin (fun r => U r x i) (Ici 0) t +
      (∑ j, U t x j * spatialD j (fun y => U t y i) x) + spatialD i (P t) x =
      ν * ∑ j, spatialD j (spatialD j (fun y => U t y i)) x := by
  let c := (k*R)⁻¹
  let s := c^2*t
  let z := c • x
  let q := Periodic.quotientPoint z
  have hs : 0 ≤ s := mul_nonneg (sq_nonneg _) ht
  have f := front (s+1) (by linarith)
  have hm : s ∈ Ico 0 (s+1) := ⟨hs, by linarith⟩
  let v (i : Fin 2) (y : Q) := u s y i
  have slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ × X → E}
      (h : ContDiffOn ℝ ∞ g (Ico 0 (s+1) ×ˢ univ)) : ContDiff ℝ ∞ (fun y => g (s,y)) :=
    contDiffOn_univ.mp (h.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨hm,trivial⟩))
  have sv (i : Fin 2) : ContDiff ℝ ∞ (fun y : X => v i (Periodic.quotientPoint y)) :=
    (proj i).contDiff.comp (slice f.smooth_velocity)
  have sp : ContDiff ℝ ∞ (fun y : X => p s (Periodic.quotientPoint y)) := slice f.smooth_pressure
  have coord (i : Fin 2) : (fun y => squareVelocity R u t y i) = scalarLift c c (v i) := rfl
  have pressure : squarePressure R p t = scalarLift c (c^2) (p s) := rfl
  have d (i j : Fin 2) := scalar_partial c c (v i) (sv i) j
  have dd (i j : Fin 2) := scalar_partial c (c*c) (fun y => Periodic.coordinateDerivative (v i) j y)
    (coordinate_smooth _ (sv i) j) j
  have first (i j : Fin 2) : spatialD j (fun y => squareVelocity R u t y i) x =
      (c*c) * Periodic.coordinateDerivative (v i) j q := by
    rw [coord i]
    exact congrFun (d i j) x
  have second (i j : Fin 2) : spatialD j (spatialD j (fun y => squareVelocity R u t y i)) x =
      ((c*c)*c) * Periodic.coordinateDerivative (fun w => Periodic.coordinateDerivative (v i) j w) j q := by
    rw [coord i,d i j]
    exact congrFun (dd i j) x
  constructor
  · simp only [first,← Finset.mul_sum]
    change c*c * Periodic.divergence (u s) q = 0
    rw [f.solenoidal s hm, mul_zero]
  · intro i
    have hc := (proj i).contDiff.comp_contDiffOn f.smooth_velocity
    have st := hc.comp (contDiff_id.prodMk (contDiff_const (c := z))).contDiffOn
      (show MapsTo (fun r : ℝ => (r,z)) (Ico 0 (s+1)) (Ico 0 (s+1) ×ˢ univ) from fun r hr => ⟨hr,trivial⟩)
    have ht' : DifferentiableWithinAt ℝ (fun r => u r q i) (Ici 0) s :=
      ((st.differentiableOn (by simp)) s hm).mono_of_mem_nhdsWithin
        (Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hm.2)))
    have time : derivWithin (fun r => squareVelocity R u r x i) (Ici 0) t =
        c^3 * derivWithin (fun r => u r q i) (Ici 0) s := scale_time ht ht'
    rw [time,pressure,scalar_partial c (c^2) _ sp i]
    simp only [second,first,scalarLift,Fin.sum_univ_two]
    have native := f.equation s hm q i
    simp only [Fin.sum_univ_two] at native
    change c^3 * _ + (c * u s q 0 * (c*c * Periodic.coordinateDerivative (v i) 0 q) +
      c * u s q 1 * (c*c * Periodic.coordinateDerivative (v i) 1 q)) +
      c^2*c * Periodic.coordinateDerivative (p s) i q = _
    change c^3 * _ + _ + _ = ν * (((c*c)*c) * _ + ((c*c)*c) * _)
    dsimp only [v]
    linear_combination c^3 * native


/-- The rescaled velocity and pressure are smooth up to the initial time on
every finite physical time window. -/
theorem square_smooth_window {ν R : ℝ} {a : Physical.Field 2} {u : Physical.Velocity 2}
    {p : Periodic.Pressure 2} (front : ∀ T : ℝ, 0 < T → Periodic.ClassicalOn ν a u p T)
    {T : ℝ} (hT : 0 < T) :
    ContDiffOn ℝ ∞ (fun z : ℝ × X => squareVelocity R u z.1 z.2) (Ico 0 T ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × X => squarePressure R p z.1 z.2) (Ico 0 T ×ˢ univ) := by
  let c := (k*R)⁻¹
  let scale (z : ℝ × X) := (c^2*z.1,c • z.2)
  have f := front (c^2*T+1) (by nlinarith [mul_nonneg (sq_nonneg c) hT.le])
  have hs : ContDiff ℝ ∞ scale := ((contDiff_const (c := c^2)).mul contDiff_fst).prodMk ((contDiff_const (c := c)).smul contDiff_snd)
  have maps : MapsTo scale (Ico 0 T ×ˢ univ) (Ico 0 (c^2*T+1) ×ˢ univ) := by
    intro z hz
    exact ⟨⟨mul_nonneg (sq_nonneg _) hz.1.1, by dsimp [scale]; linarith [mul_le_mul_of_nonneg_left hz.1.2.le (sq_nonneg c)]⟩,trivial⟩
  exact ⟨(contDiffOn_const (c := c)).smul (f.smooth_velocity.comp hs.contDiffOn maps),
    (contDiffOn_const (c := c^2)).mul (f.smooth_pressure.comp hs.contDiffOn maps)⟩

/-- At every physical time, including zero, the periodic approximants solve
the unforced physical equation in Euclidean coordinates at the original viscosity. -/
theorem square_physical_equation {ν R : ℝ} {a : Physical.Field 2} {u : Physical.Velocity 2}
    {p : Periodic.Pressure 2} (front : ∀ T : ℝ, 0 < T → Periodic.ClassicalOn ν a u p T)
    {t : ℝ} (ht : 0 ≤ t) (x : X) :
    let U := squareVelocity R u
    let P := squarePressure R p
    Euclidean.divergence (U t) x = 0 ∧
    derivWithin (fun s => U s x) (Ici 0) t + fderiv ℝ (U t) x (U t x) + Euclidean.gradient (P t) x =
      ν • Euclidean.laplacian (U t) x := by
  let U := squareVelocity R u
  let P := squarePressure R p
  have hm : t ∈ Ico 0 (t+1) := ⟨ht,by linarith⟩
  have fr := (square_smooth_window (R := R) front (show 0 < t+1 by linarith)).1
  have sm : ContDiff ℝ ∞ (U t) :=
    contDiffOn_univ.mp (fr.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨hm,trivial⟩))
  have hd {V : X → X} (hV : Differentiable ℝ V) (i j : Fin 2) :
      spatialD j (fun y => V y i) = fun y => Euclidean.spatialDerivative V j y i := by
    funext y
    exact congrArg (fun L : X →L[ℝ] ℝ => L (Euclidean.basis j))
      ((proj i).hasFDerivAt.comp y (hV y).hasFDerivAt).fderiv
  have d := hd (sm.differentiable (by simp))
  have d2 (j i : Fin 2) := hd (V := Euclidean.spatialDerivative (U t) j)
    (((sm.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := Euclidean.basis j))).differentiable (by simp)) i j
  obtain ⟨div,mom⟩ := square_component_momentum (R := R) front ht x
  constructor
  · change (∑ j, spatialD j (fun y => U t y j) x) = 0 at div
    change (∑ j, Euclidean.spatialDerivative (U t) j x j) = 0
    rw [← div]
    exact Finset.sum_congr rfl fun j _ => (congrFun (d j j) x).symm
  · have st := fr.comp (contDiff_id.prodMk (contDiff_const (c := x))).contDiffOn
      (show MapsTo (fun s : ℝ => (s,x)) (Ico 0 (t+1)) (Ico 0 (t+1) ×ˢ univ) from fun s hs => ⟨hs,trivial⟩)
    have time : DifferentiableWithinAt ℝ (fun r => U r x) (Ici 0) t :=
      ((st.differentiableOn (by simp)) t hm).mono_of_mem_nhdsWithin
        (Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hm.2)))
    have expand (v : X) : v 0 • Euclidean.basis 0 + v 1 • Euclidean.basis 1 = v := by
      ext j
      fin_cases j <;> simp [Euclidean.basis,PiLp.add_apply,PiLp.smul_apply]
    have adv (i : Fin 2) : (fderiv ℝ (U t) x (U t x)) i =
        ∑ j : Fin 2, U t x j * Euclidean.spatialDerivative (U t) j x i := by
      conv_lhs => arg 1; arg 2; rw [← expand (U t x)]
      simp [Fin.sum_univ_two,map_add,map_smul,PiLp.add_apply,PiLp.smul_apply,Euclidean.spatialDerivative]
    ext i
    have eq := mom i
    change derivWithin (fun s => U s x i) (Ici 0) t +
      (∑ j, U t x j * spatialD j (fun y => U t y i) x) + spatialD i (P t) x =
      ν * ∑ j, spatialD j (spatialD j (fun y => U t y i)) x at eq
    have dt := ((proj i).hasFDerivAt.comp_hasDerivWithinAt t time.hasDerivWithinAt).derivWithin (uniqueDiffOn_Ici 0 t ht)
    change derivWithin (fun s => U s x i) (Ici 0) t = _ at dt
    rw [dt] at eq
    have c1 (j : Fin 2) := congrFun (d i j) x
    have c2 (j : Fin 2) : spatialD j (spatialD j (fun y => U t y i)) x =
        Euclidean.spatialDerivative (Euclidean.spatialDerivative (U t) j) j x i := by
      rw [d i j]
      exact congrFun (d2 j i) x
    simp only [c2,c1] at eq
    change ((derivWithin (fun r => U r x) (Ici 0) t + fderiv ℝ (U t) x (U t x) + Euclidean.gradient (P t) x) i) = _
    simp only [PiLp.add_apply,adv,Euclidean.laplacian,Fin.sum_univ_two,PiLp.smul_apply,smul_eq_mul]
    simp only [Fin.sum_univ_two,Euclidean.spatialDerivative] at eq
    exact eq

#print axioms square_physical_equation

/-- Scalar vorticity in the physical plane. -/
noncomputable def vorticity (v : X → X) (x : X) :=
  spatialD 0 (fun y => v y 1) x - spatialD 1 (fun y => v y 0) x

private noncomputable def torusCurl (v : Physical.Field 2) (q : Q) :=
  Periodic.coordinateDerivative (fun w => v w 1) 0 q - Periodic.coordinateDerivative (fun w => v w 0) 1 q

private theorem curl_lift (v : Physical.Field 2) (sm : ContDiff ℝ ∞ (fun x : X => v (Periodic.quotientPoint x))) :
    (fun x => torusCurl v (Periodic.quotientPoint x)) = vorticity (fun x => v (Periodic.quotientPoint x)) := by
  funext x
  unfold torusCurl vorticity
  rw [planar_coordinateDerivative_eq_fderiv _ _ _ (((proj 1).contDiff.comp sm).differentiable (by simp) x),
    planar_coordinateDerivative_eq_fderiv _ _ _ (((proj 0).contDiff.comp sm).differentiable (by simp) x)]

private theorem curl_scaled (R : ℝ) (v : Physical.Field 2) (sm : ContDiff ℝ ∞ (fun x : X => v (Periodic.quotientPoint x))) :
    vorticity (squareSlice R v) = scalarLift (k*R)⁻¹ ((k*R)⁻¹^2) (torusCurl v) := by
  let c := (k*R)⁻¹
  have der (i j : Fin 2) := scalar_partial c c (fun q => v q i) ((proj i).contDiff.comp sm) j
  funext x
  change spatialD 0 (scalarLift c c (fun q => v q 1)) x - spatialD 1 (scalarLift c c (fun q => v q 0)) x = _
  rw [der,der]
  simp only [scalarLift,torusCurl,c,pow_two,mul_sub]

private theorem laplacian_sq_curl (v : X → X) (sm : ContDiff ℝ ∞ v) (div : ∀ x, Euclidean.divergence v x = 0) (x : X) :
    ‖Euclidean.laplacian v x‖^2 = (spatialD 0 (vorticity v) x)^2 + (spatialD 1 (vorticity v) x)^2 := by
  let V (i : Fin 2) (x : X) := v x i
  have sv (i : Fin 2) : ContDiff ℝ ∞ (V i) := (proj i).contDiff.comp sm
  have d {g : X → X} (cg : ContDiff ℝ ∞ g) (i j : Fin 2) :
      spatialD j (fun y => g y i) = fun y => Euclidean.spatialDerivative g j y i := by
    funext y
    exact congrArg (fun M : X →L[ℝ] ℝ => M (Euclidean.basis j))
      (((proj i).hasFDerivAt.comp y ((cg.differentiable (by simp) y).hasFDerivAt)).fderiv)
  have ds (i j : Fin 2) : ContDiff ℝ ∞ (spatialD j (V i)) :=
    ((sv i).fderiv_right (by simp)).clm_apply contDiff_const
  have symm (i j l : Fin 2) : spatialD l (spatialD j (V i)) x = spatialD j (spatialD l (V i)) x :=
    directional_derivatives_commute (sv i).contDiffAt _ _
  have divf : (fun y => spatialD 0 (V 0) y + spatialD 1 (V 1) y) = fun _ => 0 := by
    funext y
    change spatialD 0 (fun z => v z 0) y + spatialD 1 (fun z => v z 1) y = 0
    rw [d sm 0 0,d sm 1 1]
    simpa only [Euclidean.divergence,Fin.sum_univ_two] using div y
  have dd (j : Fin 2) : spatialD j (spatialD 0 (V 0)) x + spatialD j (spatialD 1 (V 1)) x = 0 := by
    have H := (((ds 0 0).differentiable (by simp) x).hasFDerivAt.add ((ds 1 1).differentiable (by simp) x).hasFDerivAt).fderiv
    change fderiv ℝ (fun y => spatialD 0 (V 0) y + spatialD 1 (V 1) y) x = _ at H
    rw [divf,show fderiv ℝ (fun _ : X => (0:ℝ)) x = 0 from (hasFDerivAt_const (0:ℝ) x).fderiv] at H
    exact (congrArg (fun M : X →L[ℝ] ℝ => M (Euclidean.basis j)) H).symm
  have dw (j : Fin 2) : spatialD j (vorticity v) x = spatialD j (spatialD 0 (V 1)) x - spatialD j (spatialD 1 (V 0)) x :=
    congrArg (fun M : X →L[ℝ] ℝ => M (Euclidean.basis j))
      (((ds 1 0).differentiable (by simp) x).hasFDerivAt.sub ((ds 0 1).differentiable (by simp) x).hasFDerivAt).fderiv
  have component (i : Fin 2) : Euclidean.laplacian v x i =
      spatialD 0 (spatialD 0 (V i)) x + spatialD 1 (spatialD 1 (V i)) x := by
    have cs (j : Fin 2) : ContDiff ℝ ∞ (Euclidean.spatialDerivative v j) := (sm.fderiv_right (by simp)).clm_apply contDiff_const
    dsimp only [V]
    rw [d sm i 0,d sm i 1,d (cs 0) i 0,d (cs 1) i 1]
    simp [Euclidean.laplacian,Fin.sum_univ_two,PiLp.add_apply,Euclidean.spatialDerivative]
  have l0 : Euclidean.laplacian v x 0 = -spatialD 1 (vorticity v) x := by
    rw [component,dw]; linarith only [dd 0,symm 1 1 0]
  have l1 : Euclidean.laplacian v x 1 = spatialD 0 (vorticity v) x := by
    rw [component,dw]; linarith only [dd 1,symm 0 0 1]
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,l0,l1,Real.norm_eq_abs,add_comm]

/-- One half of the integrated squared vorticity over a full physical period cell. -/
noncomputable def squareEnstrophy (R : ℝ) (v : X → X) := ∫ x in cell R, vorticity v x ^ 2 / 2

private noncomputable def torusEnstrophy (v : Physical.Field 2) := ∫ q, torusCurl v q ^ 2 / 2
private noncomputable def torusPalinstrophy (v : Physical.Field 2) := ∫ q : Q,
  (Periodic.coordinateDerivative (torusCurl v) 0 q)^2 + (Periodic.coordinateDerivative (torusCurl v) 1 q)^2

private theorem torus_curl_smooth {v : Physical.Field 2} (sm : ContDiff ℝ ∞ (fun x : X => v (Periodic.quotientPoint x))) :
    ContDiff ℝ ∞ (fun x => torusCurl v (Periodic.quotientPoint x)) :=
  (coordinate_smooth _ ((proj 1).contDiff.comp sm) 0).sub (coordinate_smooth _ ((proj 0).contDiff.comp sm) 1)

private theorem torus_balance {ν T H : ℝ} {a : Physical.Field 2} {u : Physical.Velocity 2} {p : Periodic.Pressure 2}
    (front : Periodic.ClassicalOn ν a u p T) (hν : 0 < ν) (hH : 0 < H) (hHT : H < T) :
    torusEnstrophy (u H) + ν * (∫ s in 0..H, torusPalinstrophy (u s)) = torusEnstrophy (u 0) := by
  let V (t : ℝ) (x : X) := u t (Periodic.quotientPoint x)
  let E (t : ℝ) := ∫ z : ℝ × ℝ, vorticity (V t) (vec z.1 z.2)^2/2 ∂unitInterval.prod unitInterval
  let D (t : ℝ) := ∫ z : ℝ × ℝ, ((spatialD 0 (vorticity (V t)) (vec z.1 z.2))^2 +
    (spatialD 1 (vorticity (V t)) (vec z.1 z.2))^2) ∂unitInterval.prod unitInterval
  have bal : E H + ν*(∫ s in 0..H, D s) = E 0 :=
    (planar_periodic_native_enstrophy_window front hν hH hHT H ⟨hH.le,le_rfl⟩).1
  have sm {s : ℝ} (hs : s ∈ Icc 0 H) : ContDiff ℝ ∞ (V s) :=
    contDiffOn_univ.mp (front.smooth_velocity.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨⟨hs.1,hs.2.trans_lt hHT⟩,trivial⟩))
  have ee {s : ℝ} (hs : s ∈ Icc 0 H) : torusEnstrophy (u s) = E s := by
    unfold torusEnstrophy
    rw [← pair_integral]
    exact integral_congr_ae (ae_of_all _ (fun z => congrArg (fun w : ℝ => w^2/2) (congrFun (curl_lift _ (sm hs)) (vec z.1 z.2))))
  rw [ee ⟨hH.le,le_rfl⟩,ee ⟨le_rfl,hH.le⟩]
  convert bal using 2
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hH.le] at hs
  have hs' := sm hs
  change torusPalinstrophy (u s) = D s
  unfold torusPalinstrophy
  rw [← pair_integral]
  have der (i : Fin 2) (x : X) : Periodic.coordinateDerivative (torusCurl (u s)) i (Periodic.quotientPoint x) =
      spatialD i (vorticity (V s)) x := by
    rw [planar_coordinateDerivative_eq_fderiv _ _ _ ((torus_curl_smooth hs').differentiable (by simp) _),curl_lift _ hs']
  exact integral_congr_ae (ae_of_all _ (fun z => by dsimp only [D]; simp only [der]))

private theorem rescaled_enstrophy {R : ℝ} (hR : 0 < R) (v : Physical.Field 2)
    (sm : ContDiff ℝ ∞ (fun x : X => v (Periodic.quotientPoint x))) :
    squareEnstrophy R (squareSlice R v) = (k*R)⁻¹^2 * torusEnstrophy v := by
  let c := (k*R)⁻¹
  have eq (x : X) : vorticity (squareSlice R v) x ^2/2 = c^4 * (torusCurl v (Periodic.quotientPoint (c • x))^2/2) := by
    rw [curl_scaled R v sm]; dsimp [scalarLift,c]; ring
  unfold squareEnstrophy
  simp_rw [eq]
  rw [integral_const_mul,cell_integral hR (fun q => torusCurl v q^2/2)]
  have hn : k*R ≠ 0 := by dsimp [k]; positivity
  dsimp only [c,torusEnstrophy]; field_simp

private theorem rescaled_palinstrophy {R : ℝ} (hR : 0 < R) (v : Physical.Field 2)
    (sm : ContDiff ℝ ∞ (fun x : X => v (Periodic.quotientPoint x))) :
    (∫ x in cell R, (spatialD 0 (vorticity (squareSlice R v)) x)^2 + (spatialD 1 (vorticity (squareSlice R v)) x)^2) =
      (k*R)⁻¹^4 * torusPalinstrophy v := by
  let c := (k*R)⁻¹
  let G (q : Q) := (Periodic.coordinateDerivative (torusCurl v) 0 q)^2 + (Periodic.coordinateDerivative (torusCurl v) 1 q)^2
  have eq (x : X) : (spatialD 0 (vorticity (squareSlice R v)) x)^2 + (spatialD 1 (vorticity (squareSlice R v)) x)^2 =
      c^6 * G (Periodic.quotientPoint (c • x)) := by
    rw [curl_scaled R v sm,scalar_partial c (c^2) _ (torus_curl_smooth sm) 0,scalar_partial c (c^2) _ (torus_curl_smooth sm) 1]
    dsimp [scalarLift,G,c]; ring
  simp_rw [eq]
  rw [integral_const_mul,cell_integral hR G]
  have hn : k*R ≠ 0 := by dsimp [k]; positivity
  dsimp only [c,torusPalinstrophy,G]; field_simp

theorem smooth_slice {ν : ℝ} {a : Physical.Field 2} {u : Physical.Velocity 2} {p : Periodic.Pressure 2}
    (front : ∀ T : ℝ, 0 < T → Periodic.ClassicalOn ν a u p T) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ ∞ (fun x : X => u t (Periodic.quotientPoint x)) :=
  contDiffOn_univ.mp ((front (t+1) (by linarith)).smooth_velocity.comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨⟨ht,by linarith⟩,trivial⟩))

/-- The enstrophy lost by a rescaled planar solution is the integral of the squared
physical velocity Laplacian over the full cell and the elapsed physical time, times viscosity. -/
theorem square_enstrophy_balance {ν R : ℝ} (hν : 0 < ν) (hR : 0 < R) {a : Physical.Field 2}
    {u : Physical.Velocity 2} {p : Periodic.Pressure 2}
    (front : ∀ T : ℝ, 0 < T → Periodic.ClassicalOn ν a u p T) {H : ℝ} (hH : 0 ≤ H) :
    squareEnstrophy R (squareVelocity R u H) +
      ν * (∫ t in 0..H, ∫ x in cell R, ‖Euclidean.laplacian (squareVelocity R u t) x‖^2) =
      squareEnstrophy R (squareVelocity R u 0) := by
  rcases hH.eq_or_lt with h|hp
  · simp [← h]
  let c := (k*R)⁻¹
  have hc : 0 < c := by dsimp [c,k]; positivity
  have hz : 0 < c^2*H := mul_pos (sq_pos_of_pos hc) hp
  let V := squareVelocity R u
  let D (t : ℝ) := torusPalinstrophy (u t)
  have dissip {t : ℝ} (ht : 0 ≤ t) : (∫ x in cell R, ‖Euclidean.laplacian (V t) x‖^2) = c^4 * D (c^2*t) := by
    have sm : ContDiff ℝ ∞ (V t) := contDiffOn_univ.mp
      ((square_smooth_window (R := R) front (show 0 < t+1 by linarith)).1.comp
        (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨⟨ht,by linarith⟩,trivial⟩))
    simp_rw [fun x => laplacian_sq_curl _ sm (fun y => (square_physical_equation (R := R) front ht y).1) x]
    exact rescaled_palinstrophy hR _ (smooth_slice front (mul_nonneg (sq_nonneg c) ht))
  have T : (∫ t in 0..H, ∫ x in cell R, ‖Euclidean.laplacian (V t) x‖^2) = c^2 * ∫ s in 0..c^2*H, D s := by
    rw [intervalIntegral.integral_congr (g := fun t => c^4 * D (c^2*t)) (fun t ht =>
      dissip ((uIcc_of_le hp.le ▸ ht).1)),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left D (pow_ne_zero 2 hc.ne')]
    simp only [mul_zero,smul_eq_mul]
    field_simp
  have E {t : ℝ} (ht : 0 ≤ t) : squareEnstrophy R (V t) = c^2 * torusEnstrophy (u (c^2*t)) :=
    rescaled_enstrophy hR _ (smooth_slice front (mul_nonneg (sq_nonneg c) ht))
  change squareEnstrophy R (V H) + _ = squareEnstrophy R (V 0)
  rw [E hp.le,E le_rfl,T,mul_zero]
  have bal := torus_balance (front (c^2*H+1) (by linarith)) hν hz (by linarith)
  change torusEnstrophy (u (c^2*H)) + ν * (∫ s in 0..c^2*H, D s) = _ at bal
  linear_combination c^2 * bal

private theorem enstrophy_le_gradient {R : ℝ} {v : X → X} (sm : ContDiff ℝ ∞ v) :
    squareEnstrophy R v ≤ ∫ x in cell R, gradientSquare v x := by
  have c (i j : Fin 2) : Continuous (fun x => Euclidean.spatialDerivative v j x i) :=
    (proj i).continuous.comp (((sm.fderiv_right (m := 0) (by simp)).clm_apply (contDiff_const (c := Euclidean.basis j))).continuous)
  have der (i j : Fin 2) (x : X) : spatialD j (fun y => v y i) x = Euclidean.spatialDerivative v j x i :=
    congrArg (fun M : X →L[ℝ] ℝ => M (Euclidean.basis j))
      (((proj i).hasFDerivAt.comp x ((sm.differentiable (by simp) x).hasFDerivAt)).fderiv)
  unfold squareEnstrophy
  simp only [vorticity,der,gradientSquare,Fin.sum_univ_two]
  apply setIntegral_mono_on (((((c 1 0).sub (c 0 1)).pow 2).div_const 2).continuousOn.integrableOn_compact (compact_cell R))
    (((((c 0 0).pow 2).add ((c 0 1).pow 2)).add (((c 1 0).pow 2).add ((c 1 1).pow 2))).continuousOn.integrableOn_compact (compact_cell R))
    (compact_cell R).measurableSet
  intro x _
  dsimp only
  simp only [Pi.pow_apply,Pi.sub_apply,Pi.add_apply]
  nlinarith only [sq_nonneg (Euclidean.spatialDerivative v 0 x 1 + Euclidean.spatialDerivative v 1 x 0),
    sq_nonneg (Euclidean.spatialDerivative v 0 x 0),sq_nonneg (Euclidean.spatialDerivative v 1 x 1)]

/-- Spatial Laplacian of a physical velocity slice, jointly smooth up to the ends of the time window. -/
theorem square_laplacian_smooth_on {ν R : ℝ} {a : Physical.Field 2} {u : Physical.Velocity 2}
    {p : Periodic.Pressure 2} (front : ∀ T : ℝ, 0 < T → Periodic.ClassicalOn ν a u p T) {H : ℝ} (hh : 0 < H) :
    ContDiffOn ℝ ∞ (fun z : ℝ × X => Euclidean.laplacian (squareVelocity R u z.1) z.2) (Icc 0 H ×ˢ univ) := by
  let J := Icc (0:ℝ) H
  let U := squareVelocity R u
  have sm : ContDiffOn ℝ ∞ (fun z : ℝ × X => U z.1 z.2) (J ×ˢ univ) :=
    (square_smooth_window (R := R) front (show 0 < H+1 by linarith)).1.mono
      (fun z hz => ⟨⟨hz.1.1,by linarith [hz.1.2]⟩,trivial⟩)
  have d2 (i : Fin 2) := planar_spatial_derivative_on_slab (uniqueDiffOn_Icc hh)
    (planar_spatial_derivative_on_slab (uniqueDiffOn_Icc hh) sm i) i
  exact ContDiffOn.sum (fun i _ => d2 i)

/-- The spatial Laplacian energy is integrable over every finite nonnegative physical time window. -/
theorem square_laplacian_intervalIntegrable {ν R : ℝ} {a : Physical.Field 2} {u : Physical.Velocity 2}
    {p : Periodic.Pressure 2} (front : ∀ T : ℝ, 0 < T → Periodic.ClassicalOn ν a u p T) {H : ℝ} (hH : 0 ≤ H) :
    IntervalIntegrable (fun t => ∫ x in cell R, ‖Euclidean.laplacian (squareVelocity R u t) x‖^2) volume 0 H := by
  rcases hH.eq_or_lt with h|hh
  · rw [← h]
  let J := Icc (0:ℝ) H
  let U := squareVelocity R u
  have lap := square_laplacian_smooth_on (R := R) front hh
  let G (z : ℝ × X) := ‖Euclidean.laplacian (U z.1) z.2‖^2
  have hi : IntegrableOn G (J ×ˢ cell R) ((volume : Measure ℝ).prod volume) :=
    ((lap.continuousOn.norm.pow 2).mono (prod_mono_right (subset_univ _))).integrableOn_compact
      (isCompact_Icc.prod (compact_cell R))
  rw [IntegrableOn,← Measure.prod_restrict J (cell R)] at hi
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le).mpr
  exact (show IntegrableOn _ J _ from hi.integral_prod_left).mono_set Ioc_subset_Icc_self

/-- A datum-dependent bound on the time-integrated physical velocity Laplacian,
uniform in both the expanding square and the length of the time window. -/
theorem square_laplacian_budget {ν : ℝ} (hν : 0 < ν) (a : Euclidean.Datum 2) :
    ∃ B : ℝ, ∀ R ≥ 1, ∀ {u : Physical.Velocity 2} {p : Periodic.Pressure 2},
      (∀ T : ℝ, 0 < T → Periodic.ClassicalOn ν (squareDatum R a) u p T) → ∀ H ≥ 0,
        (∫ t in 0..H, ∫ x in cell R, ‖Euclidean.laplacian (squareVelocity R u t) x‖^2) ≤ B := by
  obtain ⟨C,hC⟩ := initial_H1 a
  refine ⟨C/ν,?_⟩
  intro R hR u p front H hH
  let V := squareVelocity R u
  have eq : V 0 = squareSlice R (squareDatum R a) := by
    simp only [V,squareVelocity,mul_zero,(front 1 one_pos).initial]
  have sm : ContDiff ℝ ∞ (V 0) := contDiffOn_univ.mp
    ((square_smooth_window (R := R) front one_pos).1.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨⟨le_rfl,one_pos⟩,trivial⟩))
  have g := enstrophy_le_gradient (R := R) sm
  rw [eq] at g
  have eg := hC R hR
  have enon : 0 ≤ ∫ x in cell R, ‖squareSlice R (squareDatum R a) x‖^2 := integral_nonneg (fun _ => sq_nonneg _)
  have ef : 0 ≤ squareEnstrophy R (V H) := integral_nonneg (fun _ => div_nonneg (sq_nonneg _) (by norm_num))
  have bal := square_enstrophy_balance hν (show 0 < R by linarith) front hH
  change squareEnstrophy R (V H) + ν * _ = squareEnstrophy R (V 0) at bal
  rw [eq] at bal
  apply (le_div_iff₀ hν).mpr
  linarith

#print axioms square_enstrophy_balance
#print axioms square_laplacian_budget

end D1Transfer.PlanarSquares
