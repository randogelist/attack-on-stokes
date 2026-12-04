import ModifiedNSE.AllDimensions

namespace D1Transfer
namespace Localization

open ModifiedNSE Euclidean
open scoped ContDiff Topology

private abbrev X := Euclidean.Space 3
private noncomputable def D (i : Fin 3) (f : X → ℝ) (x : X) :=
  fderiv ℝ f x (Euclidean.basis i)

private theorem smoothD {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ (D i f) := (hf.fderiv_right (by simp)).clm_apply contDiff_const

/-- Smooth scalar fields have commuting second coordinate derivatives. -/
theorem commD {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin 3) (x : X) :
    D i (D j f) x = D j (D i f) x := by
  let eval (k : Fin 3) : (X →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Euclidean.basis k)
  have hd := ((hf.contDiffAt (x := x)).fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have he (k l : Fin 3) : D k (D l f) x = fderiv ℝ (fderiv ℝ f) x (Euclidean.basis k) (Euclidean.basis l) :=
    congrArg (fun A : X →L[ℝ] ℝ => A (Euclidean.basis k)) (((eval l).hasFDerivAt.comp x hd.hasFDerivAt).fderiv)
  rw [he, he]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; decide)).eq _ _

private def vec (a b c : ℝ) : X := WithLp.toLp 2 ![a,b,c]

private theorem smoothVec {a b c : X → ℝ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (fun x => vec (a x) (b x) (c x)) := by
  apply (PiLp.contDiff_toLp (p := 2) (𝕜 := ℝ)).comp
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

private noncomputable def minorD (f g : X → ℝ) (i j : Fin 3) (x : X) :=
  D i f x * D j g x - D j f x * D i g x

private theorem smoothMinor {f g : X → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i j : Fin 3) :
    ContDiff ℝ ∞ (minorD f g i j) :=
  ((smoothD hf i).mul (smoothD hg j)).sub ((smoothD hf j).mul (smoothD hg i))

private noncomputable def flux (w f g : X → ℝ) (x : X) : X :=
  vec (w x * minorD f g 1 2 x) (w x * minorD f g 2 0 x) (w x * minorD f g 0 1 x)

private theorem smoothFlux {w f g : X → ℝ} (hw : ContDiff ℝ ∞ w) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (flux w f g) :=
  smoothVec (hw.mul (smoothMinor hf hg 1 2)) (hw.mul (smoothMinor hf hg 2 0))
    (hw.mul (smoothMinor hf hg 0 1))

private noncomputable def jac (w f g : X → ℝ) (x : X) :=
  D 0 w x * minorD f g 1 2 x + D 1 w x * minorD f g 2 0 x + D 2 w x * minorD f g 0 1 x

private theorem projD {v : X → X} (hv : ContDiff ℝ ∞ v) (i j : Fin 3) (x : X) :
    D i (fun y => v y j) x = spatialDerivative v i x j := by
  let L : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) j
  exact congrArg (fun A : X →L[ℝ] ℝ => A (Euclidean.basis i))
    ((L.hasFDerivAt.comp x ((hv.differentiable (by simp) x).hasFDerivAt)).fderiv)

private theorem divergence_flux {w f g : X → ℝ} (hw : ContDiff ℝ ∞ w)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : X) :
    divergence (flux w f g) x = jac w f g x := by
  have prod {a b : X → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (k : Fin 3) :
      D k (fun y => a y * b y) x = D k a x * b x + a x * D k b x := by
    have H := congrArg (fun A : X →L[ℝ] ℝ => A (Euclidean.basis k))
      (((ha.differentiable (by simp) x).hasFDerivAt.mul (hb.differentiable (by simp) x).hasFDerivAt).fderiv)
    simpa [D, add_comm, mul_comm, Pi.mul_def] using H
  have sub {a b : X → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (k : Fin 3) :
      D k (fun y => a y - b y) x = D k a x - D k b x :=
    congrArg (fun A : X →L[ℝ] ℝ => A (Euclidean.basis k))
      (((ha.differentiable (by simp) x).hasFDerivAt.sub (hb.differentiable (by simp) x).hasFDerivAt).fderiv)
  have dm (k i j : Fin 3) : D k (minorD f g i j) x =
      (D k (D i f) x * D j g x + D i f x * D k (D j g) x) -
      (D k (D j f) x * D i g x + D j f x * D k (D i g) x) := by
    unfold minorD
    rw [sub (a := fun y => D i f y * D j g y) (b := fun y => D j f y * D i g y)
      ((smoothD hf i).mul (smoothD hg j)) ((smoothD hf j).mul (smoothD hg i)),
      prod (smoothD hf i) (smoothD hg j), prod (smoothD hf j) (smoothD hg i)]
  simp only [divergence, Fin.sum_univ_three, ← projD (smoothFlux hw hf hg)]
  change D 0 (fun y => w y * minorD f g 1 2 y) x +
    D 1 (fun y => w y * minorD f g 2 0 y) x +
    D 2 (fun y => w y * minorD f g 0 1 y) x = _
  rw [prod hw (smoothMinor hf hg 1 2), prod hw (smoothMinor hf hg 2 0),
    prod hw (smoothMinor hf hg 0 1)]
  simp only [dm, jac, commD hf 1 0, commD hf 2 0, commD hf 2 1,
    commD hg 1 0, commD hg 2 0, commD hg 2 1]
  ring


private abbrev component (v : X → X) (j : Fin 3) (x : X) := v x j

private theorem smoothComp {v : X → X} (hv : ContDiff ℝ ∞ v) (j : Fin 3) :
    ContDiff ℝ ∞ (component v j) := by
  let L : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) j
  exact L.contDiff.comp hv

private theorem chainD {f : X → ℝ} {F : X → X} (hf : ContDiff ℝ ∞ f)
    (hF : ContDiff ℝ ∞ F) (i : Fin 3) (x : X) :
    D i (f ∘ F) x =
      D 0 f (F x) * D i (component F 0) x + D 1 f (F x) * D i (component F 1) x +
      D 2 f (F x) * D i (component F 2) x := by
  let z := spatialDerivative F i x
  have split : z = z 0 • Euclidean.basis 0 + z 1 • Euclidean.basis 1 + z 2 • Euclidean.basis 2 := by
    ext j
    fin_cases j <;> simp [Euclidean.basis, PiLp.add_apply, PiLp.smul_apply]
  simp only [projD hF]
  unfold D
  rw [fderiv_comp x (hf.differentiable (by simp) _) (hF.differentiable (by simp) _)]
  change fderiv ℝ f (F x) z = _
  rw [split, map_add, map_add, map_smul, map_smul, map_smul]
  dsimp only [z, smul_eq_mul]
  ring

private noncomputable def piola (b F : X → X) (x : X) : X :=
  let f := component F
  let w (j : Fin 3) := component b j ∘ F
  flux (w 0) (f 1) (f 2) x + flux (w 1) (f 2) (f 0) x + flux (w 2) (f 0) (f 1) x

private theorem divergence_add {v w : X → X} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (x : X) :
    divergence (fun y => v y + w y) x = divergence v x + divergence w x := by
  unfold divergence spatialDerivative
  rw [fderiv_fun_add (hv.differentiable (by simp) x) (hw.differentiable (by simp) x)]
  simp [PiLp.add_apply, Finset.sum_add_distrib]

private theorem piola_smooth {b F : X → X} (hb : ContDiff ℝ ∞ b) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (piola b F) := by
  have h (i j k : Fin 3) := smoothFlux ((smoothComp hb i).comp hF) (smoothComp hF j) (smoothComp hF k)
  exact ((h 0 1 2).add (h 1 2 0)).add (h 2 0 1)

/-- The divergence of the cofactor pullback, including at a singular
derivative of the coordinate map. -/
theorem piola_divergence {b F : X → X} (hb : ContDiff ℝ ∞ b) (hF : ContDiff ℝ ∞ F) (x : X) :
    divergence (piola b F) x = divergence b (F x) * jac (component F 0) (component F 1) (component F 2) x := by
  let P (i j k : Fin 3) := flux (component b i ∘ F) (component F j) (component F k)
  have h (i j k : Fin 3) : ContDiff ℝ ∞ (P i j k) :=
    smoothFlux ((smoothComp hb i).comp hF) (smoothComp hF j) (smoothComp hF k)
  change divergence (fun y => P 0 1 2 y + P 1 2 0 y + P 2 0 1 y) x = _
  rw [divergence_add ((h 0 1 2).add (h 1 2 0)) (h 2 0 1),
    divergence_add (h 0 1 2) (h 1 2 0)]
  have divP (i j k : Fin 3) : divergence (P i j k) x =
      jac (component b i ∘ F) (component F j) (component F k) x :=
    divergence_flux ((smoothComp hb i).comp hF) (smoothComp hF j) (smoothComp hF k) x
  simp only [divP]
  have chain (k i : Fin 3) := chainD (smoothComp hb k) hF i x
  simp only [jac, minorD, chain, divergence, Fin.sum_univ_three, ← projD hb]
  ring


private theorem piola_congr {F G : X → X} {x : X} (eq : F =ᶠ[𝓝 x] G) (b : X → X) :
    piola b F x = piola b G x := by
  have hd (j i : Fin 3) : D i (component F j) x = D i (component G j) x := by
    have h : component F j =ᶠ[𝓝 x] component G j := eq.fun_comp (fun y : X => y j)
    exact congrArg (fun A : X →L[ℝ] ℝ => A (Euclidean.basis i)) h.fderiv_eq
  simp only [piola, flux, minorD, hd, Function.comp_apply, eq.eq_of_nhds]

private theorem piola_id (b : X → X) (x : X) : piola b id x = b x := by
  have hd (i j : Fin 3) : D i (component id j) x = Euclidean.basis i j := by
    let L : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) j
    exact congrArg (fun A : X →L[ℝ] ℝ => A (Euclidean.basis i)) (L.hasFDerivAt (x := x)).fderiv
  ext i
  fin_cases i <;> simp [piola, flux, minorD, hd, vec, Euclidean.basis, PiLp.add_apply]

private theorem piola_zero (b : X → X) (x : X) : piola b (fun _ => 0) x = 0 := by
  have hd (i j : Fin 3) : D i (component (fun _ => 0) j) x = 0 := by
    change fderiv ℝ (fun _ : X => (0 : X) j) x (Euclidean.basis i) = 0
    simp
  ext i
  fin_cases i <;> simp [piola, flux, minorD, hd, vec, PiLp.add_apply]


private noncomputable def baseBump : ContDiffBump (0 : X) := ⟨2,3,by norm_num,by norm_num⟩
private noncomputable def baseMap (x : X) : X := baseBump x • x
private theorem smoothBase : ContDiff ℝ ∞ baseMap := baseBump.contDiff.smul contDiff_id

private theorem scale_div {b : X → X} (hb : ContDiff ℝ ∞ b) (c : ℝ) (x : X) :
    divergence (fun y => b (c • y)) x = c * divergence b (c • x) := by
  let L : X →L[ℝ] X := c • ContinuousLinearMap.id ℝ X
  have H := ((hb.differentiable (by simp) (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv
  unfold divergence spatialDerivative
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (fderiv ℝ (b ∘ L) x (Euclidean.basis i)) i = _
  rw [H]
  simp [L, PiLp.smul_apply]

private noncomputable def localized (R : ℝ) (b : X → X) (x : X) : X :=
  piola (fun y => b (R • y)) baseMap (R⁻¹ • x)

private theorem localize_inside (b : X → X) {R : ℝ} (hR : 0 < R)
    {x : X} (hx : x ∈ Metric.closedBall 0 R) : localized R b x = b x := by
  have hr : ‖R⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_le_iff₀ hR, mul_one]
    simpa using Metric.mem_closedBall.mp hx
  have ball : R⁻¹ • x ∈ Metric.ball (0 : X) 2 := by simpa using (lt_of_le_of_lt hr (by norm_num : (1:ℝ)<2))
  have he : baseMap =ᶠ[𝓝 (R⁻¹ • x)] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds ball] with y hy
    change baseBump y • y = y
    rw [baseBump.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_smul]
  unfold localized
  rw [piola_congr he, piola_id]
  simp [smul_smul, hR.ne']

private theorem localize_outside (b : X → X) {R : ℝ} (hR : 0 < R)
    {x : X} (hx : x ∉ Metric.closedBall 0 (3*R)) : localized R b x = 0 := by
  have hr : 3 < ‖R⁻¹ • x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), lt_inv_mul_iff₀ hR]
    have hn : 3*R < ‖x‖ := by simpa using hx
    linarith
  have out : R⁻¹ • x ∉ Metric.closedBall (0 : X) 3 := by simpa using hr
  have he : baseMap =ᶠ[𝓝 (R⁻¹ • x)] (fun _ => 0) := by
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds out] with y hy
    change baseBump y • y = 0
    rw [baseBump.zero_of_le_dist (le_of_not_ge (show ¬ Dist.dist y 0 ≤ 3 from hy)), zero_smul]
  exact (piola_congr he _).trans (piola_zero _ _)

private theorem localized_spec (b : X → X) (hb : ContDiff ℝ ∞ b)
    (hdiv : ∀ x, divergence b x = 0) {R : ℝ} (hR : 0 < R) :
    ∃ a : Euclidean.Datum 3, (a.value : X → X) = localized R b ∧
      tsupport a.value ⊆ Metric.closedBall 0 (3*R) := by
  have dilation (c : ℝ) : ContDiff ℝ ∞ (fun y : X => c • y) :=
    (c • ContinuousLinearMap.id ℝ X).contDiff
  have hs : ContDiff ℝ ∞ (fun y : X => b (R • y)) := hb.comp (dilation R)
  have hc : ContDiff ℝ ∞ (localized R b) :=
    (piola_smooth hs smoothBase).comp (dilation R⁻¹)
  have supp : tsupport (localized R b) ⊆ Metric.closedBall 0 (3*R) :=
    closure_minimal (fun x hx => by by_contra hn; exact hx (localize_outside b hR hn)) Metric.isClosed_closedBall
  have compact : HasCompactSupport (localized R b) :=
    (isCompact_closedBall (0 : X) (3*R)).of_isClosed_subset isClosed_closure supp
  refine ⟨⟨compact.toSchwartzMap hc, ?_⟩, rfl, supp⟩
  intro x
  change divergence (fun y => piola (fun z => b (R • z)) baseMap (R⁻¹ • y)) x = 0
  rw [scale_div (piola_smooth hs smoothBase), piola_divergence hs smoothBase, scale_div hb, hdiv]
  ring

/-- Every smooth solenoidal field on the lifted three-dimensional space
has a compactly supported solenoidal Schwartz extension of its restriction
to a prescribed closed ball. -/
theorem exists_localized_datum (b : X → X) (hb : ContDiff ℝ ∞ b)
    (hdiv : ∀ x, divergence b x = 0) {R : ℝ} (hR : 0 < R) :
    ∃ a : Euclidean.Datum 3, Set.EqOn a.value b (Metric.closedBall 0 R) ∧
      tsupport a.value ⊆ Metric.closedBall 0 (3*R) := by
  obtain ⟨a,he,hs⟩ := localized_spec b hb hdiv hR
  exact ⟨a, fun x hx => (congrFun he x).trans (localize_inside b hR hx), hs⟩

#print axioms exists_localized_datum


/-- The Piola localization of a bounded field stays bounded independently
of the radius. The cofactor matrix is evaluated on one fixed compact ball. -/
theorem exists_uniformly_bounded_localized_data (b : X → X) (hb : ContDiff ℝ ∞ b)
    (hdiv : ∀ x, divergence b x = 0) {B : ℝ} (hB : ∀ x, ‖b x‖ ≤ B) :
    ∃ C : ℝ, ∀ R > (0:ℝ), ∃ a : Euclidean.Datum 3,
      Set.EqOn a.value b (Metric.closedBall 0 R) ∧
      tsupport a.value ⊆ Metric.closedBall 0 (3*R) ∧ ∀ x, ‖a.value x‖ ≤ C := by
  let f := component baseMap
  let col (j k : Fin 3) := flux (fun _ => 1) (f j) (f k)
  have hc (j k : Fin 3) : Continuous (col j k) :=
    (smoothFlux contDiff_const (smoothComp smoothBase j) (smoothComp smoothBase k)).continuous
  let A (y : X) := ‖col 1 2 y‖ + ‖col 2 0 y‖ + ‖col 0 1 y‖
  have cA : Continuous A := (((hc 1 2).norm.add (hc 2 0).norm).add (hc 0 1).norm)
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:X) 3).exists_bound_of_continuousOn cA.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨max (B*K) 0, ?_⟩
  intro R hR
  obtain ⟨a,he,hs⟩ := localized_spec b hb hdiv hR
  refine ⟨a,fun x hx => (congrFun he x).trans (localize_inside b hR hx),hs,?_⟩
  intro x
  rw [congrFun he x]
  by_cases hx : x ∈ Metric.closedBall 0 (3*R)
  · let y := R⁻¹ • x
    have hy : y ∈ Metric.closedBall (0:X) 3 := by
      change Dist.dist (R⁻¹ • x) 0 ≤ 3
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_le_iff₀ hR]
      have h := Metric.mem_closedBall.mp hx
      simpa [mul_comm] using h
    let z := b (R • baseMap y)
    have extract (w : X → ℝ) (j k : Fin 3) : flux w (f j) (f k) y = w y • col j k y := by
      ext l
      fin_cases l <;> simp [flux, col, vec, PiLp.smul_apply]
    have eq : localized R b x = z 0 • col 1 2 y + z 1 • col 2 0 y + z 2 • col 0 1 y := by
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (extract _ 1 2) (extract _ 2 0)) (extract _ 0 1)
    have scalar (j : Fin 3) : ‖z j‖ ≤ B := (PiLp.norm_apply_le z j).trans (hB _)
    have term (i j k : Fin 3) : ‖z i • col j k y‖ ≤ B * ‖col j k y‖ := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (scalar i) (norm_nonneg _)
    have hAy : A y ≤ K := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hK y hy)
    rw [eq]
    calc
      _ ≤ (‖z 0 • col 1 2 y‖ + ‖z 1 • col 2 0 y‖) + ‖z 2 • col 0 1 y‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ B*‖col 1 2 y‖ + B*‖col 2 0 y‖ + B*‖col 0 1 y‖ :=
        add_le_add (add_le_add (term 0 1 2) (term 1 2 0)) (term 2 0 1)
      _ = B * A y := by dsimp [A]; ring
      _ ≤ B*K := mul_le_mul_of_nonneg_left hAy hB0
      _ ≤ _ := le_max_left _ _
  · rw [localize_outside b hR hx, norm_zero]
    exact le_max_right _ _

#print axioms exists_uniformly_bounded_localized_data


open Filter MeasureTheory ProbabilityTheory

/-- Gaussian averages of uniformly bounded localized data converge to the
free heat evolution uniformly on every bounded space-time cylinder, with
the variance 2νt prescribed by the viscosity. -/
theorem localized_heat_convergence (a : ℕ → X → X) (b : X → X)
    (ca : ∀ n, Continuous (a n)) (cb : Continuous b)
    {A B : ℝ} (ha : ∀ n x, ‖a n x‖ ≤ A) (hb : ∀ x, ‖b x‖ ≤ B)
    (agree : ∀ n, Set.EqOn (a n) b (Metric.closedBall 0 ((n:ℝ)+1)))
    {ν H : ℝ} (hν : 0 ≤ ν) (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : X, ‖x‖ ≤ D → ∀ t ∈ Set.Icc (0:ℝ) H,
      ‖(∫ z, a n (x + Real.sqrt (2*ν*t) • z) ∂(stdGaussian X)) -
        (∫ z, b (x + Real.sqrt (2*ν*t) • z) ∂(stdGaussian X))‖ < ε := by
  let μ : Measure X := stdGaussian X
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (stdGaussian X))
  let S := Real.sqrt (2*ν*H)
  let M := A+B
  have m0 : 0 ≤ M := add_nonneg ((norm_nonneg _).trans (ha 0 0)) ((norm_nonneg _).trans (hb 0))
  let far (n : ℕ) := {z : X | (n:ℝ)+1 < D + S*‖z‖}
  let tail (n : ℕ) := (far n).indicator (fun _ : X => M)
  have meas (n : ℕ) : MeasurableSet (far n) := isOpen_lt continuous_const
    (continuous_const.add (continuous_const.mul continuous_norm)) |>.measurableSet
  have intTail (n : ℕ) : Integrable (tail n) μ := (integrable_const M).indicator (meas n)
  have lim : Tendsto (fun n => ∫ z, tail n z ∂μ) atTop (𝓝 0) := by
    have hh := tendsto_integral_of_dominated_convergence (μ := μ) (F := tail) (f := fun _ => 0)
      (fun _ => M) (fun n => (intTail n).aestronglyMeasurable) (integrable_const M)
    simp only [integral_zero] at hh
    apply hh
    · intro n
      apply Eventually.of_forall
      intro z
      by_cases hz : z ∈ far n <;> simp [tail,hz,Real.norm_eq_abs,abs_of_nonneg m0,m0]
    · apply Eventually.of_forall
      intro z
      obtain ⟨N,hN⟩ := exists_nat_ge (D + S*‖z‖)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      have h : z ∉ far n := by
        change ¬ (n:ℝ)+1 < D + S*‖z‖
        have hle : (N:ℝ) ≤ n := Nat.cast_le.mpr hn
        linarith
      simp [tail,h]
  filter_upwards [lim.eventually (gt_mem_nhds hε)] with n hn
  intro x hx t ht
  let c := Real.sqrt (2*ν*t)
  let shift (z : X) := x + c • z
  have cs : Continuous shift := continuous_const.add (c • ContinuousLinearMap.id ℝ X).continuous
  have rad : c ≤ S := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  have ia : Integrable (fun z => a n (shift z)) μ := Integrable.of_bound ((ca n).comp cs).aestronglyMeasurable A
    (Eventually.of_forall (fun z => ha n (shift z)))
  have ib : Integrable (fun z => b (shift z)) μ := Integrable.of_bound (cb.comp cs).aestronglyMeasurable B
    (Eventually.of_forall (fun z => hb (shift z)))
  change ‖(∫ z, a n (shift z) ∂μ) - ∫ z, b (shift z) ∂μ‖ < ε
  rw [← integral_sub ia ib]
  apply lt_of_le_of_lt ((norm_integral_le_integral_norm _).trans (integral_mono (ia.sub ib).norm (intTail n) ?_)) hn
  intro z
  change ‖a n (shift z) - b (shift z)‖ ≤ tail n z
  by_cases hz : z ∈ far n
  · simpa only [tail, Set.indicator_of_mem hz, M] using
      (norm_sub_le (a n (shift z)) (b (shift z))).trans (add_le_add (ha n _) (hb _))
  · have hin : shift z ∈ Metric.closedBall 0 ((n:ℝ)+1) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      apply (norm_add_le _ _).trans
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (add_le_add hx (mul_le_mul_of_nonneg_right rad (norm_nonneg z))).trans (le_of_not_gt hz)
    simp [tail,hz,agree n hin]

#print axioms localized_heat_convergence

end Localization
end D1Transfer
