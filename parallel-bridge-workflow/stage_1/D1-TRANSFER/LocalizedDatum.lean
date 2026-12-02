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

private theorem commD {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin 3) (x : X) :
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

/-- Every smooth solenoidal field on the lifted three-dimensional space
has a compactly supported solenoidal Schwartz extension of its restriction
to a prescribed closed ball. -/
theorem exists_localized_datum (b : X → X) (hb : ContDiff ℝ ∞ b)
    (hdiv : ∀ x, divergence b x = 0) {R : ℝ} (hR : 0 < R) :
    ∃ a : Euclidean.Datum 3, Set.EqOn a.value b (Metric.closedBall 0 R) ∧
      tsupport a.value ⊆ Metric.closedBall 0 (3*R) := by
  let χ : ContDiffBump (0 : X) := ⟨2*R, 3*R, by linarith, by linarith⟩
  let F (x : X) := χ x • x
  have hF : ContDiff ℝ ∞ F := χ.contDiff.smul contDiff_id
  let v := piola b F
  have inside {x : X} (hx : x ∈ Metric.closedBall 0 R) : v x = b x := by
    have ball : x ∈ Metric.ball (0 : X) (2*R) := by
      exact lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by linarith)
    have h : F =ᶠ[𝓝 x] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds ball] with y hy
      change χ y • y = y
      rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_smul]
    exact (piola_congr h b).trans (piola_id b x)
  have outside {x : X} (hx : x ∉ Metric.closedBall 0 (3*R)) : v x = 0 := by
    have h : F =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
      change χ y • y = 0
      rw [χ.zero_of_le_dist (le_of_not_ge (show ¬ Dist.dist y 0 ≤ 3*R from hy)), zero_smul]
    exact (piola_congr h b).trans (piola_zero b x)
  have supp : tsupport v ⊆ Metric.closedBall 0 (3*R) :=
    closure_minimal (fun x hx => by by_contra hn; exact hx (outside hn)) Metric.isClosed_closedBall
  have compact : HasCompactSupport v :=
    (isCompact_closedBall (0 : X) (3*R)).of_isClosed_subset isClosed_closure supp
  let a : Euclidean.Datum 3 := ⟨compact.toSchwartzMap (piola_smooth hb hF), by
    intro x
    change divergence (piola b F) x = 0
    rw [piola_divergence hb hF, hdiv, zero_mul]⟩
  exact ⟨a, fun _ hx => inside hx, supp⟩

#print axioms exists_localized_datum

end Localization
end D1Transfer
