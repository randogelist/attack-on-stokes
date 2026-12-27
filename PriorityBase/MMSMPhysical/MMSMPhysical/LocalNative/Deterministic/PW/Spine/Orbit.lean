import MMSMPhysical.LocalNative.Deterministic.main

/-! Regularity of translated slabs from operator norm estimates. -/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set FourierTransform
open scoped ENNReal Interval ContDiff Topology InnerProductSpace FourierTransform
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.LocalNative.Deterministic.PW
open CXCore
variable {d : ℕ}

namespace Orbit
open Translation Asymptotics
variable {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω] {M : Chart d Ω}

def lowerN (M : Chart d Ω) : ℕ → M.X →L[ℝ] M.X
  | 0 => ContinuousLinearMap.id ℝ _
  | n+1 => M.lower.comp (lowerN M n)

theorem lowerN_ae (n : ℕ) (u : M.X) :
    ∀ᵐ k ∂M.μ, (lowerN M n u).val k = (M.bessel k)⁻¹ ^ n • u.val k := by
  induction n with
  | zero => simp [lowerN]
  | succ n ih =>
    filter_upwards [M.lower_ae (lowerN M n u), ih] with k hk he
    change (M.lower (lowerN M n u)).val k = _
    rw [hk, he, smul_smul, pow_succ']

theorem cancel {z : M.X} (hz : z ∈ M.smoothCore) (m n : ℕ) :
    lowerN M n (M.higher (n + m) z) = M.higher m z := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [lowerN_ae n (M.higher (n+m) z), higher_spec M hz (n+m),
    higher_spec M hz m] with k h h' h''
  rw [h, h', h'', Chart.higherRaw, Chart.higherRaw, smul_smul, pow_add, ← mul_assoc,
    ← mul_pow, inv_mul_cancel₀ (M.bessel_pos k).ne', one_pow, one_mul]

-- Translation.remainder is private to Seed, so prove the scalar estimate here.
private theorem remainder (M : Chart d Ω) (a h : Fin d → ℝ) (k : Ω) :
    ‖χ M (a+h) k - χ M a k - χ M a k * exponent M h k‖ ≤ 3 * ‖exponent M h k‖^2 := by
  let z := exponent M h k
  have he : χ M (a+h) k = χ M a k * Complex.exp z :=
    (congrArg Complex.exp (exponent_add M a h k)).trans (Complex.exp_add _ _)
  rw [he,show χ M a k * Complex.exp z - χ M a k - χ M a k * exponent M h k =
      χ M a k * (Complex.exp z - 1 - z) by dsimp [z]; ring,
    norm_mul,unit,one_mul]
  change ‖Complex.exp z - 1 - z‖ ≤ 3 * ‖z‖^2
  by_cases hz : ‖z‖ ≤ 1
  · exact (Complex.norm_exp_sub_one_sub_id_le hz).trans (by nlinarith [sq_nonneg ‖z‖])
  have hu : ‖Complex.exp z‖ = 1 := unit M h k
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_sub_le (Complex.exp z) 1) (le_refl ‖z‖)).trans
  rw [hu,norm_one]
  nlinarith


variable (P : ProductFacts M)
abbrev Dir (d : ℕ) := Fin d → ℝ

private def diffDir : Dir d →L[ℝ] M.X →L[ℝ] M.X :=
  LinearMap.toContinuousLinearMap
    ({ toFun := reducedOp P
       map_add' := by
         intro a b
         apply ContinuousLinearMap.ext
         intro x
         apply Subtype.ext
         apply Lp.ext
         let A := reducedRaw P a x.val
         let B := reducedRaw P b x.val
         change (reducedRaw P (a+b) x.val : M.Full) =ᵐ[M.μ] (A+B : M.Full)
         filter_upwards [Lp.coeFn_add A B, reducedRaw_ae P (a+b) x.val,
           reducedRaw_ae P a x.val, reducedRaw_ae P b x.val] with k hs h h₁ h₂
         rw [hs, Pi.add_apply, h]
         dsimp only [A, B]
         rw [h₁, h₂, reduced, exponent_add, add_div, add_smul] <;> rfl
       map_smul' := by
         intro c a
         apply ContinuousLinearMap.ext
         intro x
         apply Subtype.ext
         apply Lp.ext
         change (reducedRaw P (c • a) x.val : M.Full) =ᵐ[M.μ] (c • reducedRaw P a x.val : M.Full)
         filter_upwards [Lp.coeFn_smul c (reducedRaw P a x.val),
           reducedRaw_ae P (c • a) x.val, reducedRaw_ae P a x.val] with k hs h h₁
         have hh : (∑ j, M.k k j * (c • a) j) = c * ∑ j, M.k k j * a j := by
           rw [Finset.mul_sum]
           apply Finset.sum_congr rfl
           intro j _
           rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]
         have he : reduced M (c • a) k = c • reduced M a k := by
           simp only [reduced, exponent, hh, Complex.ofReal_mul, Complex.real_smul]
           ring
         rw [hs, Pi.smul_apply, h, h₁, he, smul_assoc] } :
       Dir d →ₗ[ℝ] M.X →L[ℝ] M.X)

def shift (n : ℕ) (a : Dir d) := (op P a).comp (lowerN M n)

private def differential (n : ℕ) (a : Dir d) : Dir d →L[ℝ] M.X →L[ℝ] M.X :=
  (ContinuousLinearMap.compL ℝ M.X M.X M.X (shift P (n+1) a)).comp (diffDir P)

private theorem estimate (n : ℕ) (a h : Dir d) (x : M.X) :
    ‖shift P (n+2) (a+h) x - shift P (n+2) a x - differential P n a h x‖ ≤
      3 * ((d : ℝ) * ‖h‖)^2 * ‖x‖ := by
  let u := lowerN M (n+2) x
  let v := reducedOp P h x
  let w := lowerN M (n+1) v
  let A := op P (a+h) u
  let B := op P a u
  let C := op P a w
  change ‖A - B - C‖ ≤ _
  apply M.scale_bound _ _ (by positivity)
  have he : ∀ᵐ k ∂M.μ, v.val k = reduced M h k • x.val k := reducedRaw_ae P h x.val
  filter_upwards [Lp.coeFn_sub (A.val - B.val) C.val, Lp.coeFn_sub A.val B.val,
    op_ae P (a+h) u, op_ae P a u, op_ae P a w, lowerN_ae (n+2) x, lowerN_ae (n+1) v,
    he] with k h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  change ‖((A.val - B.val) - C.val) k‖ ≤ _
  rw [h₁, Pi.sub_apply, h₂, Pi.sub_apply]
  have hw : w.val k = exponent M h k • u.val k := by
    dsimp only [w, u]
    have hpow : (M.bessel k)⁻¹ ^ (n+2) =
        (M.bessel k)⁻¹ ^ (n+1) * (M.bessel k)⁻¹ := pow_succ _ (n+1)
    rw [h₇, h₈, h₆, hpow]
    ext i : 1
    simp only [PiLp.smul_apply, Complex.real_smul, smul_eq_mul, reduced, div_eq_mul_inv,
      Complex.ofReal_mul, Complex.ofReal_inv]
    ring
  dsimp only [A, B, C]
  rw [h₃, h₄, h₅, hw, smul_smul, ← sub_smul, ← sub_smul, norm_smul]
  have hb := M.bessel_pos k
  have hu : M.bessel k ^ 2 * ‖u.val k‖ ≤ ‖x.val k‖ := by
    dsimp only [u]
    rw [h₆, norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hb.le) (n+2)),
      ← mul_assoc, pow_add,
      mul_comm ((M.bessel k)⁻¹ ^ n), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hb.ne',
      one_pow, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (inv_nonneg.mpr hb.le) (inv_le_one_of_one_le₀ (M.one_le_bessel k)))
  have hb' := (remainder M a h k).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (exponent_bound P h k) 2) (by norm_num))
  apply (mul_le_mul_of_nonneg_right hb' (norm_nonneg _)).trans
  rw [mul_pow ((d : ℝ) * ‖h‖), ← mul_assoc (3 : ℝ),
    mul_assoc (3 * ((d : ℝ) * ‖h‖)^2)]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

-- Use the normed-space instances before specializing to operators on the chart.
private theorem deriv_of_estimate {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Dir d → F) (L : Dir d →L[ℝ] F) (a : Dir d)
    (bound : ∀ h, ‖f (a+h) - f a - L h‖ ≤ 3 * ((d : ℝ) * ‖h‖)^2) :
    HasFDerivAt f L a ∧ ContinuousAt f a := by
  suffices hd : HasFDerivAt f L a from ⟨hd, hd.continuousAt⟩
  refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr (isLittleO_iff.mpr ?_)
  intro ε hε
  have hc : Tendsto (fun h : Dir d => (3 * (d : ℝ)^2) * ‖h‖) (𝓝 0) (𝓝 0) := by
    have hc' : Continuous (fun h : Dir d => (3 * (d : ℝ)^2) * ‖h‖) :=
      continuous_const.mul continuous_norm
    simpa only [norm_zero, mul_zero] using hc'.tendsto 0
  filter_upwards [hc.eventually_lt_const hε] with h hh
  apply (bound h).trans
  calc
    _ = (3 * (d : ℝ)^2) * ‖h‖ * ‖h‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hh.le (norm_nonneg _)

-- Take the operator norm and perform the induction in an arbitrary normed space.
private theorem smooth_of_estimate {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : ℕ → Dir d → X →L[ℝ] X) (L : ℕ → Dir d → Dir d →L[ℝ] X →L[ℝ] X)
    (D : Dir d →L[ℝ] X →L[ℝ] X)
    (bound : ∀ m a h x, ‖S (m+2) (a+h) x - S (m+2) a x - L m a h x‖ ≤
      3 * ((d : ℝ) * ‖h‖)^2 * ‖x‖)
    (step : ∀ m a h, L (m+1) a h = (S (m+2) a).comp (D h))
    (n : ℕ) : ContDiff ℝ n (S (n+2)) := by
  have hd (m : ℕ) (a : Dir d) : HasFDerivAt (S (m+2)) (L m a) a := by
    refine (deriv_of_estimate (S (m+2)) (L m a) a ?_).1
    intro h
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    exact bound m a h x
  induction n with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun a => (hd 0 a).continuousAt)
  | succ n ih =>
    change ContDiff ℝ ((n : ℕ∞ω) + 1) (S (n+1+2))
    apply contDiff_succ_iff_fderiv_apply.mpr
    refine ⟨fun a => (hd (n+1) a).differentiableAt, ?_, ?_⟩
    · simp
    intro h
    have he : (fun a => fderiv ℝ (S (n+1+2)) a h) =
        fun a => (S (n+2) a).comp (D h) := by
      funext a
      rw [(hd (n+1) a).fderiv, step]
    rw [he]
    exact ih.clm_comp contDiff_const

set_option synthInstance.maxHeartbeats 150000 in
theorem smooth_shift (n : ℕ) : ContDiff ℝ n (shift P (n+2)) :=
  smooth_of_estimate (X := M.window.X) (shift P) (differential P) (diffDir P)
    (estimate P) (fun _ _ _ => rfl) n

def coords (d : ℕ) : Euclidean.Space d →L[ℝ] Dir d :=
  ContinuousLinearMap.pi fun i => EuclideanSpace.proj i

def lifted (m : ℕ) (z : ℝ → M.X) (w : ℝ × Euclidean.Space d) :=
  op P (coords d w.2) (M.higher m (z w.1))

theorem smooth_lifted (m : ℕ) {s T : ℝ} {z : ℝ → M.X} (hz : SmoothSlab M s T z) :
    ContDiffOn ℝ ∞ (lifted P m z) {w | w.1 ∈ tailSet s T} := by
  apply contDiffOn_infty.mpr
  intro n
  let I : Set (ℝ × Euclidean.Space d) := {w | w.1 ∈ tailSet s T}
  have hh : ContDiffOn ℝ n (fun w : ℝ × Euclidean.Space d =>
      M.higher (n+2+m) (z w.1)) I :=
    (contDiffOn_infty.mp (hz.2 (n+2+m)) n).comp contDiffOn_fst
      (fun _ hw => tail_mem hw)
  have hc : ContDiff ℝ n (fun w : ℝ × Euclidean.Space d =>
      shift P (n+2) (coords d w.2)) :=
    (smooth_shift P n).comp ((coords d).contDiff.comp contDiff_snd)
  apply (hc.contDiffOn.clm_apply hh).congr
  intro w hw
  change op P (coords d w.2) (M.higher m (z w.1)) =
    op P (coords d w.2) (lowerN M (n+2) (M.higher (n+2+m) (z w.1)))
  rw [cancel (hz.1 _ (tail_mem hw))]

end Orbit

end MMSMPhysical.LocalNative.Deterministic.PW
end
