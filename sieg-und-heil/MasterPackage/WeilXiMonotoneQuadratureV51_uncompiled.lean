import MasterPackage.WeilXiGaussianMomentsV51_uncompiled

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped BigOperators Topology Interval

namespace MasterPackage.WeilXiMonotoneQuadratureV51

open WeilXiThetaPolynomialV50
open WeilXiGaussianMomentsV51
open WeilContourCountV44

/-! UNCOMPILED. Monotone-product quadrature. On [1,T] the finite
Gaussian prefactor decreases and the log moment weight increases.
Endpoint products bracket each cell, and their accumulated gap
telescopes. No high derivative bounds or Simpson premise is used. -/

def meshWidth (T : ℝ) (J : ℕ) : ℝ := (T-1)/(J : ℝ)
def meshNode (T : ℝ) (J j : ℕ) : ℝ := 1+meshWidth T J*(j : ℝ)

theorem meshWidth_nonneg (T : ℝ) (hT : 1≤T) (J : ℕ) :
    0≤meshWidth T J := div_nonneg (sub_nonneg.mpr hT) (by positivity)

theorem meshNode_zero (T : ℝ) (J : ℕ) : meshNode T J 0=1 := by
  simp [meshNode]

theorem meshNode_end (T : ℝ) (J : ℕ) (hJ : 0<J) :
    meshNode T J J=T := by
  have h : (J : ℝ)≠0 := by exact_mod_cast hJ.ne'
  unfold meshNode meshWidth
  field_simp [h] <;> ring

theorem meshNode_mono (T : ℝ) (hT : 1≤T) (J : ℕ) :
    Monotone (meshNode T J) := by
  intro a b hab
  unfold meshNode
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (by exact_mod_cast hab) (meshWidth_nonneg T hT J)) _

theorem meshNode_mem (T : ℝ) (hT : 1≤T) (J : ℕ) (hJ : 0<J)
    (j : ℕ) (hj : j≤J) : meshNode T J j∈Set.Icc (1 : ℝ) T := by
  have hm := meshNode_mono T hT J
  exact ⟨by rw [← meshNode_zero T J]; exact hm (Nat.zero_le _),
    by rw [← meshNode_end T J hJ]; exact hm hj⟩

theorem meshNode_step (T : ℝ) (J j : ℕ) :
    meshNode T J (j+1)-meshNode T J j=meshWidth T J := by
  unfold meshNode
  push_cast
  ring

theorem finite_telescope (f : ℕ → ℝ) (J : ℕ) :
    (∑ j ∈ Finset.range J, (f (j+1)-f j))=f J-f 0 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ,ih]
    ring

def lowerMomentSum (T : ℝ) (N k J : ℕ) : ℝ :=
  meshWidth T J*∑ j ∈ Finset.range J,
    finitePrefactor N (meshNode T J (j+1))*momentWeight k (meshNode T J j)

def upperMomentSum (T : ℝ) (N k J : ℕ) : ℝ :=
  meshWidth T J*∑ j ∈ Finset.range J,
    finitePrefactor N (meshNode T J j)*momentWeight k (meshNode T J (j+1))

theorem FINITE_MOMENT_BRACKET
    (T : ℝ) (hT : 1≤T) (N k J : ℕ) (hJ : 0<J) :
    lowerMomentSum T N k J≤finiteMoment T N k ∧
      finiteMoment T N k≤upperMomentSum T N k J := by
  let x := meshNode T J
  let f := finitePrefactor N
  let g := momentWeight k
  let d := meshWidth T J
  have hm := meshNode_mono T hT J
  have hi (j : ℕ) (hj : j<J) :
      IntervalIntegrable (finiteMomentDensity N k) volume (x j) (x (j+1)) := by
    apply ContinuousOn.intervalIntegrable_of_Icc (hm (show j≤j+1 by omega))
    apply (finiteMomentDensity_continuousOn N k).mono
    intro t ht
    exact (meshNode_mem T hT J hJ j hj.le).1.trans ht.1
  have hcell (j : ℕ) (hj : j<J) :
      d*(f (x (j+1))*g (x j))≤
        (∫ t in x j..x (j+1), finiteMomentDensity N k t) ∧
      (∫ t in x j..x (j+1), finiteMomentDensity N k t)≤
        d*(f (x j)*g (x (j+1))) := by
    have hab := hm (show j≤j+1 by omega)
    have ha := (meshNode_mem T hT J hJ j hj.le).1
    have hb := (meshNode_mem T hT J hJ (j+1) (by omega)).1
    have hlo (t : ℝ) (ht : t∈Set.Icc (x j) (x (j+1))) :
        f (x (j+1))*g (x j)≤finiteMomentDensity N k t := by
      have ht1 := ha.trans ht.1
      exact mul_le_mul
        (finitePrefactor_antitone N ht1 hb ht.2)
        (momentWeight_monotone k ha ht1 ht.1)
        (momentWeight_nonneg k (x j) ha)
        (finitePrefactor_nonneg N t ht1)
    have hup (t : ℝ) (ht : t∈Set.Icc (x j) (x (j+1))) :
        finiteMomentDensity N k t≤f (x j)*g (x (j+1)) := by
      have ht1 := ha.trans ht.1
      exact mul_le_mul
        (finitePrefactor_antitone N ha ht1 ht.1)
        (momentWeight_monotone k ht1 hb ht.2)
        (momentWeight_nonneg k t ht1)
        (finitePrefactor_nonneg N (x j) ha)
    have hl := intervalIntegral.integral_mono_on hab
      (intervalIntegrable_const : IntervalIntegrable
        (fun _ : ℝ => f (x (j+1))*g (x j)) volume (x j) (x (j+1)))
      (hi j hj) hlo
    have hu := intervalIntegral.integral_mono_on hab
      (hi j hj) (intervalIntegrable_const : IntervalIntegrable
        (fun _ : ℝ => f (x j)*g (x (j+1))) volume (x j) (x (j+1))) hup
    have hs : x (j+1)-x j=d := meshNode_step T J j
    rw [intervalIntegral.integral_const,smul_eq_mul,hs] at hl hu
    exact ⟨hl,hu⟩
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := x) (n := J) (f := finiteMomentDensity N k) (μ := volume) hi
  change (∑ j ∈ Finset.range J, ∫ t in x j..x (j+1), finiteMomentDensity N k t)=
    ∫ t in meshNode T J 0..meshNode T J J, finiteMomentDensity N k t at hsum
  rw [meshNode_zero T J,meshNode_end T J hJ] at hsum
  unfold finiteMoment lowerMomentSum upperMomentSum
  rw [← hsum,Finset.mul_sum,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum (fun j hj => (hcell j (Finset.mem_range.mp hj)).1),
    Finset.sum_le_sum (fun j hj => (hcell j (Finset.mem_range.mp hj)).2)⟩

/-- The total bracket width is controlled by endpoint variations,
rather than the number of cells times a worst derivative. -/
theorem FINITE_MOMENT_BRACKET_WIDTH
    (T : ℝ) (hT : 1≤T) (N k J : ℕ) (hJ : 0<J) :
    upperMomentSum T N k J-lowerMomentSum T N k J≤
      2*meshWidth T J*finitePrefactor N 1*momentWeight k T := by
  let x := meshNode T J
  let f := finitePrefactor N
  let g := momentWeight k
  let d := meshWidth T J
  have hm := meshNode_mono T hT J
  have hd : 0≤d := meshWidth_nonneg T hT J
  have hF : 0≤f 1 := finitePrefactor_nonneg N 1 le_rfl
  have hG : 0≤g T := momentWeight_nonneg k T hT
  have hcell (j : ℕ) (hj : j∈Finset.range J) :
      f (x j)*g (x (j+1))-f (x (j+1))*g (x j)≤
        g T*(f (x j)-f (x (j+1)))+
          f 1*(g (x (j+1))-g (x j)) := by
    have hj' := Finset.mem_range.mp hj
    have ha := meshNode_mem T hT J hJ j hj'.le
    have hb := meshNode_mem T hT J hJ (j+1) (by omega)
    have hab := hm (show j≤j+1 by omega)
    have hf := finitePrefactor_antitone N ha.1 hb.1 hab
    have hg := momentWeight_monotone k ha.1 hb.1 hab
    have hfb := finitePrefactor_antitone N le_rfl hb.1 hb.1
    have hgb := momentWeight_monotone k hb.1 hT hb.2
    calc
      _ = g (x (j+1))*(f (x j)-f (x (j+1)))+
          f (x (j+1))*(g (x (j+1))-g (x j)) := by ring
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_right hgb (sub_nonneg.mpr hf))
        (mul_le_mul_of_nonneg_right hfb (sub_nonneg.mpr hg))
  have hsum := Finset.sum_le_sum hcell
  have hfTel : (∑ j ∈ Finset.range J, (f (x j)-f (x (j+1))))=
      f 1-f T := by
    have h := finite_telescope (fun j => f (x j)) J
    change (∑ j ∈ Finset.range J, (f (x (j+1))-f (x j)))=f (x J)-f (x 0) at h
    calc
      _ = -(∑ j ∈ Finset.range J, (f (x (j+1))-f (x j))) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = _ := by
        rw [h]
        dsimp [x]
        rw [meshNode_zero T J,meshNode_end T J hJ]
        ring
  have hgTel : (∑ j ∈ Finset.range J, (g (x (j+1))-g (x j)))=
      g T-g 1 := by
    simpa only [x,meshNode_zero T J,meshNode_end T J hJ] using
      finite_telescope (fun j => g (x j)) J
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hfTel,hgTel] at hsum
  have hFend : 0≤f T := finitePrefactor_nonneg N T hT
  have hGstart : 0≤g 1 := momentWeight_nonneg k 1 le_rfl
  have hEnd : g T*(f 1-f T)+f 1*(g T-g 1)≤2*f 1*g T := by
    have h1 := mul_nonneg hG hFend
    have h2 := mul_nonneg hF hGstart
    nlinarith only [h1,h2]
  unfold upperMomentSum lowerMomentSum
  change d*(∑ j ∈ Finset.range J, f (x j)*g (x (j+1)))-
      d*(∑ j ∈ Finset.range J, f (x (j+1))*g (x j))≤2*d*f 1*g T
  rw [← mul_sub,← Finset.sum_sub_distrib]
  exact (mul_le_mul_of_nonneg_left (hsum.trans hEnd) hd).trans_eq (by ring)

def quadratureRadius (T : ℝ) (N k J : ℕ) : ℝ :=
  2*meshWidth T J*finitePrefactor N 1*momentWeight k T

theorem LOWER_MOMENT_SUM_ERROR
    (T : ℝ) (hT : 1≤T) (N k J : ℕ) (hJ : 0<J) :
    ‖(lowerMomentSum T N k J : ℂ)-(finiteMoment T N k : ℂ)‖≤
      quadratureRadius T N k J := by
  obtain ⟨hl,hu⟩ := FINITE_MOMENT_BRACKET T hT N k J hJ
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hl),neg_sub]
  exact (sub_le_sub_right hu _).trans
    (FINITE_MOMENT_BRACKET_WIDTH T hT N k J hJ)

def totalMomentRadius (T : ℝ) (N k J : ℕ) (η : ℝ) : ℝ :=
  η+quadratureRadius T N k J+finiteMomentTailRadius T N k

/-- Finite Gaussian sums plus endpoint quadrature supply the exact
V50 coefficient enclosure, including an independently certified
evaluation error of the finite expression. -/
theorem FINITE_GAUSSIAN_QUADRATURE_COEFFICIENT_ERROR
    (T : ℝ) (hT : 1≤T) (N k J : ℕ) (hJ : 0<J)
    (c : ℂ) (η : ℝ)
    (he : ‖c-(lowerMomentSum T N k J : ℂ)‖≤η) :
    ‖c-thetaMoment T k‖≤totalMomentRadius T N k J η := by
  have hq := LOWER_MOMENT_SUM_ERROR T hT N k J hJ
  have ht := FINITE_GAUSSIAN_MOMENT_ERROR T hT N k
  rw [norm_sub_rev] at ht
  rw [show c-thetaMoment T k =
    ((c-(lowerMomentSum T N k J : ℂ))+
      ((lowerMomentSum T N k J : ℂ)-(finiteMoment T N k : ℂ)))+
      ((finiteMoment T N k : ℂ)-thetaMoment T k) by ring]
  exact (norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add he hq)) ht)

theorem XI_FINITE_GAUSSIAN_POLYNOMIAL_UNIFORM_ERROR
    (B : ℕ) (R T : ℝ) (hR : 0≤R) (hT : 1≤T)
    (K N J : ℕ) (hJ : 0<J)
    (hK : compactExpRadius R T/((K+1 : ℕ) : ℝ)≤1/2)
    (c : ℕ → ℂ) (η : ℕ → ℝ)
    (he : ∀ k∈Finset.range K, ‖c k-(lowerMomentSum T N k J : ℂ)‖≤η k)
    (s : ℂ) (hs : ‖s‖≤R) (hRef : ‖1-s‖≤R)
    (hRe : s.re≤2*(B : ℝ)) (hReRef : (1-s).re≤2*(B : ℝ)) :
    ‖xiPolynomial K c s-principalXi s‖≤
      xiApproxRadius B R T K (fun k => totalMomentRadius T N k J (η k)) :=
  XI_THETA_POLYNOMIAL_UNIFORM_ERROR B R T hR hT K hK c _
    (fun k hk => FINITE_GAUSSIAN_QUADRATURE_COEFFICIENT_ERROR
      T hT N k J hJ (c k) (η k) (he k hk)) s hs hRef hRe hReRef

end MasterPackage.WeilXiMonotoneQuadratureV51
