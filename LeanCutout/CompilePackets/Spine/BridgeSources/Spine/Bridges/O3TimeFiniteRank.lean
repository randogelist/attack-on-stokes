import Spine.Bridges.O3WindowWorkConvergence
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# O3.4: finite-rank time approximation of a smooth reference

The spatial test core is a real linear subspace of a normed jet space.
Only approximation of the initial slice and of each time derivative
in that norm is required. Smooth bump weights give finite-rank
approximation of the derivative on a closed window. Integrating the
scalar weights and approximating the initial slice gives simultaneous
C¹ convergence. The final time bump preserves both jets on the window.

This is independent of the weak momentum equation. Construction of
the physical spatial jet core and the native reference's continuity
in that norm remain separate obligations.

Candidate source, not a native work-pass receipt.
-/
namespace AttackOnStokes.Bridges.O3TimeFiniteRank

open Set Filter Metric MeasureTheory
open scoped ContDiff Topology Interval BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

section Approximation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ E)

/-- Approximate a continuous curve on a compact interval by finitely
many fixed elements of the spatial core with smooth scalar weights.
A positive regularization of the weight denominator makes all
coefficients globally smooth, even outside the interval. -/
theorem smooth_finite_rank {a b : ℝ} (hab : a ≤ b) (f : ℝ → E)
    (hf : ContinuousOn f (Icc a b))
    (dense : ∀ t ∈ Icc a b, ∀ e > (0:ℝ),
      ∃ z : S, ‖(z:E)-f t‖ ≤ e)
    {e : ℝ} (he : 0<e) :
    ∃ (m : ℕ) (z : Fin m → S) (w : Fin m → ℝ → ℝ),
      (∀ j, ContDiff ℝ ∞ (w j)) ∧
      ∀ t ∈ Icc a b, ‖(∑ j, w j t • (z j:E))-f t‖ ≤ 3*e := by
  classical
  obtain ⟨r,hr,near⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) e he
  let I := Icc a b
  let bump (c : I) : ContDiffBump (c:ℝ) :=
    ⟨r/2,r,by positivity,by linarith⟩
  have cover : I ⊆ ⋃ c : I, ball (c:ℝ) (r/2) := by
    intro t ht
    exact mem_iUnion.mpr ⟨⟨t,ht⟩,mem_ball_self (by positivity)⟩
  obtain ⟨A,hA⟩ := (isCompact_Icc : IsCompact I).elim_finite_subcover
    (fun c : I => ball (c:ℝ) (r/2)) (fun _ => isOpen_ball) cover
  let J := {c : I // c ∈ A}
  letI : Fintype J := inferInstanceAs (Fintype {x : I // x ∈ A})
  let c (j : J) : I := j.1
  have hcover (t : ℝ) (ht : t∈I) :
      ∃ j : J, t∈ball (c j:ℝ) (r/2) := by
    obtain ⟨q,hq⟩ := mem_iUnion.mp (hA ht)
    obtain ⟨hqA,hqt⟩ := mem_iUnion.mp hq
    exact ⟨⟨q,hqA⟩,hqt⟩
  choose z hz using fun j : J => dense (c j) (c j).2 e he
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  let L : ℝ := max K 0
  let sigma : ℝ := e/(L+1)
  have hL : 0≤L := le_max_right _ _
  have hs : 0<sigma := div_pos he (by linarith)
  let D (t : ℝ) : ℝ := sigma+∑ j : J,bump (c j) t
  have Dpos (t : ℝ) : 0<D t := by
    unfold D
    exact add_pos_of_pos_of_nonneg hs (Finset.sum_nonneg fun j _ => (bump (c j)).nonneg)
  have Done (t : ℝ) (ht : t∈I) : 1≤D t := by
    obtain ⟨j,hj⟩ := hcover t ht
    have H := Finset.single_le_sum (f:=fun k : J => bump (c k) t)
      (fun k _ => (bump (c k)).nonneg) (Finset.mem_univ j)
    rw [(bump (c j)).one_of_mem_closedBall (ball_subset_closedBall hj)] at H
    unfold D
    linarith
  let w (j : J) (t : ℝ) : ℝ := bump (c j) t / D t
  have hD : ContDiff ℝ ∞ D :=
    contDiff_const.add (ContDiff.sum fun j _ => (bump (c j)).contDiff)
  have hw (j : J) : ContDiff ℝ ∞ (w j) :=
    (bump (c j)).contDiff.div hD (fun t => (Dpos t).ne')
  have Hrank : ∀ t∈Icc a b,
      ‖(∑ j : J,w j t • (z j:E))-f t‖≤3*e := by
    intro t ht
    have err (j : J) :
        ‖bump (c j) t • ((z j:E)-f t)‖ ≤
          bump (c j) t*(2*e) := by
      by_cases h : bump (c j) t=0
      · simp [h]
      have hball : t∈ball (c j:ℝ) r := by
        have hh : t∈Function.support (bump (c j)) := h
        rw [(bump (c j)).support_eq] at hh
        exact hh
      have hd : ‖f (c j)-f t‖ ≤ e := by
        have H := near (c j) (c j).2 t ht
          (by simpa only [dist_comm] using hball)
        simpa only [dist_eq_norm] using H.le
      have hz' : ‖(z j:E)-f t‖ ≤ 2*e := by
        have H := norm_add_le ((z j:E)-f (c j)) (f (c j)-f t)
        rw [sub_add_sub_cancel] at H
        linarith only [H,hz j,hd]
      rw [norm_smul,Real.norm_of_nonneg (bump (c j)).nonneg]
      exact mul_le_mul_of_nonneg_left hz' (bump (c j)).nonneg
    have hsum : ‖∑ j : J,bump (c j) t • ((z j:E)-f t)‖ ≤
        (∑ j : J,bump (c j) t)*(2*e) := by
      calc
        _ ≤ ∑ j : J,‖bump (c j) t • ((z j:E)-f t)‖ := norm_sum_le _ _
        _ ≤ ∑ j : J,bump (c j) t*(2*e) := Finset.sum_le_sum (fun j _ => err j)
        _ = _ := (Finset.sum_mul _ _ _).symm
    have hsmall : sigma*‖f t‖ ≤ e := by
      have H := (hK t ht).trans (le_max_left K 0)
      calc
        _ ≤ sigma*L := mul_le_mul_of_nonneg_left H hs.le
        _ ≤ sigma*(L+1) := mul_le_mul_of_nonneg_left (by linarith) hs.le
        _ = e := by dsimp [sigma]; field_simp
    have read :
        D t • ((∑ j : J,w j t • (z j:E))-f t) =
          (∑ j : J,bump (c j) t • ((z j:E)-f t))-sigma • f t := by
      rw [smul_sub,Finset.smul_sum]
      have H (j : J) : D t • (w j t • (z j:E))=bump (c j) t • (z j:E) := by
        rw [smul_smul]
        congr 1
        dsimp [w]
        field_simp [(Dpos t).ne']
      simp_rw [H,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul]
      dsimp [D]
      rw [add_smul]
      abel
    have H := norm_sub_le (∑ j : J,bump (c j) t • ((z j:E)-f t)) (sigma • f t)
    rw [← read,norm_smul,Real.norm_of_nonneg (Dpos t).le,
      norm_smul,Real.norm_of_nonneg hs.le] at H
    have hd : D t*‖(∑ j : J,w j t • (z j:E))-f t‖ ≤ D t*(3*e) := by
      have H1 : (∑ j : J,bump (c j) t) ≤ D t := by
        unfold D; linarith
      have H2 := mul_le_mul_of_nonneg_right H1 (show 0≤2*e by positivity)
      have H3 := mul_le_mul_of_nonneg_right (Done t ht) he.le
      linarith only [H,hsum,hsmall,H2,H3]
    exact (mul_le_mul_left (Dpos t)).mp hd
  let eJ := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J,z ∘ eJ,w ∘ eJ,fun j => hw (eJ j),?_⟩
  intro t ht
  change ‖(∑ j : Fin (Fintype.card J),w (eJ j) t • (z (eJ j):E))-f t‖≤3*e
  rw [eJ.sum_comp (fun j => w j t • (z j:E))]
  exact Hrank t ht

private theorem primitive_smooth (w : ℝ → ℝ) (hw : ContDiff ℝ ∞ w) (a : ℝ) :
    ContDiff ℝ ∞ (fun t => ∫ r in a..t,w r) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (hw.continuous.integral_hasStrictDerivAt a t).differentiableAt,?_⟩
  have H : deriv (fun t => ∫ r in a..t,w r) = w :=
    funext fun t => (hw.continuous.integral_hasStrictDerivAt a t).hasDerivAt.deriv
  rw [H]
  exact hw

/-- A finite-rank approximation in a single norm controlling the
spatial jets. The error in the value is bounded by the initial
error plus the length of the interval times the derivative error.
Both bounds can be made arbitrarily small. -/
theorem finite_rank_C1 {a b : ℝ} (hab : a≤b) (f f' : ℝ → E)
    (der : ∀ t∈Icc a b,HasDerivAt f (f' t) t)
    (cont : ContinuousOn f' (Icc a b))
    (dense0 : ∀ e> (0:ℝ),∃ z : S,‖(z:E)-f a‖≤e)
    (dense1 : ∀ t∈Icc a b,∀ e>(0:ℝ),∃ z:S,‖(z:E)-f' t‖≤e)
    {e : ℝ} (he : 0<e) :
    ∃ (m : ℕ) (z0 : S) (z : Fin m → S) (w : Fin m → ℝ → ℝ),
      (∀ j, ContDiff ℝ ∞ (w j)) ∧
      let g := fun t => (z0:E)+∑ j, w j t • (z j:E)
      (∀ t∈Icc a b, ‖g t-f t‖≤e*(1+3*(b-a))) ∧
      ∀ t∈Icc a b,‖deriv g t-f' t‖≤3*e := by
  classical
  obtain ⟨z0,h0⟩ := dense0 e he
  obtain ⟨m,z,w,hw,approx⟩ := smooth_finite_rank S hab f' cont dense1 he
  let J := Fin m
  let A (j : J) (t : ℝ) := ∫ r in a..t,w j r
  let g (t : ℝ) := (z0:E)+∑ j : J,A j t • (z j:E)
  let dg (t : ℝ) := ∑ j : J,w j t • (z j:E)
  have hder (t : ℝ) : HasDerivAt g (dg t) t := by
    apply HasDerivAt.const_add
    exact HasDerivAt.fun_sum fun j _ =>
      ((hw j).continuous.integral_hasStrictDerivAt a t).hasDerivAt.smul_const (z j:E)
  have hval (t : ℝ) (ht : t∈Icc a b) :
      ‖g t-f t‖≤e*(1+3*(b-a)) := by
    have Hd : ∀ r∈Icc a t,HasDerivWithinAt (fun r => g r-f r)
        (dg r-f' r) (Icc a t) r := fun r hr =>
      ((hder r).sub (der r ⟨hr.1,hr.2.trans ht.2⟩)).hasDerivWithinAt
    have H := norm_image_sub_le_of_norm_deriv_le_segment' Hd
      (fun r hr => approx r ⟨hr.1,hr.2.le.trans ht.2⟩) t ⟨ht.1,le_rfl⟩
    have ga : g a=(z0:E) := by simp [g,A]
    have tri := norm_add_le ((g t-f t)-(g a-f a)) (g a-f a)
    rw [sub_add_cancel,ga] at tri
    nlinarith only [H,tri,h0,mul_le_mul_of_nonneg_left ht.2 he.le]
  refine ⟨m,z0,z,A,fun j => primitive_smooth _ (hw j) a,hval,?_⟩
  intro t ht
  change ‖deriv g t-f' t‖≤3*e
  rw [(hder t).deriv]
  exact approx t ht

end Approximation

#check @smooth_finite_rank
#check @finite_rank_C1
end
end AttackOnStokes.Bridges.O3TimeFiniteRank
