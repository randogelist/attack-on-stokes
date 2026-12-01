import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.Tactic

open Filter MeasureTheory Set
open scoped BigOperators Topology

noncomputable section
namespace AHVR.PrimeReconstruction

private def kernel (a t c : ℝ) : ℝ := a / ((t - c)^2 + a^2)

private lemma kernel_continuous {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Continuous (fun t => kernel a t c) := by
  unfold kernel
  exact continuous_const.div (by fun_prop) (fun t => by positivity)

private lemma kernel_nonneg {a : ℝ} (ha : 0 < a) (t c : ℝ) :
    0 ≤ kernel a t c := by unfold kernel; positivity

/-- Changing variables t = c + au removes all dependence on the width from the kernel. -/
private lemma rescale_kernel_integral (f : ℝ → ℝ) (c : ℝ) {a : ℝ} (ha : 0 < a) :
    (∫ t, f t * kernel a t c) =
      ∫ u : ℝ, f (a*u+c) * (1+u^2)⁻¹ := by
  let G (t : ℝ) := f t * kernel a t c
  have h := Measure.integral_comp_mul_left (fun y : ℝ => G (y+c)) a
  change (∫ u : ℝ, G (a*u+c)) = |a⁻¹| • ∫ y : ℝ, G (y+c) at h
  rw [integral_add_right_eq_self G c, abs_of_pos (inv_pos.mpr ha), smul_eq_mul] at h
  calc
    (∫ t, f t * kernel a t c) = a * (∫ u : ℝ, G (a*u+c)) := by
      rw [h, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with u
      dsimp [G, kernel]
      rw [add_sub_cancel_right]
      have hu : (1 : ℝ)+u^2 ≠ 0 := by positivity
      have had : (a*u)^2+a^2 ≠ 0 := by positivity
      field_simp [hu, had]
      <;> ring

private lemma kernel_mass (c : ℝ) {a : ℝ} (ha : 0 < a) :
    (∫ t, kernel a t c) = Real.pi := by
  simpa only [one_mul, integral_univ_inv_one_add_sq] using
    rescale_kernel_integral (fun _ => 1) c ha

private lemma kernel_integrable (c : ℝ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun t => kernel a t c) := by
  apply Integrable.of_integral_ne_zero
  rw [kernel_mass c ha]
  exact Real.pi_ne_zero

/-- A single occurrence of an ordinate converges to an atom of mass π. -/
private lemma kernel_atom_limit (f : ℝ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    (c : ℝ) {w : ℕ → ℝ} (hw : Tendsto w atTop (𝓝 0))
    (hwpos : ∀ᶠ n in atTop, 0 < w n) :
    Tendsto (fun n => ∫ t, f t * kernel (w n) t c) atTop (𝓝 (f c * Real.pi)) := by
  obtain ⟨M,hM⟩ := hf.bounded_above_of_compact_support hc
  let K (u : ℝ) := (1+u^2)⁻¹
  have hK : Continuous K := by
    unfold K
    exact (by fun_prop : Continuous (fun u : ℝ => 1 + u^2)).inv₀ (fun u => by positivity)
  have hD : Tendsto (fun n => ∫ u : ℝ, f (w n*u+c) * K u) atTop
      (𝓝 (∫ u : ℝ, f c * K u)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun u => M * K u)
    · filter_upwards with n
      exact ((hf.comp (by fun_prop : Continuous (fun u : ℝ => w n*u+c))).mul hK).aestronglyMeasurable
    · filter_upwards with n
      filter_upwards with u
      have hu : 0 ≤ K u := by dsimp [K]; positivity
      rw [norm_mul, Real.norm_of_nonneg hu]
      exact mul_le_mul_of_nonneg_right (hM _) hu
    · exact integrable_inv_one_add_sq.const_mul M
    · filter_upwards with u
      have harg : Tendsto (fun n => w n*u+c) atTop (𝓝 c) := by
        simpa using (hw.mul_const u).add_const c
      exact (hf.continuousAt.tendsto.comp harg).mul tendsto_const_nhds
  rw [integral_const_mul, show (∫ u, K u) = Real.pi from integral_univ_inv_one_add_sq] at hD
  refine hD.congr' ?_
  filter_upwards [hwpos] with n hn
  exact (rescale_kernel_integral f c hn).symm

private lemma test_kernel_integrable (f : ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Integrable (fun t => f t * kernel a t c) :=
  (hf.mul (kernel_continuous ha c)).integrable_of_hasCompactSupport hc.mul_right

/-- A common integrable majorant after summing over ordinates. Multiplication by
1+c² is controlled by 2(1+t²)+2(t-c)². The estimate stays bounded as a tends to zero. -/
private lemma weighted_kernel_bound (f : ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) :
    ∃ D : ℝ, ∀ (a c : ℝ), 0 < a → a ≤ 1 →
      (∫ t, ‖f t * kernel a t c‖) ≤ D / (1+c^2) := by
  let g (t : ℝ) := (1+t^2) * ‖f t‖
  have hg : Continuous g := (by fun_prop : Continuous (fun t : ℝ => 1+t^2)).mul hf.norm
  have hcg : HasCompactSupport g := hc.norm.mul_left
  obtain ⟨M,hM⟩ := hg.bounded_above_of_compact_support hcg
  refine ⟨2*M*Real.pi + 2*∫ t, ‖f t‖, ?_⟩
  intro a c ha ha1
  have hnf := (hf.integrable_of_hasCompactSupport (μ := volume) hc).norm
  have hfk := (test_kernel_integrable f hf hc ha c).norm
  have hk := kernel_integrable c ha
  have hmain (t : ℝ) : ‖f t * kernel a t c‖ * (1+c^2) ≤
      (2*M)*kernel a t c + 2*‖f t‖ := by
    have hk0 := kernel_nonneg ha t c
    have ht : 1+c^2 ≤ 2*(1+t^2)+2*(t-c)^2 := by nlinarith [sq_nonneg (2*t-c)]
    have hb : kernel a t c * (t-c)^2 ≤ 1 := by
      have he : kernel a t c * ((t-c)^2+a^2) = a := by
        unfold kernel
        exact div_mul_cancel₀ _ (by positivity)
      nlinarith [mul_nonneg hk0 (sq_nonneg a)]
    have hgM : (1+t^2)*‖f t‖ ≤ M :=
      (le_abs_self (g t)).trans (hM t)
    rw [norm_mul, Real.norm_of_nonneg hk0]
    calc
      _ ≤ ‖f t‖ * kernel a t c * (2*(1+t^2)+2*(t-c)^2) :=
        mul_le_mul_of_nonneg_left ht (mul_nonneg (norm_nonneg _) hk0)
      _ = 2*((1+t^2)*‖f t‖)*kernel a t c + (2*‖f t‖)*(kernel a t c*(t-c)^2) := by ring
      _ ≤ 2*M*kernel a t c + (2*‖f t‖)*1 :=
        add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hgM (by norm_num : (0 : ℝ) ≤ 2)) hk0)
          (mul_le_mul_of_nonneg_left hb (by positivity))
      _ = _ := by ring
  apply (le_div_iff₀ (by positivity : 0 < 1+c^2)).2
  have h := integral_mono (hfk.mul_const (1+c^2))
    ((hk.const_mul (2*M)).add (hnf.const_mul 2)) hmain
  simpa only [integral_add' (hk.const_mul (2*M)) (hnf.const_mul 2), integral_const_mul,
    integral_mul_const, kernel_mass c ha] using h

/-- Weak convergence of the positive Poisson sum for any multiplicity-indexed
family satisfying the same reference summability as an AHVR character witness. -/
theorem poisson_spectrum_weak_limit {ι : Type*} (γ : ι → ℝ)
    (hγ : Summable (fun i => (1 : ℝ)/(1+(γ i)^2)))
    (f : ℝ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    {w : ℕ → ℝ} (hw : Tendsto w atTop (𝓝 0)) (hwpos : ∀ᶠ n in atTop, 0 < w n) :
    Tendsto (fun n => Real.pi⁻¹ * ∫ t, f t * ∑' i, w n / ((t-γ i)^2+(w n)^2))
      atTop (𝓝 (∑' i, f (γ i))) := by
  classical
  have hsup : Function.support (fun i => (1 : ℝ)/(1+(γ i)^2)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro i
    change (1 : ℝ)/(1+(γ i)^2) ≠ 0
    positivity
  have hsuppCount := hγ.countable_support
  rw [hsup] at hsuppCount
  letI : Countable ι := Set.countable_univ_iff.mp hsuppCount
  obtain ⟨D,hD⟩ := weighted_kernel_bound f hf hc
  let B (i : ι) := D/(1+(γ i)^2)
  have hB : Summable B := by simpa [B, div_eq_mul_inv] using hγ.mul_left D
  have hsmall : ∀ᶠ n in atTop, w n ≤ 1 :=
    (hw.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)).mono fun _ h => h.le
  have hT : Tendsto (fun n => ∑' i, ∫ t, f t * kernel (w n) t (γ i))
      atTop (𝓝 (∑' i, f (γ i) * Real.pi)) := by
    apply tendsto_tsum_of_dominated_convergence hB
    · exact fun i => kernel_atom_limit f hf hc (γ i) hw hwpos
    · filter_upwards [hwpos,hsmall] with n hn hn'
      intro i
      exact (norm_integral_le_integral_norm _).trans (hD _ _ hn hn')
  have hi : ∀ᶠ n in atTop, (∑' i, ∫ t, f t * kernel (w n) t (γ i)) =
      ∫ t, f t * ∑' i, kernel (w n) t (γ i) := by
    filter_upwards [hwpos,hsmall] with n hn hn'
    have hs : Summable (fun i => ∫ t, ‖f t * kernel (w n) t (γ i)‖) :=
      hB.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
        (fun i => hD _ (γ i) hn hn')
    have he := integral_tsum_of_summable_integral_norm
      (fun i => test_kernel_integrable f hf hc hn (γ i)) hs
    simpa only [tsum_mul_left] using he
  have h := (hT.congr' hi).const_mul Real.pi⁻¹
  rw [tsum_mul_right (a := Real.pi) (f := fun i => f (γ i))] at h
  have hnormalize : Real.pi⁻¹ * ((∑' i, f (γ i)) * Real.pi) = ∑' i, f (γ i) := by
    rw [mul_comm (∑' i, f (γ i)) Real.pi, ← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul]
  rw [hnormalize] at h
  exact h

end AHVR.PrimeReconstruction
