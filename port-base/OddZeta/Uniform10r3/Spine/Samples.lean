import OddZeta.Uniform10r3.Spine.CauchySampling
import OddZeta.Uniform10r3.Spine.ComplexWeight
import OddZeta.Uniform10r3.Spine.SampleIdentity
import OddZeta.Uniform10r3.Spine.Circles

/-! Compact sample space for the actual truncation. -/
noncomputable section
namespace UniformOddZeta.Sampling
open Matrix

def rad (t : ℕ) : ℝ := ((M t:ℝ)⁻¹)^3
def fieldTerm (r t m : ℕ) : ℝ :=
  (r:ℝ) * M t * Fourier.quartic (ratio r) (((M t:ℝ)/endpoint t m)^2)

abbrev Point (t N : ℕ) := Fin N × ↥(Metric.closedBall (0:ℂ) (rad t))

def node {t N : ℕ} (a : Point t N) : ℂ := (endpoint t a.1.val:ℂ) + a.2.val

def samples {r t : ℕ} (I : Pick r t) (N : ℕ) (a : Point t N) : Fin (size r t) → ℂ :=
  rowAt I (node a) (fieldTerm r t a.1.val)

theorem rad_spec (t : ℕ) (ht : 1 ≤ t) : 0 < rad t ∧ rad t < 1 := by
  have hm : (1:ℝ) < M t := by exact_mod_cast (show 1 < M t by unfold M; omega)
  have hp : (0:ℝ) < M t := zero_lt_one.trans hm
  unfold rad
  exact ⟨by positivity, pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hm) (by decide)⟩

theorem node_ne {t N : ℕ} (a : Point t N) (ht : 1 ≤ t) : node a ≠ 0 := by
  have hh : node a ∈ Metric.closedBall (endpoint t a.1.val:ℂ) (rad t) := by
    rw [Metric.mem_closedBall, dist_eq_norm, node, add_sub_cancel_left]
    simpa only [Metric.mem_closedBall, dist_zero_right] using a.2.property
  have hn := re_gt_of_closedBall t a.1.val (rad_spec t ht).2 hh
  intro hz
  rw [hz, Complex.zero_re] at hn
  exact (not_lt_of_ge (Nat.cast_nonneg _)) hn

theorem continuous_samples {r t : ℕ} (I : Pick r t) (N : ℕ) (ht : 1 ≤ t) :
    Continuous (samples I N) := by
  have hz : Continuous (node (t := t) (N := N)) := by
    have hc : Continuous (fun j : Fin N => (endpoint t j.val:ℂ)) :=
      continuous_of_discreteTopology
    exact (hc.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd)
  have he : Continuous (fun j : Fin N => (↑(Real.exp (fieldTerm r t j.val / 2)) : ℂ)) :=
    continuous_of_discreteTopology
  refine continuous_pi fun i => ?_
  exact ((he.comp continuous_fst).div (hz.pow (2*halfDegree r t))
    (fun a => pow_ne_zero _ (node_ne a ht))).mul ((hz.pow 2).pow (I i).val)

def circleWeight (r t m : ℕ) (B : ℝ) : Prop :=
  ∀ u : ℂ, ‖u‖ = rad t →
    ‖wc r t ((endpoint t m:ℂ) + u)‖ * ‖(endpoint t m:ℂ) + u‖^(4 * halfDegree r t) ≤
      B * Real.exp (fieldTerm r t m)

def complexTrunc {r t : ℕ} (I J : Pick r t) (N : ℕ) :=
  Matrix.of fun i j => ∑ m ∈ Finset.range N, (summand r t ((I i).val + (J j).val) m:ℂ)

theorem complexTrunc_norm {r t : ℕ} (I J : Pick r t) (N : ℕ) :
    ‖(complexTrunc I J N).det‖ = |(truncBlock r t I J N).det| := by
  have he : complexTrunc I J N = (truncBlock r t I J N).map Complex.ofRealHom := by
    apply Matrix.ext
    intro i j
    simp [complexTrunc, truncBlock]
  have hh : complexTrunc I J N = Complex.ofRealHom.mapMatrix (truncBlock r t I J N) := he
  rw [hh, ← RingHom.map_det]
  change ‖((truncBlock r t I J N).det : ℂ)‖ = _
  rw [Complex.norm_real, Real.norm_eq_abs]

theorem term_bound {r t : ℕ} (I J : Pick r t) (N : ℕ) (ht : 1 ≤ t) (m : ℕ)
    (hm : m < N) (B : ℝ) (hw : circleWeight r t m B) (c d : Fin (size r t) → ℂ) :
    ∃ w : Point t N,
      ‖∑ i, ∑ j, (c i*d j) * (summand r t ((I i).val + (J j).val) m:ℂ)‖ ≤
        ((rad t)⁻¹^(r-1) * B) * ‖c ⬝ᵥ samples I N w‖ * ‖d ⬝ᵥ samples J N w‖ := by
  obtain ⟨hp,hl⟩ := rad_spec t ht
  let f (i j : Fin (size r t)) (z : ℂ) := wc r t z * (z^2)^((I i).val + (J j).val)
  obtain ⟨u,hu,h⟩ := bilinear_cauchy (r-1) (endpoint t m:ℂ) (rad t) hp f
    (fun i j => wc_monomial_differentiableOn r t _ m hl) c d
  let w : Point t N := (⟨m,hm⟩, ⟨u, by simpa only [Metric.mem_closedBall, dist_zero_right] using hu.le⟩)
  refine ⟨w,?_⟩
  simp only [summand_complex]
  refine h.trans ?_
  have hi := sample_identity I J (node w) (wc r t (node w)) (fieldTerm r t m) B
    (node_ne w ht) (hw u hu) c d
  refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (rad t)⁻¹^(r-1))).trans ?_
  simp only [mul_assoc, samples]
  exact le_rfl

theorem finite_comparison {r t : ℕ} (I J : Pick r t) (N : ℕ) (ht : 1 ≤ t) (hn : 1 ≤ N)
    (b : ℕ → ℝ) (hb : ∀ m, 0 ≤ b m) (hw : ∀ m, circleWeight r t m (b m)) :
    Dominated (complexTrunc I J N) (samples I N) (samples J N)
      ((rad t)⁻¹^(r-1) * ∑ m ∈ Finset.range N, b m) := by
  have hp := (rad_spec t ht).1
  letI : Nonempty (Point t N) :=
    ⟨(⟨0,hn⟩, ⟨0, Metric.mem_closedBall_self hp.le⟩)⟩
  rw [Finset.mul_sum]
  exact finite_domination N (fun m i j => (summand r t ((I i).val + (J j).val) m:ℂ))
    (samples I N) (samples J N) (continuous_samples I N ht) (continuous_samples J N ht)
    (fun m => (rad t)⁻¹^(r-1) * b m) (fun m => mul_nonneg (by positivity) (hb m))
    (fun m hm => term_bound I J N ht m hm (b m) (hw m))

#print axioms UniformOddZeta.Sampling.finite_comparison
#print axioms UniformOddZeta.Sampling.complexTrunc_norm
end UniformOddZeta.Sampling
