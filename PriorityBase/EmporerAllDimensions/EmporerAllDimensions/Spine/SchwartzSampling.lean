import EmporerAllDimensions.Spine.RealSlots
import EmporerAllDimensions.Spine.SchwartzSplit
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.PSeries

/-!
The real rapid sequence space is a complemented subspace of scalar Schwartz
space in every positive dimension. Restrict to the positive integral points
on the first coordinate axis, and interpolate by disjoint translates of a
single smooth bump. Both estimates use the native topologies.
-/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.SchwartzSampling

open AttackOnStokes.Bridges.DomainFrechetIsomorphism
open ModifiedNSE.Euclidean SchwartzSplit RealSlots Filter
open scoped SchwartzMap BigOperators Topology ContDiff

variable {d : ℕ} [NeZero d]

def site (d : ℕ) [NeZero d] (n : ℕ) : V d :=
  (1 + (n : ℝ)) • basis (0 : Fin d)

theorem norm_site (d : ℕ) [NeZero d] (n : ℕ) : ‖site d n‖ = 1 + (n : ℝ) := by
  have h : ‖basis (0 : Fin d)‖ = 1 := by simp [basis, EuclideanSpace.single]
  rw [site, norm_smul, h, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

private theorem separated (d : ℕ) [NeZero d] {m n : ℕ} (h : m ≠ n) :
    1 ≤ dist (site d m) (site d n) := by
  have hb : ‖basis (0 : Fin d)‖ = 1 := by simp [basis, EuclideanSpace.single]
  rw [dist_eq_norm, site, site, ← sub_smul, norm_smul, hb, mul_one, Real.norm_eq_abs]
  rcases lt_or_gt_of_ne h with h | h
  · have hh : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show m+1 ≤ n from h)
    linarith [neg_le_abs ((1 + (m : ℝ)) - (1 + (n : ℝ)))]
  · have hh : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show n+1 ≤ m from h)
    linarith [le_abs_self ((1 + (m : ℝ)) - (1 + (n : ℝ)))]

def tailWeight (n : ℕ) : ℝ := 1 / (1 + (n : ℝ)) ^ 2

private theorem tailWeight_summable : Summable tailWeight := by
  change Summable (fun n : ℕ => 1 / (1 + (n : ℝ)) ^ 2)
  have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have h' := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).mpr h
  exact h'.congr (fun n => by simp [add_comm])

def values (f : Scalar d) (n : ℕ) : ℝ := f (site d n)

theorem values_bounds (f : Scalar d) (k : ℕ) :
    Summable (fun n => rapidWeight k n * ‖values f n‖) ∧
    rapidMass k (values f) ≤ (∑' n, tailWeight n) * SchwartzMap.seminorm ℝ (k+2) 0 f := by
  have hn (n : ℕ) : 0 ≤ rapidWeight k n * ‖values f n‖ := by
    unfold rapidWeight
    positivity
  have he (n : ℕ) : rapidWeight k n * ‖values f n‖ ≤
      tailWeight n * SchwartzMap.seminorm ℝ (k+2) 0 f := by
    have h := SchwartzMap.norm_pow_mul_le_seminorm ℝ f (k+2) (site d n)
    rw [norm_site, pow_add] at h
    unfold rapidWeight values tailWeight
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_right_comm]
    exact h
  have hg := tailWeight_summable.mul_right (SchwartzMap.seminorm ℝ (k+2) 0 f)
  have hf := Summable.of_nonneg_of_le hn he hg
  refine ⟨hf, (hf.tsum_le_tsum he hg).trans_eq ?_⟩
  rw [tsum_mul_right]

def sampleLinear (d : ℕ) [NeZero d] : Scalar d →ₗ[ℝ] rapidSpace where
  toFun f := ⟨values f, fun k => (values_bounds f k).1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Sampling is continuous from the Schwartz topology to all weighted ℓ¹ levels. -/
def sample (d : ℕ) [NeZero d] :
    letI : TopologicalSpace rapidSpace := rapidTopology
    Scalar d →L[ℝ] rapidSpace := by
  letI : TopologicalSpace rapidSpace := rapidTopology
  refine { sampleLinear d with cont := ?_ }
  apply continuous_iff_continuousAt.mpr
  intro f
  apply (tendsto_rapid (𝓝 f) (sampleLinear d) (sampleLinear d f)).mpr
  intro k
  have hc : Continuous (SchwartzMap.seminorm ℝ (k+2) 0 : Scalar d → ℝ) :=
    (schwartz_withSeminorms ℝ (V d) ℝ).continuous_seminorm (k+2, 0)
  have ha : Continuous (fun g : Scalar d => g - f) := continuous_id.sub continuous_const
  have ht : Tendsto (fun g : Scalar d => SchwartzMap.seminorm ℝ (k+2) 0 (g-f))
      (𝓝 f) (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, map_zero] using (hc.comp ha).tendsto f
  have hu := ht.const_mul (∑' n, tailWeight n)
  rw [mul_zero] at hu
  refine squeeze_zero ?_ ?_ hu
  · intro g
    exact (norm_nonneg _).trans_eq (norm_rapidLevel _ _)
  · intro g
    rw [← map_sub]
    exact (values_bounds (g-f) k).2

private def bumpData (d : ℕ) : ContDiffBump (0 : V d) :=
  ⟨1/8, 1/4, by norm_num, by norm_num⟩

private def bump (d : ℕ) : Scalar d :=
  (bumpData d).hasCompactSupport.toSchwartzMap (bumpData d).contDiff

private def translate (d : ℕ) [NeZero d] (n : ℕ) : Scalar d :=
  SchwartzMap.compSubConstCLM ℝ (site d n) (bump d)

private theorem translate_site (d : ℕ) [NeZero d] (n : ℕ) :
    translate d n (site d n) = 1 := by
  change bumpData d (site d n - site d n) = 1
  rw [sub_self]
  exact (bumpData d).eventuallyEq_one.self_of_nhds

private theorem translate_zero {x : V d} {n : ℕ} (h : 1/4 ≤ dist x (site d n)) :
    translate d n x = 0 := by
  change bumpData d (x - site d n) = 0
  apply (bumpData d).zero_of_le_dist
  rw [dist_zero_right, ← dist_eq_norm]
  exact h

open Classical in
def interpolate (d : ℕ) [NeZero d] (c : rapidSpace) (x : V d) : ℝ :=
  if h : ∃ n, dist x (site d n) < 1/3 then
    c.val h.choose • translate d h.choose x
  else 0

private theorem nearby (c : rapidSpace) {x : V d} {n : ℕ}
    (hx : dist x (site d n) < 1/3) :
    interpolate d c =ᶠ[𝓝 x] fun y => c.val n • translate d n y := by
  have hm : Metric.ball (site d n) (1/3) ∈ 𝓝 x :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hx)
  filter_upwards [hm] with y hy
  have hy' := Metric.mem_ball.mp hy
  have h : ∃ m, dist y (site d m) < 1/3 := ⟨n, hy'⟩
  have hi : h.choose = n := by
    by_contra he
    have ht := dist_triangle (site d h.choose) y (site d n)
    rw [dist_comm (site d h.choose) y] at ht
    linarith [separated d he, h.choose_spec]
  unfold interpolate
  rw [dif_pos h, hi]

private theorem away (c : rapidSpace) {x : V d}
    (hx : ¬ ∃ n, dist x (site d n) < 1/3) :
    interpolate d c =ᶠ[𝓝 x] (0 : V d → ℝ) := by
  filter_upwards [Metric.ball_mem_nhds x (show (0 : ℝ) < 1/12 by norm_num)] with y hy
  have hy' := Metric.mem_ball.mp hy
  rw [dist_comm y x] at hy'
  change interpolate d c y = 0
  unfold interpolate
  split
  · rename_i h
    have hdist : 1/3 ≤ dist x (site d h.choose) :=
      le_of_not_gt (fun e => hx ⟨_, e⟩)
    have hz : 1/4 ≤ dist y (site d h.choose) := by
      linarith [dist_triangle x y (site d h.choose)]
    rw [translate_zero hz, smul_zero]
  · rfl

theorem interpolate_site (d : ℕ) [NeZero d] (c : rapidSpace) (n : ℕ) :
    interpolate d c (site d n) = c.val n := by
  have hx : dist (site d n) (site d n) < 1/3 := by rw [dist_self]; norm_num
  rw [(nearby c hx).self_of_nhds]
  change c.val n • translate d n (site d n) = c.val n
  rw [translate_site, smul_eq_mul, mul_one]

private theorem interpolate_smooth (d : ℕ) [NeZero d] (c : rapidSpace) :
    ContDiff ℝ ∞ (interpolate d c) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : ∃ n, dist x (site d n) < 1/3
  · obtain ⟨n, hn⟩ := h
    have ht : ContDiff ℝ ∞ (fun y => c.val n • translate d n y) :=
      (translate d n).smooth'.const_smul (c.val n)
    exact ht.contDiffAt.congr_of_eventuallyEq (nearby c hn)
  · have hz : ContDiff ℝ ∞ (0 : V d → ℝ) := contDiff_const
    exact hz.contDiffAt.congr_of_eventuallyEq (away c h)

private theorem translate_bound (d : ℕ) [NeZero d] (n j : ℕ) (x : V d) :
    ‖iteratedFDeriv ℝ j (translate d n) x‖ ≤ SchwartzMap.seminorm ℝ 0 j (bump d) := by
  change ‖iteratedFDeriv ℝ j (fun y => bump d (y - site d n)) x‖ ≤ _
  rw [iteratedFDeriv_comp_sub]
  exact SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ (bump d) j _

def factor (d k j : ℕ) : ℝ :=
  2 ^ k * SchwartzMap.seminorm ℝ 0 j (bump d)

private theorem factor_nonneg (d k j : ℕ) : 0 ≤ factor d k j :=
  mul_nonneg (by positivity) (apply_nonneg _ _)

private theorem mass_nonneg (c : rapidSpace) (k : ℕ) : 0 ≤ rapidMass k c.val :=
  (norm_nonneg _).trans_eq (norm_rapidLevel c k)

private theorem interpolate_bound (c : rapidSpace) (k j : ℕ) (x : V d) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ j (interpolate d c) x‖ ≤
      factor d k j * rapidMass k c.val := by
  by_cases h : ∃ n, dist x (site d n) < 1/3
  · obtain ⟨n, hn⟩ := h
    have hx : ‖x‖ ≤ 2 * (1 + (n : ℝ)) := by
      have ht := dist_triangle x (site d n) 0
      rw [dist_zero_right, dist_zero_right, norm_site] at ht
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hs : Summable (fun m => rapidWeight k m * ‖c.val m‖) := c.property k
    have hc : rapidWeight k n * ‖c.val n‖ ≤ rapidMass k c.val :=
      hs.le_tsum n (fun _ _ => by unfold rapidWeight; positivity)
    rw [((nearby c hn).iteratedFDeriv ℝ j).self_of_nhds,
      iteratedFDeriv_const_smul_apply' ((translate d n).smooth _).contDiffAt, norm_smul]
    calc
      _ ≤ (2 * (1 + (n : ℝ))) ^ k *
          (‖c.val n‖ * SchwartzMap.seminorm ℝ 0 j (bump d)) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx _)
          (mul_le_mul_of_nonneg_left (translate_bound d n j x) (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      _ = factor d k j * (rapidWeight k n * ‖c.val n‖) := by
        unfold factor rapidWeight
        rw [mul_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (factor_nonneg _ _ _)
  · rw [((away c h).iteratedFDeriv ℝ j).self_of_nhds, iteratedFDeriv_zero,
      Pi.zero_apply, norm_zero, mul_zero]
    exact mul_nonneg (factor_nonneg _ _ _) (mass_nonneg _ _)

def sectionLinear (d : ℕ) [NeZero d] : rapidSpace →ₗ[ℝ] Scalar d where
  toFun c := ⟨interpolate d c, interpolate_smooth d c,
    fun k j => ⟨_, interpolate_bound c k j⟩⟩
  map_add' c u := by
    apply SchwartzMap.ext
    intro x
    change interpolate d (c+u) x = interpolate d c x + interpolate d u x
    unfold interpolate
    split
    · rename_i h
      exact add_smul (c.val h.choose) (u.val h.choose) _
    · exact (add_zero _).symm
  map_smul' t c := by
    apply SchwartzMap.ext
    intro x
    change interpolate d (t • c) x = t • interpolate d c x
    unfold interpolate
    split
    · rename_i h
      exact mul_smul t (c.val h.choose) _
    · rw [smul_zero]

theorem section_bound (d : ℕ) [NeZero d] (c : rapidSpace) (k j : ℕ) :
    SchwartzMap.seminorm ℝ k j (sectionLinear d c) ≤
      factor d k j * rapidMass k c.val :=
  SchwartzMap.seminorm_le_bound ℝ k j _
    (mul_nonneg (factor_nonneg _ _ _) (mass_nonneg _ _)) (interpolate_bound c k j)

/-- Every Schwartz seminorm of the interpolant is controlled by one rapid level. -/
def sectionMap (d : ℕ) [NeZero d] :
    letI : TopologicalSpace rapidSpace := rapidTopology
    rapidSpace →L[ℝ] Scalar d := by
  letI : TopologicalSpace rapidSpace := rapidTopology
  refine { sectionLinear d with cont := ?_ }
  apply continuous_iff_continuousAt.mpr
  intro c
  apply ((schwartz_withSeminorms ℝ (V d) ℝ).tendsto_nhds (sectionLinear d)
    (sectionLinear d c)).mpr
  rintro ⟨k, j⟩ ε hε
  have ht := (tendsto_rapid (𝓝 c) id c).mp tendsto_id k
  have hu := ht.const_mul (factor d k j)
  simp only [mul_zero, id_eq] at hu
  filter_upwards [hu.eventually (gt_mem_nhds hε)] with u h
  change SchwartzMap.seminorm ℝ k j (sectionLinear d u - sectionLinear d c) < ε
  rw [← map_sub]
  exact lt_of_le_of_lt (section_bound d (u-c) k j) h

theorem sample_section (d : ℕ) [NeZero d] (c : rapidSpace) :
    sample d (sectionMap d c) = c := by
  apply Subtype.ext
  funext n
  exact interpolate_site d c n

/-- A continuous linear retraction, with both maps in their original topologies. -/
theorem rapid_retract (d : ℕ) [NeZero d] :
    letI : TopologicalSpace rapidSpace := rapidTopology
    ∃ r : Scalar d →L[ℝ] rapidSpace, ∃ s : rapidSpace →L[ℝ] Scalar d,
      Function.LeftInverse r s :=
  ⟨sample d, sectionMap d, sample_section d⟩

end EmporerAllDimensions.SchwartzSampling
end
