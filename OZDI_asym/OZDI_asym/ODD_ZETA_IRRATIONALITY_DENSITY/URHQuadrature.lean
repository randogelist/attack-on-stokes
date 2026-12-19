import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWindow
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHScale
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSquares
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHCorrelation

/-!
# One signed correlation per square interval

The sampled quantity contains no diagonal terms and no square-root
weight. It approximates the whole block of relative energy up to a
harmonic error, for any choice of one anchor in each interval.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

variable {c : ℕ → ℂ}

private theorem SmoothMoments.scaled (h : SmoothMoments c) {j k a : ℕ}
    (hk : InWindow j k) (ha : InWindow j a) :
    |((2:ℝ)*j+1) * relativeTerm c k - 2 * (ratio c a)^2| ≤ 3074 / ((j:ℝ)+1) := by
  let w := ((2:ℝ)*j+1) / Real.sqrt ((k:ℝ)+1)
  have he : ((2:ℝ)*j+1) * relativeTerm c k - 2 * (ratio c a)^2 =
      (w - 2) * (ratio c k)^2 + 2 * ((ratio c k)^2 - (ratio c a)^2) := by
    unfold w relativeTerm
    ring
  have hr := h.ratio_bounds k
  have h₁ : |(w-2) * (ratio c k)^2| ≤ 2 / ((j:ℝ)+1) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (ratio c k))]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hr.1 hr.2)).trans
      (window_scale j k hk.1 hk.2)
  have h₂ : |2 * ((ratio c k)^2 - (ratio c a)^2)| ≤ 2 * (1536 / ((j:ℝ)+1)) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (h.in_window hk ha) zero_le_two
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

def blockEnergy (c : ℕ → ℂ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (2*j+1), relativeTerm c (j^2+i)

theorem SmoothMoments.block (h : SmoothMoments c) {j a : ℕ} (ha : InWindow j a) :
    |blockEnergy c j - 2 * (ratio c a)^2| ≤ 3074 / ((j:ℝ)+1) := by
  let m := (2:ℝ)*j+1
  have hm : 0 < m := by unfold m; positivity
  apply (mul_le_mul_iff_right₀ hm).mp
  rw [show m * |blockEnergy c j - 2 * (ratio c a)^2| =
    |m * (blockEnergy c j - 2 * (ratio c a)^2)| by rw [abs_mul, abs_of_pos hm],
    mul_sub, blockEnergy, Finset.mul_sum]
  have hc (z : ℝ) : (∑ _i ∈ Finset.range (2*j+1), z) = m * z := by
    simp [m]
  rw [← hc (2 * _), ← hc (3074 / _), ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  have hi' := Finset.mem_range.mp hi
  exact h.scaled ⟨Nat.le_add_right _ _, by nlinarith⟩ ha

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- A signed sum of ordered distinct pairs, with no residual k-weight. -/
def pairScore (a : ℕ) : ℝ := ∑' p, distinctPair (weightedTwist χ a) p

theorem pairScore_eq (a : ℕ) :
    pairScore χ a = (ratio (delta (samples χ.LFunction)) a)^2 -
      ∑' n, ‖weightedTwist χ a n‖^2 := by
  have h : HasSum (weightedTwist χ a) (delta (samples χ.LFunction) a / (major a : ℂ)) :=
    twisted_average χ a
  rw [pairScore, (distinctPair_sum h).tsum_eq, norm_div, Complex.norm_of_nonneg (major_pos a).le]
  rfl

theorem block_pairScore {j a : ℕ} (ha : InWindow j a) :
    |blockEnergy (delta (samples χ.LFunction)) j - 2 * pairScore χ a| ≤
      3240 / ((j:ℝ)+1) := by
  let d := ∑' n, ‖weightedTwist χ a n‖^2
  have hd : 0 ≤ d := tsum_nonneg fun _ => sq_nonneg _
  let s := Real.sqrt ((a:ℝ)+1)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hd' : d ≤ 72 / ((j:ℝ)+1) := by
    have hu : d / s ≤ 36 / s^2 := by
      unfold s
      rw [Real.sq_sqrt (by positivity)]
      exact selfTerm_bound χ a
    have hu' : d ≤ 36 / s := by
      rw [pow_two, ← div_div] at hu
      exact (div_le_div_iff_of_pos_right hs).mp hu
    refine hu'.trans ?_
    rw [div_le_div_iff₀ hs (by positivity)]
    have hh : ((j:ℝ)+1)/2 ≤ s := window_sqrt j a ha.1
    linarith only [hh]
  rw [pairScore_eq, mul_sub, show ∀ x y z : ℝ, x - (y - z) = (x - y) + z by intros; ring]
  have hb := (smooth_dirichlet χ).block ha
  have hd₂ : |2*d| ≤ 2*(72 / ((j:ℝ)+1)) := by
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*d)]
    exact mul_le_mul_of_nonneg_left hd' zero_le_two
  refine (abs_add_le _ _).trans ((add_le_add hb hd₂).trans ?_)
  rw [← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem sum_blocks (c : ℕ → ℂ) (N : ℕ) :
    (∑ j ∈ Finset.range N, blockEnergy c j) =
      ∑ k ∈ Finset.range (N^2), relativeTerm c k :=
  (square_blocks (relativeTerm c) N).symm

#print axioms SmoothMoments.block
#print axioms pairScore_eq
#print axioms block_pairScore
#print axioms sum_blocks

end Secondgen.Admission.OddURH

end
