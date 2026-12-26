import Spine.HeadTrace
import Spine.MixedCosine

/-! A sharper upper bound close to the right endpoint, using the
mixed first and third cosine moment. -/

namespace SteklovOdd

private theorem edge_quadratic {p c m k : ℝ} (hp : 0 < p) (hd : 1 - c ≤ 1 / 50)
    (hm : 0 ≤ m) (hu : m ≤ 3 * (1 - c) * p) (hk : k ≤ p) (a b : ℝ) :
    c * p * (4 / 5 * a) ^ 2 + 2 * m * (4 / 5 * a) * (2 / 5 * b) +
      k * (2 / 5 * b) ^ 2 ≤
      (4 / 5 - 77 / 100 * (1 - c)) * (p * (4 / 5 * a ^ 2 + 6 / 5 * b ^ 2)) := by
  have hr : 0 ≤ 4 / 5 - 9831 / 250 * (1 - c) := by linarith only [hd]
  have hrem := mul_nonneg (mul_nonneg hp.le hr) (sq_nonneg b)
  have hthird := mul_le_mul_of_nonneg_right hk (sq_nonneg b)
  -- Complete the square with the actual mixed moment. Its unused
  -- allowance contributes only diagonal squares, for either sign of a*b.
  have hmix := mul_nonneg hm (sq_nonneg (a - 40 * b))
  have hdiag := mul_nonneg (sub_nonneg.mpr hu)
    (add_nonneg (sq_nonneg a) (sq_nonneg (40 * b)))
  linarith only [hrem, hthird, hmix, hdiag]

theorem oddCosRecip_edge_upper {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hd : 1 - cosineFraction t ≤ 1 / 50) :
    oddCosRecip t ≤ 1 - 77 / 100 * (1 - cosineFraction t) := by
  have hL : 0 < 4 / 5 - 77 / 100 * (1 - cosineFraction t) := by linarith only [hd]
  rw [show 1 - 77 / 100 * (1 - cosineFraction t) =
    1 / 5 + (4 / 5 - 77 / 100 * (1 - cosineFraction t)) by ring]
  apply oddCosRecip_of_head_bound ht hL
  intro a b
  rw [pairMass_alt, ← first_scaled]
  obtain ⟨hm, hu⟩ := mixedCosine_bounds ht
  exact edge_quadratic Real.pi_pos hd hm hu (third_mass_le_pi ht) a b

end SteklovOdd
