import OddZeta.Uniform10r3.Spine.Reflection
import OddZeta.Uniform10r3.Spine.Numerator
import OddZeta.Uniform10r3.Spine.Products
import OddZeta.Uniform10r3.Spine.Fractions

/-! Full partial-fraction input for the actual monomial moments. -/
noncomputable section
namespace UniformOddZeta

theorem clear_weight (r t e : ℕ) (hr : Odd r) (h3 : 3 ≤ r) (x : ℝ)
    (hx : (M t : ℝ) < |x|) :
    weight r t x * (x ^ 2) ^ e =
      (numerator r t e).eval₂ (Rat.castHom ℝ) x / D (M t) x ^ (cutoff r - r) := by
  have ha : poleEnd t ≤ M t := by unfold poleEnd M; omega
  have hl : (poleEnd t : ℝ) ≤ M t := by exact_mod_cast ha
  have hd := D_ne (M t) x hx
  have hp := D_ne (poleEnd t) x (hl.trans_lt hx)
  have hqr : r ≤ cutoff r := by unfold cutoff; omega
  rw [numerator_eval]
  change weight r t x * (x ^ 2) ^ e =
    x ^ (2 * e + 1) * outer (poleEnd t) (M t) x ^ cutoff r / _
  unfold weight
  rw [div_mul_eq_mul_div, div_eq_div_iff (pow_ne_zero _ hp) (pow_ne_zero _ hd)]
  calc
    _ = x ^ (2 * e + 1) * (D (M t) x ^ r * D (M t) x ^ (cutoff r - r)) := by ring
    _ = _ := by
      rw [← pow_add, Nat.add_sub_of_le hqr, D_factor (poleEnd t) (M t) x ha, mul_pow]
      ring

theorem actual_fractions (r t e : ℕ) (hr : Odd r) (h3 : 3 ≤ r)
    (he : e ≤ 2 * halfDegree r t) : ProperFractions r t e := by
  let L := 2 * M t + 1
  let a : Fin L → ℚ := fun i => (M t : ℚ) - (i.val : ℚ)
  have ha : Function.Injective a := by
    intro i j h
    have hc : (i.val : ℚ) = j.val := sub_right_inj.mp h
    exact Fin.ext (by exact_mod_cast hc)
  let n := cutoff r - r
  have hq : r < cutoff r := by unfold cutoff; omega
  have hn : 1 ≤ n := by unfold n; omega
  have hdeg : (numerator r t e).natDegree + 1 < ∑ _i : Fin L, n := by
    simpa [L, n] using numerator_degree r t e hr h3 he
  obtain ⟨B, hB, hreal⟩ := real_fractions a ha n hn (numerator r t e) hdeg
  let b : ℕ → ℕ → ℚ := fun s p =>
    if h : p < L then B ⟨p,h⟩ (cutoff r - 1 - s) else 0
  have hb (s : ℕ) (i : Fin L) : b s i.val = B i (cutoff r - 1 - s) := by
    simp [b, i.isLt]
  refine ⟨b, ?_, ?_⟩
  · change ∑ p ∈ Finset.range L, b r p = 0
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [hb, show cutoff r - 1 - r = n - 1 by unfold n; omega]
    exact hB
  intro x hx
  have hx' (i : Fin L) : x - (a i : ℝ) = x - (M t : ℝ) + (i.val : ℝ) := by
    simp only [a, Rat.cast_sub, Rat.cast_natCast]
    ring
  have hd : D (M t) x = ∏ i : Fin L, (x - (a i : ℝ)) := by
    simp_rw [hx']
    rw [D_range]
    exact (Fin.prod_univ_eq_prod_range (fun j : ℕ => x - (M t : ℝ) + (j : ℝ)) L).symm
  have hne : ∀ i, x - (a i : ℝ) ≠ 0 := by
    have hn' := D_ne (M t) x hx
    rw [hd] at hn'
    exact fun i => Finset.prod_ne_zero_iff.mp hn' i (Finset.mem_univ _)
  rw [clear_weight r t e hr h3 x hx, hd, ← Finset.prod_pow, hreal x hne]
  unfold row fieldOfPoles
  conv_rhs => rw [Finset.sum_comm]
  change (∑ i : Fin L, ∑ j ∈ Finset.range n,
    (B i j : ℝ) / (x - (a i : ℝ)) ^ (n - j)) =
      ∑ p ∈ Finset.range L, ∑ s ∈ Finset.Icc r (cutoff r - 1),
        (b s p : ℝ) / (x - (M t : ℝ) + (p : ℝ)) ^ (s - (r - 1))
  conv_rhs => rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [hb, hx']
  exact reverse_pole_sum r (cutoff r) (by omega) hq.le (B i) _

theorem actual_form (r t e : ℕ) (hr : Odd r) (h3 : 3 ≤ r)
    (he : e ≤ 2 * halfDegree r t) : IsForm r (moment r t e) :=
  form_of_poles (poles_of_raw (raw_of_fractions hr h3 (actual_fractions r t e hr h3 he)))

end UniformOddZeta
