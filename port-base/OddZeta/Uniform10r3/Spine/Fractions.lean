import OddZeta.Algebra.PartialFractions
import OddZeta.Uniform10r3.Spine.Hankel

/-! A rational coefficient expansion evaluated over the reals. -/
noncomputable section
namespace UniformOddZeta

theorem real_fractions {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℚ) (ha : Function.Injective a) (n : ℕ) (hn : 1 ≤ n)
    (N : Polynomial ℚ) (hN : N.natDegree + 1 < ∑ _i : ι, n) :
    ∃ B : ι → ℕ → ℚ, (∑ i, B i (n - 1)) = 0 ∧
      ∀ x : ℝ, (∀ i, x - (a i : ℝ) ≠ 0) →
      N.eval₂ (Rat.castHom ℝ) x / ∏ i, (x - (a i : ℝ)) ^ n =
        ∑ i, ∑ j ∈ Finset.range n, (B i j : ℝ) / (x - (a i : ℝ)) ^ (n - j) := by
  let Q : ι → PowerSeries ℚ := fun i =>
    ∏ j ∈ Finset.univ.erase i, (PowerSeries.C (a i - a j) + PowerSeries.X) ^ n
  have hQ : ∀ i, PowerSeries.constantCoeff (Q i) ≠ 0 := by
    intro i
    unfold Q
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    rw [map_pow, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero]
    exact pow_ne_zero _ (sub_ne_zero.mpr (ha.ne (Finset.mem_erase.mp hj).1.symm))
  let g : ι → PowerSeries ℚ := fun i =>
    ((Polynomial.taylor (a i) N : Polynomial ℚ) : PowerSeries ℚ) * (Q i)⁻¹
  have hg : ∀ i, g i * Q i =
      ((Polynomial.taylor (a i) N : Polynomial ℚ) : PowerSeries ℚ) := by
    intro i
    unfold g
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ (hQ i), mul_one]
  refine ⟨fun i j => PowerSeries.coeff j (g i), ?_, ?_⟩
  · exact OddZeta.sum_residues_eq_zero_of_expansions a ha (fun _ => n)
      (fun _ => hn) N hN g hg
  intro x hx
  let E := Polynomial.eval₂RingHom (Rat.castHom ℝ) x
  have ex : E Polynomial.X = x := by simp [E]
  have ec : ∀ y : ℚ, E (Polynomial.C y) = (y : ℝ) := fun y => by simp [E]
  have h := congrArg E (OddZeta.eq_sum_of_expansions a ha (fun _ => n)
    N (Nat.lt_of_succ_lt hN) g hg)
  simp only [map_sum, map_mul, map_prod, map_pow, map_sub, ex, ec] at h
  change E N / _ = _
  rw [h, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hne : ∏ j ∈ Finset.univ.erase i, (x - (a j : ℝ)) ^ n ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hx j)
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (x - (a j : ℝ)) ^ n)
    (Finset.mem_univ i), mul_div_mul_right _ _ hne, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [div_eq_div_iff (pow_ne_zero _ (hx i)) (pow_ne_zero _ (hx i)),
    mul_assoc, ← pow_add, Nat.add_sub_of_le (Finset.mem_range.mp hj).le]

theorem reverse_pole_sum (r q : ℕ) (hr : 1 ≤ r) (hq : r ≤ q)
    (B : ℕ → ℚ) (x : ℝ) :
    (∑ j ∈ Finset.range (q - r), (B j : ℝ) / x ^ (q - r - j)) =
      ∑ s ∈ Finset.Icc r (q - 1), (B (q - 1 - s) : ℝ) / x ^ (s - (r - 1)) := by
  refine Finset.sum_bij (fun j _ => q - 1 - j) ?_ ?_ ?_ ?_
  · intro j hj
    have := Finset.mem_range.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i hi j hj hij
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    omega
  · intro s hs
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hs
    exact ⟨q - 1 - s, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    have := Finset.mem_range.mp hj
    rw [show q - 1 - (q - 1 - j) = j by omega,
      show q - 1 - j - (r - 1) = q - r - j by omega]

end UniformOddZeta
