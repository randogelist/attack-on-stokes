import AttackOnTPC.RHTPC.Spine.EulerLower

/-!
# Comparing finite odd and reciprocal zeta products

The gap between the odd factor and its lower bound is exactly
(1 - p^(-s))/(p-1)^2. The prime 2 is separated before multiplying
the local inequalities.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnTPC.RHTPC

def oddProd (K : ℕ) (s : ℝ) : ℝ :=
  ∏ p ∈ (Finset.Icc 3 K).filter Nat.Prime, (1 - (p : ℝ)^(-s) / ((p : ℝ) - 1))

def zetaInvProd (K : ℕ) (s : ℝ) : ℝ :=
  ∏ p ∈ (Finset.Icc 2 K).filter Nat.Prime, (1 - (p : ℝ)^(-(1+s)))

private theorem odd_local_bounds {x s : ℝ} (hx : 3 ≤ x) (hs : 0 < s) :
    0 ≤ 1 - x^(-(1+s)) ∧ 0 ≤ 1 - 1 / (x-1)^2 ∧
    (1 - 1 / (x-1)^2) * (1 - x^(-(1+s))) ≤ 1 - x^(-s)/(x-1) ∧
    1 - x^(-s)/(x-1) ≤ 1 - x^(-(1+s)) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hdiff : 0 < x-1 := by linarith
  have hsq : 1 ≤ (x-1)^2 := one_le_pow₀ (by linarith)
  have hz : x^(-(1+s)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have hu : x^(-s) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  refine ⟨sub_nonneg.mpr hz, sub_nonneg.mpr (div_le_self zero_le_one hsq), ?_, ?_⟩
  · have he : 1 - x^(-s)/(x-1) =
        (1 - 1 / (x-1)^2) * (1 - x^(-(1+s))) + (1 - x^(-s))/(x-1)^2 := by
      rw [show -(1+s) = -s - 1 by ring, Real.rpow_sub hx0, Real.rpow_one]
      field_simp <;> ring
    rw [he]
    exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hu) (sq_nonneg _))
  · rw [show -(1+s) = -s - 1 by ring, Real.rpow_sub hx0, Real.rpow_one]
    exact sub_le_sub_left (div_le_div_of_nonneg_left (Real.rpow_nonneg hx0.le _)
      hdiff (by linarith : x-1 ≤ x)) 1

/-- Uniform in the cutoff and in the positive real shift. -/
theorem oddProd_bounds {K : ℕ} (hK : 6 ≤ K) {s : ℝ} (hs : 0 < s) :
    (75/128 : ℝ) * zetaInvProd K s ≤ (1-(2:ℝ)^(-(1+s))) * oddProd K s ∧
      (1-(2:ℝ)^(-(1+s))) * oddProd K s ≤ zetaInvProd K s := by
  let P := (Finset.Icc 3 K).filter Nat.Prime
  let T (p : ℕ) := 1 - 1 / ((p : ℝ) - 1)^2
  let Z (p : ℕ) := 1 - (p : ℝ)^(-(1+s))
  let U (p : ℕ) := 1 - (p : ℝ)^(-s) / ((p : ℝ) - 1)
  have hsplit : (Finset.Icc 2 K).filter Nat.Prime = insert 2 P := by
    ext p
    simp only [P, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨⟨hp, hpk⟩, hpr⟩
      rcases eq_or_ne p 2 with he | he
      · exact Or.inl he
      · exact Or.inr ⟨⟨by omega, hpk⟩, hpr⟩
    · rintro (rfl | ⟨⟨hp, hpk⟩, hpr⟩)
      · exact ⟨⟨le_rfl, by omega⟩, Nat.prime_two⟩
      · exact ⟨⟨by omega, hpk⟩, hpr⟩
  have htwo : 2 ∉ P := by simp [P]
  have hZ : zetaInvProd K s = (1 - (2 : ℝ)^(-(1+s))) * ∏ p ∈ P, Z p := by
    unfold zetaInvProd
    rw [hsplit, Finset.prod_insert htwo, Nat.cast_two]
  have hlocal (p : ℕ) (hp : p ∈ P) :
      0 ≤ Z p ∧ 0 ≤ T p ∧ T p * Z p ≤ U p ∧ U p ≤ Z p := by
    have h3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    exact odd_local_bounds (by exact_mod_cast h3 : (3 : ℝ) ≤ p) hs
  have hT := twinFactor_lower K hK
  change (75/64 : ℝ) ≤ 2 * ∏ p ∈ P, T p at hT
  have hmin : (75/128 : ℝ) ≤ ∏ p ∈ P, T p := by linarith only [hT]
  have hlo : (75/128 : ℝ) * (∏ p ∈ P, Z p) ≤ oddProd K s := by
    refine (mul_le_mul_of_nonneg_right hmin
      (Finset.prod_nonneg (fun p hp => (hlocal p hp).1))).trans ?_
    rw [← Finset.prod_mul_distrib]
    change (∏ p ∈ P, T p * Z p) ≤ ∏ p ∈ P, U p
    refine Finset.prod_le_prod ?_ (fun p hp => (hlocal p hp).2.2.1)
    exact fun p hp => mul_nonneg (hlocal p hp).2.1 (hlocal p hp).1
  have hhi : oddProd K s ≤ ∏ p ∈ P, Z p := by
    change (∏ p ∈ P, U p) ≤ ∏ p ∈ P, Z p
    refine Finset.prod_le_prod ?_ (fun p hp => (hlocal p hp).2.2.2)
    intro p hp
    obtain ⟨hz, ht, hu, _⟩ := hlocal p hp
    exact (mul_nonneg ht hz).trans hu
  have h2 : 0 ≤ 1 - (2 : ℝ)^(-(1+s)) :=
    sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
  rw [hZ]
  constructor
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hlo h2
  · exact mul_le_mul_of_nonneg_left hhi h2

end AttackOnTPC.RHTPC

#print axioms AttackOnTPC.RHTPC.oddProd_bounds
