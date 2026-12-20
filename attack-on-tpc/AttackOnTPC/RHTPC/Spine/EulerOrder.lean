import AttackOnTPC.RHTPC.Spine.EulerCompare

/-!
# Order of the finite Euler product ratio

For every odd prime p the difference between the two cross products is
(p^(-s) - p^(-t))/(p*(p-1)). Keeping the comparison in this form avoids
division by the finite reciprocal zeta products.
-/
set_option autoImplicit false
noncomputable section

namespace AttackOnTPC.RHTPC

private theorem odd_local_order {x s t : ℝ} (hx : 3 ≤ x) (hs : 0 < s) (hst : s ≤ t) :
    0 ≤ (1 - x^(-s)/(x-1)) * (1 - x^(-(1+t))) ∧
    (1 - x^(-s)/(x-1)) * (1 - x^(-(1+t))) ≤
      (1 - x^(-t)/(x-1)) * (1 - x^(-(1+s))) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hd : 0 < x-1 := by linarith
  constructor
  · have hu : x^(-s) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    have hv : x^(-(1+t)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    have hdiv : x^(-s)/(x-1) ≤ 1 :=
      (div_le_self (Real.rpow_nonneg hx0.le (-s)) (by linarith : 1 ≤ x-1)).trans hu
    exact mul_nonneg (sub_nonneg.mpr hdiv) (sub_nonneg.mpr hv)
  · have he (r : ℝ) : x^(-(1+r)) = x^(-r)/x := by
      rw [show -(1+r) = -r - 1 by ring, Real.rpow_sub hx0, Real.rpow_one]
    have hdiff :
        (1 - x^(-t)/(x-1)) * (1 - x^(-(1+s))) -
        (1 - x^(-s)/(x-1)) * (1 - x^(-(1+t))) =
        (x^(-s) - x^(-t)) / (x * (x-1)) := by
      rw [he s, he t]
      field_simp <;> ring
    apply sub_nonneg.mp
    rw [hdiff]
    exact div_nonneg
      (sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg hst)))
      (mul_nonneg hx0.le hd.le)

theorem oddProd_order {K : ℕ} (hK : 6 ≤ K) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    ((1 - (2 : ℝ)^(-(1+s))) * oddProd K s) * zetaInvProd K t ≤
      ((1 - (2 : ℝ)^(-(1+t))) * oddProd K t) * zetaInvProd K s := by
  let P := (Finset.Icc 3 K).filter Nat.Prime
  let Z (r : ℝ) (p : ℕ) := 1 - (p : ℝ)^(-(1+r))
  let U (r : ℝ) (p : ℕ) := 1 - (p : ℝ)^(-r) / ((p : ℝ)-1)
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
  have hZ (r : ℝ) : zetaInvProd K r =
      (1 - (2 : ℝ)^(-(1+r))) * ∏ p ∈ P, Z r p := by
    unfold zetaInvProd
    rw [hsplit, Finset.prod_insert htwo, Nat.cast_two]
  have hlocal (p : ℕ) (hp : p ∈ P) :
      0 ≤ U s p * Z t p ∧ U s p * Z t p ≤ U t p * Z s p := by
    have h3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    exact odd_local_order (by exact_mod_cast h3 : (3 : ℝ) ≤ p) hs hst
  have hprod : oddProd K s * (∏ p ∈ P, Z t p) ≤
      oddProd K t * (∏ p ∈ P, Z s p) := by
    change (∏ p ∈ P, U s p) * (∏ p ∈ P, Z t p) ≤
      (∏ p ∈ P, U t p) * (∏ p ∈ P, Z s p)
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun p hp => (hlocal p hp).1) (fun p hp => (hlocal p hp).2)
  have h2 (r : ℝ) (hr : 0 < r) : 0 ≤ 1 - (2 : ℝ)^(-(1+r)) :=
    sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
  let B₂ := (1 - (2 : ℝ)^(-(1+s))) * (1 - (2 : ℝ)^(-(1+t)))
  have hb : 0 ≤ B₂ := mul_nonneg (h2 s hs) (h2 t (hs.trans_le hst))
  rw [hZ s, hZ t]
  calc
    _ = B₂ * (oddProd K s * (∏ p ∈ P, Z t p)) := by unfold B₂; ring
    _ ≤ B₂ * (oddProd K t * (∏ p ∈ P, Z s p)) := mul_le_mul_of_nonneg_left hprod hb
    _ = _ := by unfold B₂; ring

end AttackOnTPC.RHTPC

#print axioms AttackOnTPC.RHTPC.oddProd_order
