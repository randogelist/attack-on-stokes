import CX_01_OZDI.Spine.S02a_Summability

noncomputable section
namespace CX01OZDI

-- R18: quantitative bound for terms with strictly larger first index.
-- The normalization divides by log(x)^m0, which is at least one.
theorem separation_higher_index_bound (x : ℝ) (d m m0 : ℕ)
    (hx : 1 ≤ x) (hl : 1 ≤ Real.log x) (hd : 1 ≤ d) :
    Real.log x ^ m / (x ^ (2*d) * Real.log x ^ m0) ≤
      (m.factorial : ℝ) / x := by
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < Real.log x := by linarith
  have hlog := log_power_le_factorial_mul x m hx
  have hpow : 1 ≤ x ^ (2*(d-1)) := one_le_pow₀ hx
  have hlogpow : 1 ≤ Real.log x ^ m0 := one_le_pow₀ hl
  have he : 2*d = 2 + 2*(d-1) := by omega
  have hden : x^2 ≤ x^(2*d) * Real.log x ^ m0 := by
    rw [he, pow_add]
    calc
      x^2 = x^2 * 1 := by ring
      _ ≤ x^2 * (x^(2*(d-1)) * Real.log x ^ m0) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg x)
        calc
          1 = 1 * 1 := by ring
          _ ≤ x^(2*(d-1)) * Real.log x ^ m0 :=
            mul_le_mul hpow hlogpow (by norm_num) (by positivity)
      _ = _ := by ring
  calc
    Real.log x ^ m / (x^(2*d) * Real.log x ^ m0) ≤
        ((m.factorial : ℝ)*x) / (x^(2*d) * Real.log x ^ m0) :=
      div_le_div_of_nonneg_right hlog (by positivity)
    _ ≤ ((m.factorial : ℝ)*x) / x^2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = _ := by field_simp [ne_of_gt hx0]

-- R19: lower logarithmic degree needs only one inverse log factor.
theorem separation_lower_degree_bound (t : ℝ) (m m0 : ℕ)
    (ht : 1 ≤ t) (hm : m < m0) :
    t ^ m / t ^ m0 ≤ 1 / t := by
  have ht0 : 0 < t := by linarith
  have he : m0 = m + 1 + (m0 - m - 1) := by omega
  have hp : 1 ≤ t ^ (m0 - m - 1) := one_le_pow₀ ht
  have hden : t ^ m * t ≤ t ^ m0 := by
    rw [show t ^ m0 = (t ^ m * t) * t ^ (m0 - m - 1) by
      calc
        t ^ m0 = t ^ (m + 1 + (m0 - m - 1)) := congrArg (fun j : ℕ => t ^ j) he
        _ = _ := by rw [pow_add, pow_add, pow_one]]
    calc
      t ^ m * t = (t ^ m * t) * 1 := by ring
      _ ≤ (t ^ m * t) * t ^ (m0 - m - 1) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
  apply (div_le_div_iff₀ (pow_pos ht0 _) ht0).2
  simpa using hden

-- A finite family of small terms is controlled by its total mass.
theorem finite_tail_bound {ι : Type*} (s : Finset ι)
    (f : ι → ℂ) (w : ι → ℝ) (ε : ℝ)
    (h : ∀ i ∈ s, ‖f i‖ ≤ ε * w i) :
    ‖∑ i ∈ s, f i‖ ≤ ε * ∑ i ∈ s, w i := by
  calc
    ‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖f i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, ε * w i := Finset.sum_le_sum h
    _ = _ := by rw [Finset.mul_sum]

-- Remaining: support containment, leading-index selection, normalized
-- term identities and selection of n with both inverse bounds small.
end CX01OZDI

namespace CX01OZDI

-- R20: choose the smallest first coordinate and, within that fiber,
-- the largest second coordinate among the nonzero coefficients.
theorem leading_index_exists (s : Finset Index) (c : Index → ℂ)
    (h : ∃ i ∈ s, c i ≠ 0) :
    ∃ a ∈ s, c a ≠ 0 ∧
      ∀ i ∈ s, c i ≠ 0 → i ≠ a →
        a.1 < i.1 ∨ (i.1 = a.1 ∧ i.2 < a.2) := by
  classical
  let t := s.filter (fun i => c i ≠ 0)
  obtain ⟨i, hi, hci⟩ := h
  have ht : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩
  let k := (t.image Prod.fst).min' (ht.image Prod.fst)
  have hk : k ∈ t.image Prod.fst := Finset.min'_mem _ _
  obtain ⟨j, hj, hjk⟩ := Finset.mem_image.mp hk
  let u := t.filter (fun i => i.1 = k)
  have hu : u.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, hjk⟩⟩
  let m := (u.image Prod.snd).max' (hu.image Prod.snd)
  have hm : m ∈ u.image Prod.snd := Finset.max'_mem _ _
  obtain ⟨a, ha, ham⟩ := Finset.mem_image.mp hm
  obtain ⟨hat, hak⟩ := Finset.mem_filter.mp ha
  obtain ⟨has, hac⟩ := Finset.mem_filter.mp hat
  refine ⟨a, has, hac, ?_⟩
  intro l hls hlc hne
  have hlt : l ∈ t := Finset.mem_filter.mpr ⟨hls, hlc⟩
  have hkl : k ≤ l.1 := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨l, hlt, rfl⟩)
  by_cases he : l.1 = k
  · right
    refine ⟨he.trans hak.symm, ?_⟩
    have hlu : l ∈ u := Finset.mem_filter.mpr ⟨hlt, he⟩
    have hml : l.2 ≤ m := Finset.le_max' _ _ (Finset.mem_image.mpr ⟨l, hlu, rfl⟩)
    have hne2 : l.2 ≠ a.2 := by
      intro h2
      exact hne (Prod.ext (he.trans hak.symm) h2)
    omega
  · left
    omega

-- R20: support adapter, using the Mathlib pderiv/vars interface.
-- Exact lemma name and argument order require remote checking.
theorem gradient_mem_vars (p : Poly) (i : Index)
    (h : gradient p i ≠ 0) : i ∈ p.vars := by
  classical
  by_contra hn
  apply h
  unfold gradient
  rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hn, map_zero]

end CX01OZDI

namespace CX01OZDI

-- R21: normalize the magnitude of an individual summand. Keeping the
-- exponent difference explicit avoids natural subtraction in field algebra.
theorem normalized_term_norm (c : ℂ) (x t : ℝ) (k0 d m m0 : ℕ)
    (hx : 0 < x) (ht : 0 < t) :
    ‖((x^(2*k0+3) / t^m0 : ℝ) : ℂ) *
      (c * (((-t)^m : ℝ) : ℂ) /
        (x : ℂ)^(2*(k0+d)+3))‖ =
      ‖c‖ * (t^m / (x^(2*d) * t^m0)) := by
  have he : 2*(k0+d)+3 = (2*k0+3)+2*d := by omega
  rw [he, pow_add]
  simp only [norm_mul, norm_div, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_neg, abs_of_pos hx, abs_of_pos ht,
    abs_of_pos (div_pos (pow_pos hx _) (pow_pos ht _))]
  field_simp [ne_of_gt hx, ne_of_gt ht]
  <;> ring

-- Leading summand retains its phase, not merely its norm.
theorem normalized_leading_term (c : ℂ) (x t : ℝ) (k m : ℕ)
    (hx : 0 < x) (ht : 0 < t) :
    ((x^(2*k+3) / t^m : ℝ) : ℂ) *
      (c * (((-t)^m : ℝ) : ℂ) / (x : ℂ)^(2*k+3)) =
      (-1 : ℂ)^m * c := by
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hx
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ht
  push_cast
  rw [show -(t : ℂ) = (-1 : ℂ) * (t : ℂ) by ring, mul_pow]
  field_simp [hxC, htC]
  <;> ring

end CX01OZDI

namespace CX01OZDI

-- R22: explicit Archimedean witness; no asymptotic filter required.
theorem separation_small_tail (A M : ℝ) (hA : 0 < A) (hM : 0 ≤ M) :
    ∃ n : ℕ, 1 ≤ Real.log ((n : ℝ) + 1) ∧
      M * (1 / Real.log ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1)) < A := by
  let T : ℝ := 1 + 4*M/A
  have hT : 1 ≤ T := by
    dsimp [T]
    have hh : 0 ≤ 4*M/A := by positivity
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp T)
  let x : ℝ := (n : ℝ) + 1
  have hx : Real.exp T < x := by dsimp [x]; linarith
  have hx0 : 0 < x := lt_trans (Real.exp_pos _) hx
  have hl : T < Real.log x := by
    rw [← Real.log_exp T]
    exact Real.strictMonoOn_log (Real.exp_pos _) hx0 hx
  have hl0 : 0 < Real.log x := by linarith
  have hlx : Real.log x ≤ x := by
    have := Real.log_le_sub_one_of_pos hx0
    linarith
  have hi : 1 / x ≤ 1 / Real.log x :=
    div_le_div_of_nonneg_left (by norm_num) hl0 hlx
  have hmul : 2*M < A * Real.log x := by
    have hh := (div_lt_iff₀ hA).mp (show 4*M/A < Real.log x by
      dsimp [T] at hl; linarith)
    nlinarith
  refine ⟨n, by change 1 ≤ Real.log x; linarith, ?_⟩
  change M * (1 / Real.log x + 1 / x) < A
  calc
    M * (1 / Real.log x + 1 / x) ≤ M * (1 / Real.log x + 1 / Real.log x) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hi _) hM
    _ = (2*M) / Real.log x := by ring
    _ < A := (div_lt_iff₀ hl0).2 hmul

-- A strict error bound excludes a zero normalized coefficient.
theorem normalized_witness (w b a : ℂ) (h : ‖w*b-a‖ < ‖a‖) : b ≠ 0 := by
  intro hb
  simp [hb] at h

end CX01OZDI

namespace CX01OZDI
open scoped BigOperators

-- R23: assemble the finite tail using the full vars set and erase the leader.
set_option maxHeartbeats 2000000 in
theorem separation_derived : SeparationBridge := by
  classical
  intro p h
  obtain ⟨i, hi⟩ := h
  obtain ⟨a, ha, hca, hlead⟩ := leading_index_exists p.vars (gradient p)
    ⟨i, gradient_mem_vars p i hi, hi⟩
  let M := coefficientMass p
  have hM : 0 ≤ M := by
    unfold M coefficientMass
    exact Finset.sum_nonneg (fun j hj => by positivity)
  obtain ⟨n, hl, hsmall⟩ := separation_small_tail ‖gradient p a‖ M
    (norm_pos_iff.mpr hca) hM
  let x : ℝ := (n : ℝ) + 1
  let t := Real.log x
  have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hx0 : 0 < x := by linarith
  have ht : 1 ≤ t := hl
  have ht0 : 0 < t := by linarith
  let w : ℂ := ((x^(2*a.1+3) / t^a.2 : ℝ) : ℂ)
  let f : Index → ℂ := fun j => w * (gradient p j * (((-t)^j.2 : ℝ) : ℂ) / (x : ℂ)^(2*j.1+3))
  let A : ℂ := (-1 : ℂ)^a.2 * gradient p a
  let ε : ℝ := 1/t + 1/x
  let mass : Index → ℝ := fun j => ‖gradient p j‖ * (j.2.factorial : ℝ)
  have he : 0 ≤ ε := by dsimp [ε]; positivity
  have hfa : f a = A := normalized_leading_term _ _ _ _ _ hx0 ht0
  have hbound : ∀ j ∈ p.vars.erase a, ‖f j‖ ≤ ε * mass j := by
    intro j hj
    obtain ⟨hne, hjv⟩ := Finset.mem_erase.mp hj
    by_cases hz : gradient p j = 0
    · simp [f, mass, hz]
    have hfac : 1 ≤ (j.2.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j.2
    rcases hlead j hjv hz hne with hk | ⟨hk, hm⟩
    · let d := j.1 - a.1
      have hd : 1 ≤ d := by dsimp [d]; omega
      have hjk : j.1 = a.1 + d := by dsimp [d]; omega
      have hnorm : ‖f j‖ = ‖gradient p j‖ * (t^j.2 / (x^(2*d)*t^a.2)) := by
        unfold f w
        rw [hjk]
        exact normalized_term_norm _ _ _ _ _ _ _ hx0 ht0
      rw [hnorm]
      calc
        _ ≤ ‖gradient p j‖ * ((j.2.factorial : ℝ)/x) :=
          mul_le_mul_of_nonneg_left (separation_higher_index_bound x d j.2 a.2 hx hl hd) (norm_nonneg _)
        _ = (1/x) * mass j := by unfold mass; ring
        _ ≤ ε * mass j := mul_le_mul_of_nonneg_right (by dsimp [ε]; linarith [show 0 ≤ 1/t by positivity]) (by unfold mass; positivity)
    · have hnorm : ‖f j‖ = ‖gradient p j‖ * (t^j.2 / t^a.2) := by
        unfold f w
        rw [hk]
        simpa using normalized_term_norm (gradient p j) x t a.1 0 j.2 a.2 hx0 ht0
      rw [hnorm]
      calc
        _ ≤ ‖gradient p j‖ * (1/t) := mul_le_mul_of_nonneg_left (separation_lower_degree_bound t j.2 a.2 ht hm) (norm_nonneg _)
        _ ≤ (1/t) * mass j := by
          unfold mass
          have hh := mul_le_mul_of_nonneg_left hfac (norm_nonneg (gradient p j))
          rw [mul_one] at hh
          simpa [mul_comm] using mul_le_mul_of_nonneg_left hh (show 0 ≤ 1/t by positivity)
        _ ≤ ε * mass j := mul_le_mul_of_nonneg_right (by dsimp [ε]; linarith [show 0 ≤ 1/x by positivity]) (by unfold mass; positivity)
  have hsum : w * coefficient p n = ∑ j ∈ p.vars, f j := by
    unfold coefficient f
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp [x, t]
  have hsplit : w * coefficient p n - A = ∑ j ∈ p.vars.erase a, f j := by
    rw [hsum, ← hfa]
    have hh := Finset.sum_erase_add p.vars f ha
    exact sub_eq_of_eq_add (by simpa [add_comm] using hh.symm)
  have hmass : ∑ j ∈ p.vars.erase a, mass j ≤ M := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun j hj hn => by unfold mass; positivity)
  have hnormA : ‖A‖ = ‖gradient p a‖ := by simp [A, norm_mul, norm_pow]
  refine ⟨n, normalized_witness w _ A ?_⟩
  rw [hsplit, hnormA]
  calc
    _ ≤ ε * ∑ j ∈ p.vars.erase a, mass j := finite_tail_bound _ _ _ _ hbound
    _ ≤ ε * M := mul_le_mul_of_nonneg_left hmass he
    _ < ‖gradient p a‖ := by simpa [ε, t, x, mul_comm] using hsmall

end CX01OZDI
