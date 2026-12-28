import Mathlib

/-! BX102. A roots-of-unity filter and a simultaneous exponential bound.
The rational function of the seed does not use a choice of root. The estimates
use an explicitly specified strictly dominant root. -/

noncomputable section
namespace HilbertXII.Dirichlet

open Filter
open scoped Topology BigOperators

/-- The residue-class sum in the numerator of (169). -/
def binomialPart (n k r : ℕ) (a : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (k + 1),
    if n ∣ j + r then (k.choose j : ℂ) * a ^ ((j + r) / n) else 0

/-- Division in ℂ gives the prescribed zero value at a zero denominator. -/
def binomialRatio (n k r : ℕ) (a : ℂ) : ℂ :=
  binomialPart n k r a / binomialPart n k 0 a

/-- The strict branch comparison needed for (172), separated from the
algebraic filter. The other roots are indexed by powers of ζ. -/
structure DominantRoot (n : ℕ) (a y ζ : ℂ) : Prop where
  pos : 0 < n
  power : y ^ n = a
  primitive : IsPrimitiveRoot ζ n
  base_ne : 1 + y ≠ 0
  dominant : ∀ i ∈ Finset.range n, i ≠ 0 → ‖1 + y * ζ ^ i‖ < ‖1 + y‖

variable {n : ℕ} {a y ζ : ℂ}

private theorem root_moment (hn : 0 < n) (hy : y ^ n = a)
    (hz : IsPrimitiveRoot ζ n) (m : ℕ) :
    (∑ i ∈ Finset.range n, (y * ζ ^ i) ^ m) =
      (n : ℂ) * (if n ∣ m then a ^ (m / n) else 0) := by
  have he : (∑ i ∈ Finset.range n, (y * ζ ^ i) ^ m) =
      y ^ m * ∑ i ∈ Finset.range n, (ζ ^ m) ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [mul_pow, ← pow_mul, Nat.mul_comm i m, pow_mul]
  rw [he]
  by_cases hm : n ∣ m
  · have hpow : y ^ m = a ^ (m / n) := by
      obtain ⟨j, rfl⟩ := hm
      rw [Nat.mul_div_cancel_left _ hn, pow_mul, hy]
    rw [if_pos hm, (hz.pow_eq_one_iff_dvd m).mpr hm, hpow]
    simp [mul_comm]
  · have hne : ζ ^ m ≠ 1 := mt (hz.pow_eq_one_iff_dvd m).mp hm
    rw [if_neg hm, geom_sum_eq hne, ← pow_mul, Nat.mul_comm m n, pow_mul,
      hz.pow_eq_one, one_pow, sub_self, zero_div, mul_zero, mul_zero]

private theorem weighted_binomial (z : ℂ) (k r : ℕ) :
    z ^ r * (1 + z) ^ k =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * z ^ (j + r) := by
  rw [add_comm 1 z, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [one_pow, pow_add]
  ring

/-- Exact, for every k,r. No dominant-root inequality enters this identity. -/
theorem binomial_filter (hn : 0 < n) (hy : y ^ n = a)
    (hz : IsPrimitiveRoot ζ n) (k r : ℕ) :
    (∑ i ∈ Finset.range n, (y * ζ ^ i) ^ r * (1 + y * ζ ^ i) ^ k) =
      (n : ℂ) * binomialPart n k r a := by
  simp_rw [weighted_binomial]
  unfold binomialPart
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [← Finset.mul_sum, root_moment hn hy hz]
  by_cases hj : n ∣ j + r
  · rw [if_pos hj, if_pos hj]
    ring
  · simp [hj]

private def orbitWeight (y ζ : ℂ) (i : ℕ) : ℂ :=
  (1 + y * ζ ^ i) / (1 + y)

private def scaledPart (n k r : ℕ) (y ζ : ℂ) : ℂ :=
  ∑ i ∈ Finset.range n, (y * ζ ^ i) ^ r * orbitWeight y ζ i ^ k

private theorem DominantRoot.scaled_eq (h : DominantRoot n a y ζ) (k r : ℕ) :
    scaledPart n k r y ζ = ((n : ℂ) / (1 + y) ^ k) * binomialPart n k r a := by
  unfold scaledPart orbitWeight
  rw [div_mul_eq_mul_div, ← binomial_filter h.pos h.power h.primitive, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [div_pow, mul_div_assoc]

private theorem DominantRoot.ratio_eq (h : DominantRoot n a y ζ) (k r : ℕ) :
    binomialRatio n k r a = scaledPart n k r y ζ / scaledPart n k 0 y ζ := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h.pos.ne'
  unfold binomialRatio
  rw [h.scaled_eq, h.scaled_eq, mul_div_mul_left _ _ (div_ne_zero hn (pow_ne_zero k h.base_ne))]

private theorem DominantRoot.weight_lt (h : DominantRoot n a y ζ)
    (i : ℕ) (hi : i ∈ Finset.range n) (hi0 : i ≠ 0) :
    ‖orbitWeight y ζ i‖ < 1 := by
  rw [orbitWeight, norm_div]
  exact (div_lt_one (norm_pos_iff.mpr h.base_ne)).mpr (h.dominant i hi hi0)

private theorem DominantRoot.scaled_limit (h : DominantRoot n a y ζ) (r : ℕ) :
    Tendsto (fun k => scaledPart n k r y ζ) atTop (𝓝 (y ^ r)) := by
  let f : ℕ → ℕ → ℂ := fun i k => (y * ζ ^ i) ^ r * orbitWeight y ζ i ^ k
  let b : ℕ → ℂ := fun i => if i = 0 then y ^ r else 0
  have hi : ∀ i ∈ Finset.range n, Tendsto (f i) atTop (𝓝 (b i)) := by
    intro i him
    by_cases hi0 : i = 0
    · subst i
      simpa [f, b, orbitWeight, div_self h.base_ne] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => y ^ r) atTop (𝓝 (y ^ r)))
    · have hp := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (h.weight_lt i him hi0)
      simpa [f, b, hi0] using hp.const_mul ((y * ζ ^ i) ^ r)
  have he : (∑ i ∈ Finset.range n, b i) = y ^ r := by
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr h.pos)]
    · simp [b]
    · intro i _ hne
      simp [b, hne]
  have hs := tendsto_finsetSum (f := f) (a := b) (Finset.range n) hi
  rw [he] at hs
  exact hs

private theorem DominantRoot.den_limit (h : DominantRoot n a y ζ) :
    Tendsto (fun k => scaledPart n k 0 y ζ) atTop (𝓝 1) := by
  simpa only [pow_zero] using h.scaled_limit 0

theorem DominantRoot.tendsto (h : DominantRoot n a y ζ) (r : ℕ) :
    Tendsto (fun k => binomialRatio n k r a) atTop (𝓝 (y ^ r)) := by
  have ht := (h.scaled_limit r).div h.den_limit one_ne_zero
  rw [div_one] at ht
  exact ht.congr' (Eventually.of_forall fun k => (h.ratio_eq k r).symm)

theorem DominantRoot.denominator_ne (h : DominantRoot n a y ζ) :
    ∀ᶠ k in atTop, binomialPart n k 0 a ≠ 0 := by
  filter_upwards [h.den_limit.eventually_ne one_ne_zero] with k hk
  intro he
  apply hk
  rw [h.scaled_eq, he, mul_zero]

private theorem upper_factor (s : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ i ∈ s, f i < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ i ∈ s, f i < ρ := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1/2, by norm_num, by norm_num, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨r, hr, hr1, hs⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have ha := hf a (Finset.mem_insert_self _ _)
    obtain ⟨ρ, hρ, hρ1⟩ := exists_between (max_lt ha hr1)
    have hlt : r < ρ := (le_max_right _ _).trans_lt hρ
    refine ⟨ρ, hr.trans hlt, hρ1, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact (le_max_left _ _).trans_lt hρ
    · exact (hs i his).trans hlt

private theorem DominantRoot.remainder (h : DominantRoot n a y ζ) (r : ℕ)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hgap : ∀ i ∈ (Finset.range n).erase 0, ‖orbitWeight y ζ i‖ < ρ) :
    Tendsto (fun k => (binomialRatio n k r a - y ^ r) / (ρ : ℂ) ^ k) atTop (𝓝 0) := by
  let f : ℕ → ℕ → ℂ := fun i k =>
    ((y * ζ ^ i) ^ r - y ^ r) * (orbitWeight y ζ i / (ρ : ℂ)) ^ k
  have hi : ∀ i ∈ Finset.range n, Tendsto (f i) atTop (𝓝 (0 : ℂ)) := by
    intro i him
    by_cases hi0 : i = 0
    · subst i
      simpa [f] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
    · have hnorm : ‖orbitWeight y ζ i / (ρ : ℂ)‖ < 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
        exact (div_lt_one hρ).mpr (hgap i (Finset.mem_erase.mpr ⟨hi0, him⟩))
      simpa [f] using
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm).const_mul
          ((y * ζ ^ i) ^ r - y ^ r)
  have hs : Tendsto (fun k => ∑ i ∈ Finset.range n, f i k) atTop (𝓝 (0 : ℂ)) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum (f := f) (a := fun _ => (0 : ℂ)) (Finset.range n) hi)
  have ht := hs.div h.den_limit one_ne_zero
  rw [zero_div] at ht
  apply ht.congr'
  filter_upwards [h.den_limit.eventually_ne one_ne_zero] with k hk
  have he : (∑ i ∈ Finset.range n, f i k) =
      (scaledPart n k r y ζ - scaledPart n k 0 y ζ * y ^ r) / (ρ : ℂ) ^ k := by
    unfold scaledPart
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro i _
    unfold f
    rw [div_pow, pow_zero]
    ring
  change (∑ i ∈ Finset.range n, f i k) / scaledPart n k 0 y ζ = _
  rw [h.ratio_eq, div_sub' hk, he]
  simp only [div_eq_mul_inv]
  ring

/-- Equation (172), uniform over the finite set of residues. -/
theorem DominantRoot.rate (h : DominantRoot n a y ζ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ᶠ k in atTop, ∀ r < n,
      ‖binomialRatio n k r a - y ^ r‖ ≤ ρ ^ k := by
  obtain ⟨ρ, hρ, hρ1, hgap⟩ := upper_factor ((Finset.range n).erase 0)
    (fun i => ‖orbitWeight y ζ i‖)
    (fun i hi => h.weight_lt i (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hi).1)
  refine ⟨ρ, hρ, hρ1, ?_⟩
  have ht : ∀ᶠ k in atTop, ∀ r ∈ Finset.range n,
      ‖binomialRatio n k r a - y ^ r‖ ≤ ρ ^ k := by
    apply (eventually_all_finset (Finset.range n)).mpr
    intro r _
    have hl := (h.remainder r hρ hgap).norm
    have h1 : ‖(0 : ℂ)‖ < 1 := by simp
    filter_upwards [hl.eventually (gt_mem_nhds h1)] with k hk
    change ‖(binomialRatio n k r a - y ^ r) / (ρ : ℂ) ^ k‖ < 1 at hk
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ] at hk
    exact ((div_lt_one (pow_pos hρ k)).mp hk).le
  exact ht.mono fun k hk r hr => hk r (Finset.mem_range.mpr hr)

end HilbertXII.Dirichlet
end
