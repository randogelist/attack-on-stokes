import AdaptiveWeights
import ValuationResidues

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 200000

noncomputable section

namespace AdaptiveEndpoint

open Filter
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

def initialWeight (X : ℕ) : ℝ :=
  ∑ u ∈ starts X, rawWeight u * (valuation u : ℝ)

def initialMean (X : ℕ) : ℝ := initialWeight X / W X

theorem initialWeight_nonneg (X : ℕ) : 0 ≤ initialWeight X := by
  apply Finset.sum_nonneg
  intro u _
  exact mul_nonneg (rawWeight_nonneg u) (Nat.cast_nonneg _)

private theorem harmonic_div_gap (X q : ℕ) (hq : 0 < q) :
    ConditionalClosure.harmonic X ≤
      ConditionalClosure.harmonic (X / q) + (q : ℝ) := by
  let N := X / q
  have hNX : N ≤ X := Nat.div_le_self X q
  have hsplit : N + (X - N) = X := by omega
  have hbound : X ≤ q * (N + 1) := by
    have hrem := Nat.mod_lt X hq
    have hdiv := Nat.mod_add_div X q
    dsimp [N]
    nlinarith
  have htail :
      (∑ j ∈ Finset.range (X - N), (((N + j : ℕ) : ℝ) + 1)⁻¹) ≤
        (q : ℝ) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range (X - N), ((N : ℝ) + 1)⁻¹ := by
        apply Finset.sum_le_sum
        intro j _
        apply inv_anti₀ (by positivity)
        simp only [Nat.cast_add]
        have hjR : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        linarith
      _ = ((X - N : ℕ) : ℝ) * ((N : ℝ) + 1)⁻¹ := by simp
      _ ≤ (q : ℝ) := by
        apply (mul_inv_le_iff₀ (show (0 : ℝ) < (N : ℝ) + 1 by positivity)).mpr
        have hnat : X - N ≤ q * (N + 1) := (Nat.sub_le X N).trans hbound
        exact_mod_cast hnat
  have hsum := harmonic_add N (X - N)
  rw [hsplit] at hsum
  rw [hsum]
  have ht : (∑ i ∈ Finset.range (X - N), rawWeight (N + i + 1)) ≤ (q : ℝ) := by
    simpa only [rawWeight, Nat.cast_add, Nat.cast_one] using htail
  change ConditionalClosure.harmonic N + _ ≤ ConditionalClosure.harmonic N + _
  linarith

def divisibilityWeight (q X : ℕ) : ℝ :=
  ∑ u ∈ (starts X).filter (fun u => q ∣ 3 * u + 1), rawWeight u

private theorem ap_harmonic_lower (q a X : ℕ)
    (hq : 0 < q) (ha : 0 < a) (haq : a ≤ q)
    (hao : a % 2 = 1) (hqe : q % 2 = 0) (hdiv : q ∣ 3 * a + 1) :
    (q : ℝ)⁻¹ * ConditionalClosure.harmonic (X / q) ≤
      divisibilityWeight q X := by
  let f : ℕ → ℕ := fun j => a + q * j
  have hf_mem : ∀ j ∈ Finset.range (X / q),
      f j ∈ (starts X).filter (fun u => q ∣ 3 * u + 1) := by
    intro j hj
    have hjlt := Finset.mem_range.mp hj
    have hmul : q * (j + 1) ≤ X :=
      (Nat.mul_le_mul_left q (show j + 1 ≤ X / q by omega)).trans
        (Nat.mul_div_le X q)
    have hfX : f j ≤ X := by dsimp [f]; nlinarith
    have hfp : 0 < f j := by dsimp [f]; omega
    have hfo : f j % 2 = 1 := by
      dsimp [f]
      simp [Nat.add_mod, Nat.mul_mod, hao, hqe]
    refine Finset.mem_filter.mpr ⟨mem_starts.mpr ⟨hfX, hfp, hfo⟩, ?_⟩
    rcases hdiv with ⟨k, hk⟩
    refine ⟨k + 3 * j, ?_⟩
    dsimp [f]
    calc
      3 * (a + q * j) + 1 = (3 * a + 1) + q * (3 * j) := by ring
      _ = q * (k + 3 * j) := by rw [hk]; ring
  have hf_inj : Function.Injective f := by
    intro i j hij
    dsimp [f] at hij
    exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel hij)
  have himage :
      (∑ j ∈ Finset.range (X / q), rawWeight (f j)) =
        ∑ u ∈ (Finset.range (X / q)).image f, rawWeight u := by
    rw [Finset.sum_image]
    intro i _ j _ hij
    exact hf_inj hij
  have hsubset : (Finset.range (X / q)).image f ⊆
      (starts X).filter (fun u => q ∣ 3 * u + 1) := by
    intro u hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
    exact hf_mem j hj
  have hsum : (∑ j ∈ Finset.range (X / q), rawWeight (f j)) ≤
      divisibilityWeight q X := by
    rw [himage]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun u _ _ => rawWeight_nonneg u)
  apply le_trans _ hsum
  rw [ConditionalClosure.NaturalLogBridge.harmonic_eq_sum_range, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hfpos : (0 : ℝ) < (f j : ℝ) := by
    have : 0 < f j := by dsimp [f]; omega
    exact_mod_cast this
  have hfle : (f j : ℝ) ≤ (q : ℝ) * ((j : ℝ) + 1) := by
    have : f j ≤ q * (j + 1) := by dsimp [f]; nlinarith
    exact_mod_cast this
  calc
    (q : ℝ)⁻¹ * ((j : ℝ) + 1)⁻¹ =
        ((q : ℝ) * ((j : ℝ) + 1))⁻¹ := by rw [mul_inv_rev]; ring
    _ ≤ rawWeight (f j) := inv_anti₀ hfpos hfle

def layerWeight (r X : ℕ) : ℝ := divisibilityWeight (2 ^ r) X

theorem layer_lower (r X : ℕ) (hr : 1 ≤ r) :
    ((2 : ℝ) ^ r)⁻¹ * ConditionalClosure.harmonic X ≤ layerWeight r X + 1 := by
  obtain ⟨a, ha, haq, hao, hdiv⟩ :=
    exists_odd_residue_pow_two_dvd_three_mul_add_one r hr
  have hq : 0 < (2 : ℕ) ^ r := by positivity
  have hqe : (2 : ℕ) ^ r % 2 = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega : r ≠ 0))
  have hap := ap_harmonic_lower (2 ^ r) a X hq ha haq hao hqe hdiv
  have hgap := harmonic_div_gap X (2 ^ r) hq
  have hqR : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hgap (inv_nonneg.mpr hqR.le)
  have hh : (((2 ^ r : ℕ) : ℝ))⁻¹ * ConditionalClosure.harmonic X ≤
      divisibilityWeight (2 ^ r) X + 1 := by
    calc
      _ ≤ (((2 ^ r : ℕ) : ℝ))⁻¹ *
          (ConditionalClosure.harmonic (X / 2 ^ r) + ((2 ^ r : ℕ) : ℝ)) := hmul
      _ = (((2 ^ r : ℕ) : ℝ))⁻¹ *
          ConditionalClosure.harmonic (X / 2 ^ r) + 1 := by
        rw [mul_add, inv_mul_cancel₀ (ne_of_gt hqR)]
      _ ≤ divisibilityWeight (2 ^ r) X + 1 := by linarith
  simpa only [layerWeight, Nat.cast_pow, Nat.cast_ofNat] using hh

theorem sum_layers_le_initialWeight (R X : ℕ) :
    (∑ r ∈ Finset.range R, layerWeight (r + 1) X) ≤ initialWeight X := by
  unfold layerWeight divisibilityWeight initialWeight
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro u _
  let s : Finset ℕ := (Finset.range R).filter (fun r => 2 ^ (r + 1) ∣ 3 * u + 1)
  have hs : s ⊆ Finset.range (valuation u) := by
    intro r hr
    have hdvd := (Finset.mem_filter.mp hr).2
    have hv := (Nat.prime_two.pow_dvd_iff_le_factorization
      (show 3 * u + 1 ≠ 0 by omega)).mp hdvd
    apply Finset.mem_range.mpr
    change r + 1 ≤ valuation u at hv
    omega
  have hcard : s.card ≤ valuation u := by
    simpa only [Finset.card_range] using Finset.card_le_card hs
  have hsum :
      (∑ r ∈ Finset.range R, if 2 ^ (r + 1) ∣ 3 * u + 1 then rawWeight u else 0) =
        (s.card : ℝ) * rawWeight u := by
    dsimp [s]
    rw [← Finset.sum_filter]
    simp
  rw [hsum]
  have hcR : (s.card : ℝ) ≤ (valuation u : ℝ) := by exact_mod_cast hcard
  simpa only [mul_comm] using mul_le_mul_of_nonneg_right hcR (rawWeight_nonneg u)

private theorem geometric_layer_sum (R : ℕ) :
    (∑ r ∈ Finset.range R, ((2 : ℝ) ^ (r + 1))⁻¹) = 1 - (1 / 2 : ℝ) ^ R := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ, ih]
    have he : ((2 : ℝ) ^ (R + 1))⁻¹ = (1 / 2 : ℝ) ^ (R + 1) := by
      simp only [one_div, inv_pow]
    rw [he, pow_succ]
    ring

theorem finite_initial_lower (R X : ℕ) :
    (1 - (1 / 2 : ℝ) ^ R) * ConditionalClosure.harmonic X ≤
      initialWeight X + (R : ℝ) := by
  have hs := Finset.sum_le_sum (s := Finset.range R)
    (fun r _ => layer_lower (r + 1) X (by omega))
  rw [← Finset.sum_mul, geometric_layer_sum] at hs
  have hh : (1 - (1 / 2 : ℝ) ^ R) * ConditionalClosure.harmonic X ≤
      (∑ r ∈ Finset.range R, layerWeight (r + 1) X) + (R : ℝ) := by
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one] using hs
  have hle := sum_layers_le_initialWeight R X
  linarith

theorem initialMean_eventually_ge (ε : ℝ) (hε : 0 < ε) :
    ∃ X0 : ℕ, ∀ X, X0 ≤ X → 2 - ε ≤ initialMean X := by
  obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < ε / 4 by positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
  have he : ∀ᶠ X : ℕ in atTop, ((R : ℝ) + 2) / (ε / 2) ≤ W X :=
    (tendsto_atTop.1 W_tendsto) (((R : ℝ) + 2) / (ε / 2))
  obtain ⟨X0, hX0⟩ := eventually_atTop.1 he
  refine ⟨max X0 1, ?_⟩
  intro X hX
  have hXp : 0 < X := by omega
  have hW : 0 < W X := W_pos hXp
  have hlarge : (R : ℝ) + 2 ≤ (ε / 2) * W X := by
    have hh := (div_le_iff₀ (show (0 : ℝ) < ε / 2 by positivity)).mp
      (hX0 X (by omega))
    simpa only [mul_comm] using hh
  have hp0 : 0 ≤ (1 / 2 : ℝ) ^ R := pow_nonneg (by norm_num) R
  have hp1 : (1 / 2 : ℝ) ^ R ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hsmall : 2 * (1 / 2 : ℝ) ^ R * W X ≤ (ε / 2) * W X :=
    mul_le_mul_of_nonneg_right (by linarith) hW.le
  have hfinite := finite_initial_lower R X
  have hcompare := mul_le_mul_of_nonneg_left (twice_W_le_harmonic_add_two X)
    (sub_nonneg.mpr hp1)
  have hfinal : (2 - ε) * W X ≤ initialWeight X := by nlinarith
  exact (le_div_iff₀ hW).mpr hfinal

end AdaptiveEndpoint
