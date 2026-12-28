import AdaptiveSyracuse

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000

noncomputable section

namespace AdaptiveEndpoint
open Filter
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

def starts (X : Nat) : Finset Nat :=
  (Finset.Icc 1 X).filter (fun u => u % 2 = 1)

def rawWeight (u : Nat) : Real := (u : Real)⁻¹
def W (X : Nat) : Real := ∑ u ∈ starts X, rawWeight u

theorem mem_starts {X u : Nat} :
    u ∈ starts X ↔ u ≤ X ∧ 0 < u ∧ u % 2 = 1 := by
  simp only [starts, Finset.mem_filter, Finset.mem_Icc]
  omega

theorem rawWeight_nonneg (u : Nat) : 0 ≤ rawWeight u := by
  exact inv_nonneg.mpr (Nat.cast_nonneg u)

theorem W_nonneg (X : Nat) : 0 ≤ W X :=
  Finset.sum_nonneg (fun u _ => rawWeight_nonneg u)

theorem W_pos {X : Nat} (hX : 0 < X) : 0 < W X := by
  have hmem : 1 ∈ starts X := mem_starts.mpr ⟨by omega, by omega, by decide⟩
  have hle : rawWeight 1 ≤ W X :=
    Finset.single_le_sum (fun u _ => rawWeight_nonneg u) hmem
  have h1 : rawWeight 1 = 1 := by norm_num [rawWeight]
  linarith

namespace WeightDyadic

def weightPrefix (f : Nat → Real) (X : Nat) : Real :=
  ∑ i ∈ Finset.range X, f (i + 1)

def oddPrefix (f : Nat → Real) (X : Nat) : Real :=
  ∑ u ∈ starts X, f u

theorem mem_starts_iff {u X : Nat} :
    u ∈ starts X ↔ 1 ≤ u ∧ u ≤ X ∧ u % 2 = 1 := by
  simp only [starts, Finset.mem_filter, Finset.mem_Icc]
  tauto

theorem positive_prefix_split (f : Nat → Real) (X : Nat) :
    weightPrefix f X =
      (∑ i ∈ Finset.range ((X + 1) / 2), f (2 * i + 1)) +
      (∑ i ∈ Finset.range (X / 2), f (2 * (i + 1))) := by
  unfold weightPrefix
  induction X with
  | zero => simp
  | succ X ih =>
    by_cases he : X % 2 = 0
    · have hdiv : (X + 1) / 2 = X / 2 := by omega
      have hnext : (X + 1 + 1) / 2 = X / 2 + 1 := by omega
      have hindex : 2 * (X / 2) + 1 = X + 1 := by omega
      rw [Finset.sum_range_succ, ih]
      simp only [hdiv, hnext, Finset.sum_range_succ, hindex] <;> ring
    · have hdiv : (X + 1) / 2 = X / 2 + 1 := by omega
      have hnext : (X + 1 + 1) / 2 = (X + 1) / 2 := by omega
      have hindex : 2 * (X / 2 + 1) = X + 1 := by omega
      rw [Finset.sum_range_succ, ih]
      simp only [hdiv, hnext, Finset.sum_range_succ, hindex] <;> ring

theorem oddPrefix_eq (f : Nat → Real) (X : Nat) :
    oddPrefix f X = ∑ i ∈ Finset.range ((X + 1) / 2), f (2 * i + 1) := by
  symm
  apply Finset.sum_bij (fun i _ => 2 * i + 1)
  · intro i hi
    apply mem_starts_iff.mpr
    have hir := Finset.mem_range.mp hi
    exact ⟨by omega, by omega, by omega⟩
  · intro i _ j _ hij
    omega
  · intro u hu
    obtain ⟨hup, huX, huo⟩ := mem_starts_iff.mp hu
    refine ⟨u / 2, Finset.mem_range.mpr (by omega), ?_⟩
    omega
  · intro i _
    rfl

theorem prefix_split (f : Nat → Real) (X : Nat) :
    weightPrefix f X = oddPrefix f X + weightPrefix (fun n => f (2 * n)) (X / 2) := by
  rw [positive_prefix_split, oddPrefix_eq]
  rfl

theorem prefix_nonneg (f : Nat → Real) (hf : ∀ n, 0 < n → 0 ≤ f n) (X : Nat) :
    0 ≤ weightPrefix f X :=
  Finset.sum_nonneg (fun i _ => hf (i + 1) (by omega))

theorem oddPrefix_nonneg (f : Nat → Real) (hf : ∀ n, 0 < n → 0 ≤ f n)
    (X : Nat) : 0 ≤ oddPrefix f X := by
  apply Finset.sum_nonneg
  intro u hu
  exact hf u (by have h := (mem_starts_iff.mp hu).1; omega)

theorem oddPrefix_mono (f : Nat → Real) (hf : ∀ n, 0 < n → 0 ≤ f n)
    {X Y : Nat} (hXY : X ≤ Y) : oddPrefix f X ≤ oddPrefix f Y := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro u hu
    obtain ⟨hup, huX, huo⟩ := mem_starts_iff.mp hu
    exact mem_starts_iff.mpr ⟨hup, huX.trans hXY, huo⟩
  · intro u hu _
    exact hf u (by have h := (mem_starts_iff.mp hu).1; omega)

theorem prefix_dyadic_identity (f : Nat → Real)
    (hdouble : ∀ n, 0 < n → f (2 * n) = f n / 2) (X : Nat) :
    weightPrefix f X = oddPrefix f X + weightPrefix f (X / 2) / 2 := by
  rw [prefix_split]
  congr 1
  unfold weightPrefix
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  exact hdouble (i + 1) (by omega)

theorem prefix_le_twice_oddPrefix (f : Nat → Real)
    (hf : ∀ n, 0 < n → 0 ≤ f n)
    (hdouble : ∀ n, 0 < n → f (2 * n) = f n / 2) (X : Nat) :
    weightPrefix f X ≤ 2 * oddPrefix f X := by
  induction X using Nat.strong_induction_on with
  | h X ih =>
    by_cases hX : X = 0
    · subst X
      simp [weightPrefix, oddPrefix, starts]
    · have hhalf : X / 2 < X := by omega
      have hi := ih (X / 2) hhalf
      have hm := oddPrefix_mono f hf (show X / 2 ≤ X by omega)
      rw [prefix_dyadic_identity f hdouble X]
      linarith

theorem rawWeight_double (n : Nat) (hn : 0 < n) :
    rawWeight (2 * n) = rawWeight n / 2 := by
  have hnR : (n : Real) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  simp only [rawWeight, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hnR] <;> ring

theorem prefix_rawWeight (X : Nat) :
    weightPrefix rawWeight X = ConditionalClosure.harmonic X := by
  unfold ConditionalClosure.harmonic
  rw [ConditionalClosure.NaturalLogBridge.sum_positive_eq_sum_range]
  rfl

theorem oddPrefix_rawWeight (X : Nat) : oddPrefix rawWeight X = W X := rfl

end WeightDyadic

theorem W_le_harmonic (X : Nat) : W X ≤ ConditionalClosure.harmonic X := by
  unfold W ConditionalClosure.harmonic rawWeight
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset _ _
  · intro n _ _
    exact inv_nonneg.mpr (Nat.cast_nonneg n)

theorem harmonic_le_twice_W (X : Nat) : ConditionalClosure.harmonic X ≤ 2 * W X := by
  have h := WeightDyadic.prefix_le_twice_oddPrefix rawWeight
    (fun n _ => rawWeight_nonneg n) WeightDyadic.rawWeight_double X
  simpa only [WeightDyadic.prefix_rawWeight, WeightDyadic.oddPrefix_rawWeight] using h

theorem harmonic_odd_even (X : Nat) :
    ConditionalClosure.harmonic X = W X + ConditionalClosure.harmonic (X / 2) / 2 := by
  have h := WeightDyadic.prefix_dyadic_identity rawWeight WeightDyadic.rawWeight_double X
  simpa only [WeightDyadic.prefix_rawWeight, WeightDyadic.oddPrefix_rawWeight] using h

theorem harmonic_add (a b : Nat) :
    ConditionalClosure.harmonic (a + b) = ConditionalClosure.harmonic a +
      ∑ i ∈ Finset.range b, rawWeight (a + i + 1) := by
  rw [← WeightDyadic.prefix_rawWeight, ← WeightDyadic.prefix_rawWeight]
  unfold WeightDyadic.weightPrefix
  rw [Finset.sum_range_add]

theorem harmonic_mono {a b : Nat} (hab : a ≤ b) :
    ConditionalClosure.harmonic a ≤ ConditionalClosure.harmonic b := by
  unfold ConditionalClosure.harmonic
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨hlo, hhi.trans hab⟩
  · intro n _ _
    exact inv_nonneg.mpr (Nat.cast_nonneg n)

theorem harmonic_half_gap_le_one (X : Nat) :
    ConditionalClosure.harmonic X ≤ ConditionalClosure.harmonic (X / 2) + 1 := by
  have hhalf : X / 2 ≤ X := by omega
  have hsplit := harmonic_add (X / 2) (X - X / 2)
  rw [Nat.add_sub_of_le hhalf] at hsplit
  have ht : (∑ i ∈ Finset.range (X - X / 2), rawWeight (X / 2 + i + 1)) ≤
      ((X - X / 2 : Nat) : Real) * rawWeight (X / 2 + 1) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range (X - X / 2), rawWeight (X / 2 + 1) := by
        apply Finset.sum_le_sum
        intro i _
        unfold rawWeight
        apply inv_anti₀ (by positivity)
        exact_mod_cast (show X / 2 + 1 ≤ X / 2 + i + 1 by omega)
      _ = _ := by simp
  have hcount : ((X - X / 2 : Nat) : Real) ≤ ((X / 2 + 1 : Nat) : Real) := by
    exact_mod_cast (show X - X / 2 ≤ X / 2 + 1 by omega)
  have hbound : ((X - X / 2 : Nat) : Real) * rawWeight (X / 2 + 1) ≤ 1 := by
    unfold rawWeight
    rw [← div_eq_mul_inv]
    exact div_le_one_of_le₀ hcount (by positivity)
  linarith

theorem twice_W_le_harmonic_add_one (X : Nat) :
    2 * W X ≤ ConditionalClosure.harmonic X + 1 := by
  have hsplit := harmonic_odd_even X
  have hgap := harmonic_half_gap_le_one X
  linarith

theorem twice_W_le_harmonic_add_two (X : Nat) :
    2 * W X ≤ ConditionalClosure.harmonic X + 2 := by
  have h := twice_W_le_harmonic_add_one X
  linarith

theorem harmonic_double_growth {n : Nat} (hn : 0 < n) :
    ConditionalClosure.harmonic n + (1 : Real) / 2 ≤
      ConditionalClosure.harmonic (2 * n) := by
  have hnR : (0 : Real) < n := by exact_mod_cast hn
  have hsplit := harmonic_add n n
  have heq : n + n = 2 * n := by omega
  rw [heq] at hsplit
  have ht : (n : Real) * rawWeight (2 * n) ≤
      ∑ i ∈ Finset.range n, rawWeight (n + i + 1) := by
    calc
      _ = ∑ _i ∈ Finset.range n, rawWeight (2 * n) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        have hir := Finset.mem_range.mp hi
        unfold rawWeight
        apply inv_anti₀ (by positivity)
        exact_mod_cast (show n + i + 1 ≤ 2 * n by omega)
  have hnprod : (n : Real) * rawWeight (2 * n) = (1 : Real) / 2 := by
    unfold rawWeight
    push_cast
    field_simp [ne_of_gt hnR]
  rw [hnprod] at ht
  linarith

theorem harmonic_pow_two_lower (k : Nat) :
    (k : Real) / 2 ≤ ConditionalClosure.harmonic (2 ^ k) := by
  induction k with
  | zero =>
    norm_num only [Nat.cast_zero, zero_div]
    exact ConditionalClosure.harmonic_nonneg _
  | succ k ih =>
    have hg := harmonic_double_growth (show 0 < 2 ^ k by positivity)
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; omega
    rw [hp]
    push_cast
    linarith

theorem harmonic_tendsto : Tendsto ConditionalClosure.harmonic atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * b)
  filter_upwards [eventually_ge_atTop (2 ^ k)] with X hX
  have hlower := harmonic_pow_two_lower k
  have hm := harmonic_mono hX
  linarith

theorem W_tendsto : Tendsto W atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have he : ∀ᶠ X : Nat in atTop, 2 * b ≤ ConditionalClosure.harmonic X :=
    (tendsto_atTop.1 harmonic_tendsto) (2 * b)
  filter_upwards [he] with X hX
  have h := harmonic_le_twice_W X
  linarith

end AdaptiveEndpoint
