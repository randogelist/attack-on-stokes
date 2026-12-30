import FrontierArchive.Imports

namespace Superdyadic

open Filter
open scoped BigOperators Topology

/-! ============================================================
    Definitions
    ============================================================ -/

def Block (X : ℕ → ℕ) (j : ℕ) : Finset ℕ :=
  Finset.Ico (X j) (X (j + 1))

def PreviousBlocks (X : ℕ → ℕ) (j : ℕ) : Finset ℕ :=
  (Finset.range j).biUnion (fun i => Block X i)

noncomputable def harmonicMass (s : Finset ℕ) : ℝ :=
  Finset.sum s (fun n => (n : ℝ)⁻¹)

noncomputable def countMass (A : Set ℕ) (s : Finset ℕ) : ℝ := by
  classical
  exact Finset.sum s (fun n => if n ∈ A then (1 : ℝ) else 0)

noncomputable def restrictedHarmonicMass (A : Set ℕ) (s : Finset ℕ) : ℝ := by
  classical
  exact Finset.sum s (fun n => if n ∈ A then (n : ℝ)⁻¹ else 0)

noncomputable def countingDensity (A : Set ℕ) (s : Finset ℕ) : ℝ :=
  countMass A s / (s.card : ℝ)

noncomputable def harmonicDensity (A : Set ℕ) (s : Finset ℕ) : ℝ :=
  restrictedHarmonicMass A s / harmonicMass s

noncomputable def globalCountingDensity
    (X : ℕ → ℕ) (A : Set ℕ) (j : ℕ) : ℝ :=
  countingDensity A (Finset.range (X (j + 1)))

noncomputable def blockCountingDensity
    (X : ℕ → ℕ) (A : Set ℕ) (j : ℕ) : ℝ :=
  countingDensity A (Block X j)

noncomputable def globalHarmonicDensity
    (X : ℕ → ℕ) (A : Set ℕ) (j : ℕ) : ℝ :=
  harmonicDensity A (Finset.Ico 1 (X (j + 1)))

noncomputable def blockHarmonicDensity
    (X : ℕ → ℕ) (A : Set ℕ) (j : ℕ) : ℝ :=
  harmonicDensity A (Block X j)

noncomputable def previousCountingRatio (X : ℕ → ℕ) (j : ℕ) : ℝ :=
  ((PreviousBlocks X j).card : ℝ) / ((Block X j).card : ℝ)

noncomputable def previousHarmonicRatio (X : ℕ → ℕ) (j : ℕ) : ℝ :=
  harmonicMass (PreviousBlocks X j) / harmonicMass (Block X j)

def UniformlyVanishes {α : Type*} (F : ℕ → α → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j ≥ J, ∀ a : α, |F j a| < ε

def DyadicShell (k : ℕ) : Finset ℕ :=
  Finset.Ico (2 ^ k) (2 ^ (k + 1))

@[simp] theorem mem_block {X : ℕ → ℕ} {j n : ℕ} :
    n ∈ Block X j ↔ X j ≤ n ∧ n < X (j + 1) := by
  simp [Block]

/-! ============================================================
    Elementary scale growth
    ============================================================ -/

theorem sq_le_two_pow {n : ℕ} (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      calc
        (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (n + 1) := by simp [pow_succ, Nat.mul_comm]

theorem scale_four_le
    (X : ℕ → ℕ)
    (hX0 : 4 ≤ X 0)
    (hrec : ∀ j, X (j + 1) = 2 ^ X j) :
    ∀ j, 4 ≤ X j := by
  intro j
  induction j with
  | zero => exact hX0
  | succ j ih =>
      rw [hrec j]
      have hs := sq_le_two_pow ih
      nlinarith

theorem scale_square_le_next
    (X : ℕ → ℕ)
    (hX0 : 4 ≤ X 0)
    (hrec : ∀ j, X (j + 1) = 2 ^ X j)
    (j : ℕ) :
    X j ^ 2 ≤ X (j + 1) := by
  rw [hrec j]
  exact sq_le_two_pow (scale_four_le X hX0 hrec j)

theorem scale_lt_next
    (X : ℕ → ℕ)
    (hX0 : 4 ≤ X 0)
    (hrec : ∀ j, X (j + 1) = 2 ^ X j)
    (j : ℕ) :
    X j < X (j + 1) := by
  have h4 := scale_four_le X hX0 hrec j
  have hs := scale_square_le_next X hX0 hrec j
  nlinarith

theorem scale_strictMono
    (X : ℕ → ℕ)
    (hX0 : 4 ≤ X 0)
    (hrec : ∀ j, X (j + 1) = 2 ^ X j) :
    StrictMono X := by
  exact strictMono_nat_of_lt_succ (scale_lt_next X hX0 hrec)

theorem index_add_four_le_scale
    (X : ℕ → ℕ)
    (hX0 : 4 ≤ X 0)
    (hrec : ∀ j, X (j + 1) = 2 ^ X j) :
    ∀ j, j + 4 ≤ X j := by
  intro j
  induction j with
  | zero => simpa using hX0
  | succ j ih =>
      have hs := scale_lt_next X hX0 hrec j
      omega

/-! ============================================================
    Partition geometry (SD2)
    ============================================================ -/

theorem mem_Ico_iff_exists_block
    (X : ℕ → ℕ)
    (hmono : StrictMono X)
    (j n : ℕ) :
    n ∈ Finset.Ico (X 0) (X j) ↔
      ∃ i, i < j ∧ n ∈ Block X i := by
  induction j with
  | zero => simp [Block]
  | succ j ih =>
      constructor
      · intro hn
        have hn' : X 0 ≤ n ∧ n < X (j + 1) := by simpa using hn
        by_cases hnj : n < X j
        · have hold : n ∈ Finset.Ico (X 0) (X j) := by simp [hn'.1, hnj]
          obtain ⟨i, hi, hmem⟩ := ih.mp hold
          exact ⟨i, by omega, hmem⟩
        · have hjn : X j ≤ n := Nat.le_of_not_gt hnj
          exact ⟨j, Nat.lt_succ_self j, by simp [Block, hjn, hn'.2]⟩
      · rintro ⟨i, hi, hmem⟩
        have hm : X i ≤ n ∧ n < X (i + 1) := by simpa [Block] using hmem
        have h0i : X 0 ≤ X i := hmono.monotone (Nat.zero_le i)
        have hi1 : i + 1 ≤ j + 1 := by omega
        have htop : X (i + 1) ≤ X (j + 1) := hmono.monotone hi1
        simp only [Finset.mem_Ico]
        exact ⟨le_trans h0i hm.1, lt_of_lt_of_le hm.2 htop⟩

theorem blocks_disjoint_of_lt
    (X : ℕ → ℕ)
    (hmono : StrictMono X)
    {i k : ℕ}
    (hik : i < k) :
    Disjoint (Block X i) (Block X k) := by
  apply Finset.disjoint_left.mpr
  intro n hni hnk
  have hi : X i ≤ n ∧ n < X (i + 1) := by simpa [Block] using hni
  have hk : X k ≤ n ∧ n < X (k + 1) := by simpa [Block] using hnk
  have hi1k : i + 1 ≤ k := by omega
  have hs : X (i + 1) ≤ X k := hmono.monotone hi1k
  omega

theorem blocks_disjoint
    (X : ℕ → ℕ)
    (hmono : StrictMono X)
    {i k : ℕ}
    (hik : i ≠ k) :
    Disjoint (Block X i) (Block X k) := by
  rcases lt_or_gt_of_ne hik with hik' | hki'
  · exact blocks_disjoint_of_lt X hmono hik'
  · exact (blocks_disjoint_of_lt X hmono hki').symm

theorem previousBlocks_eq_Ico
    (X : ℕ → ℕ)
    (hmono : StrictMono X)
    (j : ℕ) :
    PreviousBlocks X j = Finset.Ico (X 0) (X j) := by
  classical
  ext n
  simp [PreviousBlocks, mem_Ico_iff_exists_block X hmono j n]

/-! ============================================================
    Basic finite-mass lemmas
    ============================================================ -/

theorem block_card (X : ℕ → ℕ) (j : ℕ) :
    (Block X j).card = X (j + 1) - X j := by
  simp [Block]

theorem countMass_nonneg (A : Set ℕ) (s : Finset ℕ) :
    0 ≤ countMass A s := by
  classical
  unfold countMass
  apply Finset.sum_nonneg
  intro n hn
  by_cases hA : n ∈ A <;> simp [hA]

theorem countMass_le_card (A : Set ℕ) (s : Finset ℕ) :
    countMass A s ≤ (s.card : ℝ) := by
  classical
  unfold countMass
  calc
    Finset.sum s (fun n => if n ∈ A then (1 : ℝ) else 0)
        ≤ Finset.sum s (fun _n => (1 : ℝ)) := by
          apply Finset.sum_le_sum
          intro n hn
          by_cases hA : n ∈ A <;> simp [hA]
    _ = (s.card : ℝ) := by simp

theorem harmonicMass_nonneg (s : Finset ℕ) :
    0 ≤ harmonicMass s := by
  unfold harmonicMass
  apply Finset.sum_nonneg
  intro n hn
  positivity

theorem restrictedHarmonicMass_nonneg (A : Set ℕ) (s : Finset ℕ) :
    0 ≤ restrictedHarmonicMass A s := by
  classical
  unfold restrictedHarmonicMass
  apply Finset.sum_nonneg
  intro n hn
  by_cases hA : n ∈ A
  · simp [hA]
  · simp [hA]

theorem restrictedHarmonicMass_le
    (A : Set ℕ) (s : Finset ℕ) :
    restrictedHarmonicMass A s ≤ harmonicMass s := by
  classical
  unfold restrictedHarmonicMass harmonicMass
  apply Finset.sum_le_sum
  intro n hn
  by_cases hA : n ∈ A
  · simp [hA]
  · simp [hA]

theorem harmonicMass_mono {s t : Finset ℕ} (hst : s ⊆ t) :
    harmonicMass s ≤ harmonicMass t := by
  unfold harmonicMass
  refine Finset.sum_le_sum_of_subset_of_nonneg hst ?_
  intro i hit his
  positivity

theorem countMass_union
    (A : Set ℕ) {s t : Finset ℕ} (h : Disjoint s t) :
    countMass A (s ∪ t) = countMass A s + countMass A t := by
  classical
  unfold countMass
  rw [Finset.sum_union h]

theorem harmonicMass_union
    {s t : Finset ℕ} (h : Disjoint s t) :
    harmonicMass (s ∪ t) = harmonicMass s + harmonicMass t := by
  unfold harmonicMass
  rw [Finset.sum_union h]

theorem restrictedHarmonicMass_union
    (A : Set ℕ) {s t : Finset ℕ} (h : Disjoint s t) :
    restrictedHarmonicMass A (s ∪ t) =
      restrictedHarmonicMass A s + restrictedHarmonicMass A t := by
  classical
  unfold restrictedHarmonicMass
  rw [Finset.sum_union h]

/-! ============================================================
    Counting mass (SD3)
    ============================================================ -/

theorem previousCountingRatio_eq
    (X : ℕ → ℕ)
    (hmono : StrictMono X)
    (j : ℕ) :
    previousCountingRatio X j =
      ((X j - X 0 : ℕ) : ℝ) / ((X (j + 1) - X j : ℕ) : ℝ) := by
  rw [previousCountingRatio, previousBlocks_eq_Ico X hmono j, block_card]
  simp

theorem previousCountingRatio_nonneg
    (X : ℕ → ℕ) (j : ℕ) :
    0 ≤ previousCountingRatio X j := by
  unfold previousCountingRatio
  positivity

theorem previousCountingRatio_bound
    (X : ℕ → ℕ)
    (hX0 : 4 ≤ X 0)
    (hrec : ∀ j, X (j + 1) = 2 ^ X j)
    (j : ℕ) :
    previousCountingRatio X j ≤ 1 / ((X j : ℝ) - 1) := by
  have hmono := scale_strictMono X hX0 hrec
  have h0j : X 0 ≤ X j := hmono.monotone (Nat.zero_le j)
  have hjn : X j ≤ X (j + 1) := (scale_lt_next X hX0 hrec j).le
  have hx4 : (4 : ℝ) ≤ X j := by exact_mod_cast scale_four_le X hX0 hrec j
  have hsquare : ((X j : ℝ) ^ 2) ≤ X (j + 1) := by
    exact_mod_cast scale_square_le_next X hX0 hrec j
  rw [previousCountingRatio_eq X hmono j]
  rw [Nat.cast_sub h0j, Nat.cast_sub hjn]
  have hltR : (X j : ℝ) < X (j + 1) := by
    exact_mod_cast scale_lt_next X hX0 hrec j
  have hden : 0 < (X (j + 1) : ℝ) - X j := sub_pos.mpr hltR
  have hx1 : 0 < (X j : ℝ) - 1 := by nlinarith
  rw [div_le_div_iff₀ hden hx1]
  have hx0 : (0 : ℝ) ≤ X 0 := by positivity
  nlinarith

theorem previousCountingRatio_bound_index
    (X : ℕ → ℕ)
    (hX0 : 4 ≤ X 0)
    (hrec : ∀ j, X (j + 1) = 2 ^ X j)
    (j : ℕ) :
    previousCountingRatio X j ≤ 1 / ((j : ℝ) + 3) := by
  have hmain := previousCountingRatio_bound X hX0 hrec j
  have hs : (j : ℝ) + 4 ≤ X j := by
    exact_mod_cast index_add_four_le_scale X hX0 hrec j
  have hden : (j : ℝ) + 3 ≤ (X j : ℝ) - 1 := by nlinarith
  have hp : 0 < (j : ℝ) + 3 := by positivity
  exact hmain.trans (one_div_le_one_div_of_le hp hden)

/-! ============================================================
    Dyadic harmonic estimates
    ============================================================ -/

theorem dyadicShell_card (k : ℕ) :
    (DyadicShell k).card = 2 ^ k := by
  simp [DyadicShell, pow_succ] <;> omega

theorem dyadicShell_harmonic_upper (k : ℕ) :
    harmonicMass (DyadicShell k) ≤ 1 := by
  have hp : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hterm : ∀ n ∈ DyadicShell k,
      (n : ℝ)⁻¹ ≤ (((2 ^ k : ℕ) : ℝ))⁻¹ := by
    intro n hn
    have hnlo : 2 ^ k ≤ n := (Finset.mem_Ico.mp hn).1
    have hc : (((2 ^ k : ℕ) : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hnlo
    simpa [one_div] using one_div_le_one_div_of_le hp hc
  calc
    harmonicMass (DyadicShell k)
        ≤ Finset.sum (DyadicShell k) (fun _n => (((2 ^ k : ℕ) : ℝ))⁻¹) := by
          exact Finset.sum_le_sum hterm
    _ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, dyadicShell_card]
      field_simp

theorem dyadicShell_harmonic_lower (k : ℕ) :
    (1 : ℝ) / 2 ≤ harmonicMass (DyadicShell k) := by
  have hterm : ∀ n ∈ DyadicShell k,
      (((2 ^ (k + 1) : ℕ) : ℝ))⁻¹ ≤ (n : ℝ)⁻¹ := by
    intro n hn
    have hm := Finset.mem_Ico.mp hn
    have hnpos_nat : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos k) hm.1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hnpos_nat
    have htop : (n : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast (Nat.le_of_lt hm.2)
    simpa [one_div] using one_div_le_one_div_of_le hnpos htop
  calc
    (1 : ℝ) / 2
        = Finset.sum (DyadicShell k) (fun _n => (((2 ^ (k + 1) : ℕ) : ℝ))⁻¹) := by
          rw [Finset.sum_const, nsmul_eq_mul, dyadicShell_card]
          have hp : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
          rw [pow_succ]
          norm_num
          field_simp
    _ ≤ harmonicMass (DyadicShell k) := by
      exact Finset.sum_le_sum hterm

theorem harmonicMass_pow_prefix_upper (b : ℕ) :
    harmonicMass (Finset.Ico 1 (2 ^ b)) ≤ (b : ℝ) := by
  induction b with
  | zero => simp [harmonicMass]
  | succ b ih =>
      have hpowpos : 0 < 2 ^ b := Nat.two_pow_pos b
      have h1 : 1 ≤ 2 ^ b := by omega
      have hp : 2 ^ b ≤ 2 ^ (b + 1) := by
        rw [pow_succ]
        omega
      have hd : Disjoint (Finset.Ico 1 (2 ^ b)) (DyadicShell b) := by
        apply Finset.disjoint_left.mpr
        intro n hn hs
        have hn' := Finset.mem_Ico.mp hn
        have hs' := Finset.mem_Ico.mp hs
        omega
      have hsplit :
          harmonicMass (Finset.Ico 1 (2 ^ (b + 1))) =
            harmonicMass (Finset.Ico 1 (2 ^ b)) + harmonicMass (DyadicShell b) := by
        rw [← Finset.Ico_union_Ico_eq_Ico h1 hp]
        simpa [DyadicShell] using harmonicMass_union hd
      rw [hsplit]
      have hu := dyadicShell_harmonic_upper b
      norm_num at *
      nlinarith

theorem harmonicMass_pow_span_lower (a d : ℕ) :
    ((d : ℝ) / 2) ≤ harmonicMass (Finset.Ico (2 ^ a) (2 ^ (a + d))) := by
  induction d with
  | zero => simp [harmonicMass]
  | succ d ih =>
      have hleft : 2 ^ a ≤ 2 ^ (a + d) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_add_right a d)
      have hright : 2 ^ (a + d) ≤ 2 ^ (a + d + 1) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_succ (a + d))
      have hdj : Disjoint
          (Finset.Ico (2 ^ a) (2 ^ (a + d)))
          (DyadicShell (a + d)) := by
        apply Finset.disjoint_left.mpr
        intro n hn hs
        have hn' := Finset.mem_Ico.mp hn
        have hs' := Finset.mem_Ico.mp hs
        omega
      have hsplit :
          harmonicMass (Finset.Ico (2 ^ a) (2 ^ (a + (d + 1)))) =
            harmonicMass (Finset.Ico (2 ^ a) (2 ^ (a + d))) +
              harmonicMass (DyadicShell (a + d)) := by
        have hexp : a + (d + 1) = a + d + 1 := by omega
        rw [hexp]
        rw [← Finset.Ico_union_Ico_eq_Ico hleft hright]
        simpa [DyadicShell] using harmonicMass_union hdj
      rw [hsplit]
      have hl := dyadicShell_harmonic_lower (a + d)
      norm_num at *
      nlinarith

/-! ============================================================
    Harmonic old/current ratio (SD5)
    ============================================================ -/

theorem harmonic_prefix_upper_next
    (X : ℕ → ℕ)
    (hrec : ∀ j, X (j + 1) = 2 ^ X j)
    (j : ℕ) :
    harmonicMass (Finset.Ico 1 (X (j + 1))) ≤ (X j : ℝ) := by
  rw [hrec j]
  exact harmonicMass_pow_prefix_upper (X j)

theorem harmonic_block_lower_succ
    (X : ℕ → ℕ)
    (hX0 : 4 ≤ X 0)
    (hrec : ∀ j, X (j + 1) = 2 ^ X j)
    (j : ℕ) :
    (((X (j + 1) - X j : ℕ) : ℝ) / 2) ≤
      harmonicMass (Block X (j + 1)) := by
  have hle : X j ≤ X (j + 1) := (scale_lt_next X hX0 hrec j).le
  have hadd : X j + (X (j + 1) - X j) = X (j + 1) := Nat.add_sub_of_le hle
  have h := harmonicMass_pow_span_lower (X j) (X (j + 1) - X j)
  rw [hadd] at h
  simpa [Block, hrec j, hrec (j + 1)] using h

theorem harmonic_prefix_block_ratio_bound
    (X : ℕ → ℕ)
    (hX0 : 4 ≤ X 0)
    (hrec : ∀ j, X (j + 1) = 2 ^ X j)
    (j : ℕ) :
    harmonicMass (Finset.Ico 1 (X (j + 1))) /
        harmonicMass (Block X (j + 1))
      ≤ 2 / ((X j : ℝ) - 1) := by
  let O := harmonicMass (Finset.Ico 1 (X (j + 1)))
  let C := harmonicMass (Block X (j + 1))
  let x : ℝ := X j
  let y : ℝ := X (j + 1)
  have hO : O ≤ x := by
    dsimp [O, x]
    exact harmonic_prefix_upper_next X hrec j
  have hO0 : 0 ≤ O := by dsimp [O]; exact harmonicMass_nonneg _
  have hlower : (y - x) / 2 ≤ C := by
    dsimp [C, x, y]
    have hle : X j ≤ X (j + 1) := (scale_lt_next X hX0 hrec j).le
    simpa [Nat.cast_sub hle] using harmonic_block_lower_succ X hX0 hrec j
  have hxy : x < y := by
    dsimp [x, y]
    exact_mod_cast scale_lt_next X hX0 hrec j
  have hC : 0 < C := by
    have : 0 < (y - x) / 2 := by nlinarith
    exact lt_of_lt_of_le this hlower
  have hx4 : 4 ≤ x := by
    dsimp [x]
    exact_mod_cast scale_four_le X hX0 hrec j
  have hx1 : 0 < x - 1 := by nlinarith
  have hsquare : x ^ 2 ≤ y := by
    dsimp [x, y]
    exact_mod_cast scale_square_le_next X hX0 hrec j
  change O / C ≤ 2 / (x - 1)
  rw [div_le_div_iff₀ hC hx1]
  have h1 : O * (x - 1) ≤ x * (x - 1) :=
    mul_le_mul_of_nonneg_right hO (by nlinarith)
  have h2 : x * (x - 1) ≤ y - x := by nlinarith
  have h3 : y - x ≤ 2 * C := by nlinarith [hlower]
  exact h1.trans (h2.trans h3)

theorem previousHarmonicRatio_nonneg (X : ℕ → ℕ) (j : ℕ) :
    0 ≤ previousHarmonicRatio X j := by
  unfold previousHarmonicRatio
  exact div_nonneg (harmonicMass_nonneg _) (harmonicMass_nonneg _)

theorem previousHarmonicRatio_bound_succ
    (X : ℕ → ℕ)
    (hX0 : 4 ≤ X 0)
    (hrec : ∀ j, X (j + 1) = 2 ^ X j)
    (j : ℕ) :
    previousHarmonicRatio X (j + 1) ≤ 2 / ((X j : ℝ) - 1) := by
  have hmono := scale_strictMono X hX0 hrec
  rw [previousHarmonicRatio, previousBlocks_eq_Ico X hmono (j + 1)]
  have hsub : Finset.Ico (X 0) (X (j + 1)) ⊆ Finset.Ico 1 (X (j + 1)) := by
    intro n hn
    have h := Finset.mem_Ico.mp hn
    apply Finset.mem_Ico.mpr
    constructor
    · have hx0 : 1 ≤ X 0 := by omega
      exact le_trans hx0 h.1
    · exact h.2
  have hmass := harmonicMass_mono hsub
  have hcur : 0 < harmonicMass (Block X (j + 1)) := by
    have hl := harmonic_block_lower_succ X hX0 hrec j
    have hd : 0 < ((X (j + 1) - X j : ℕ) : ℝ) / 2 := by
      have : 0 < X (j + 1) - X j := Nat.sub_pos_of_lt (scale_lt_next X hX0 hrec j)
      positivity
    exact lt_of_lt_of_le hd hl
  have hratio :
      harmonicMass (Finset.Ico (X 0) (X (j + 1))) /
          harmonicMass (Block X (j + 1))
        ≤
      harmonicMass (Finset.Ico 1 (X (j + 1))) /
          harmonicMass (Block X (j + 1)) := by
    exact div_le_div_of_nonneg_right hmass (le_of_lt hcur)
  exact hratio.trans (harmonic_prefix_block_ratio_bound X hX0 hrec j)

theorem previousHarmonicRatio_bound_index_succ
    (X : ℕ → ℕ)
    (hX0 : 4 ≤ X 0)
    (hrec : ∀ j, X (j + 1) = 2 ^ X j)
    (j : ℕ) :
    previousHarmonicRatio X (j + 1) ≤ 2 / ((j : ℝ) + 3) := by
  have hmain := previousHarmonicRatio_bound_succ X hX0 hrec j
  have hs : (j : ℝ) + 4 ≤ X j := by
    exact_mod_cast index_add_four_le_scale X hX0 hrec j
  have hden : (j : ℝ) + 3 ≤ (X j : ℝ) - 1 := by nlinarith
  have hp : 0 < (j : ℝ) + 3 := by positivity
  have hinv := one_div_le_one_div_of_le hp hden
  calc
    previousHarmonicRatio X (j + 1)
        ≤ 2 / ((X j : ℝ) - 1) := hmain
    _ = 2 * (1 / ((X j : ℝ) - 1)) := by ring
    _ ≤ 2 * (1 / ((j : ℝ) + 3)) := by
      exact mul_le_mul_of_nonneg_left hinv (by norm_num)
    _ = 2 / ((j : ℝ) + 3) := by ring

theorem previousHarmonicRatio_bound_index
    (X : ℕ → ℕ)
    (hX0 : 4 ≤ X 0)
    (hrec : ∀ j, X (j + 1) = 2 ^ X j)
    (j : ℕ)
    (hj : 1 ≤ j) :
    previousHarmonicRatio X j ≤ 2 / ((j : ℝ) + 2) := by
  cases j with
  | zero => omega
  | succ k =>
      have h := previousHarmonicRatio_bound_index_succ X hX0 hrec k
      convert h using 1 <;> norm_num <;> ring

/-! ============================================================
    Abstract localization and interval splits
    ============================================================ -/

theorem convex_localization
    {lam p q : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    |lam * p + (1 - lam) * q - q| ≤ lam := by
  have hpq : |p - q| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have halg : lam * p + (1 - lam) * q - q = lam * (p - q) := by
    ring
  rw [halg, abs_mul, abs_of_nonneg hlam0]
  calc
    lam * |p - q| ≤ lam * 1 := mul_le_mul_of_nonneg_left hpq hlam0
    _ = lam := by ring

theorem density_localization
    {O C o c : ℝ}
    (hO : 0 < O) (hC : 0 < C)
    (ho0 : 0 ≤ o) (hoO : o ≤ O)
    (hc0 : 0 ≤ c) (hcC : c ≤ C) :
    |(o + c) / (O + C) - c / C| ≤ O / (O + C) := by
  have hsum : 0 < O + C := add_pos hO hC
  let lam := O / (O + C)
  let p := o / O
  let q := c / C
  have hlam0 : 0 ≤ lam := by dsimp [lam]; positivity
  have hlam1 : lam ≤ 1 := by
    dsimp [lam]
    apply (div_le_iff₀ hsum).2
    linarith
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := by
    dsimp [p]
    apply (div_le_iff₀ hO).2
    simpa using hoO
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 := by
    dsimp [q]
    apply (div_le_iff₀ hC).2
    simpa using hcC
  have hsplit :
      (o + c) / (O + C) = lam * p + (1 - lam) * q := by
    dsimp [lam, p, q]
    field_simp [ne_of_gt hO, ne_of_gt hC, ne_of_gt hsum] <;> ring
  rw [hsplit]
  exact convex_localization hlam0 hlam1 hp0 hp1 hq0 hq1

theorem range_union_block
    (X : ℕ → ℕ)
    (hmono : StrictMono X)
    (j : ℕ) :
    Finset.range (X (j + 1)) = Finset.range (X j) ∪ Block X j := by
  ext n
  constructor
  · intro hn
    have hnlt : n < X (j + 1) := by simpa using hn
    by_cases hleft : n < X j
    · simp [hleft]
    · have hge : X j ≤ n := Nat.le_of_not_gt hleft
      simp [Block, hleft, hge, hnlt]
  · intro hn
    have hstep : X j ≤ X (j + 1) := (hmono (Nat.lt_succ_self j)).le
    simp only [Finset.mem_union, Finset.mem_range, mem_block] at hn ⊢
    rcases hn with hleft | hright
    · exact lt_of_lt_of_le hleft hstep
    · exact hright.2

theorem range_disjoint_block
    (X : ℕ → ℕ) (j : ℕ) :
    Disjoint (Finset.range (X j)) (Block X j) := by
  apply Finset.disjoint_left.mpr
  intro n hn hb
  simp [Block] at hn hb
  omega

theorem positive_prefix_union_block
    (X : ℕ → ℕ)
    (hmono : StrictMono X)
    (h1 : 1 ≤ X 0)
    (j : ℕ) :
    Finset.Ico 1 (X (j + 1)) = Finset.Ico 1 (X j) ∪ Block X j := by
  ext n
  have hlow : 1 ≤ X j := le_trans h1 (hmono.monotone (Nat.zero_le j))
  have hstep : X j ≤ X (j + 1) := (hmono (Nat.lt_succ_self j)).le
  constructor
  · intro hn
    have hp : 1 ≤ n ∧ n < X (j + 1) := Finset.mem_Ico.mp hn
    by_cases hleft : n < X j
    · apply Finset.mem_union_left
      exact Finset.mem_Ico.mpr ⟨hp.1, hleft⟩
    · apply Finset.mem_union_right
      exact mem_block.mpr ⟨Nat.le_of_not_gt hleft, hp.2⟩
  · intro hn
    rcases Finset.mem_union.mp hn with hleft | hright
    · have hp := Finset.mem_Ico.mp hleft
      exact Finset.mem_Ico.mpr ⟨hp.1, lt_of_lt_of_le hp.2 hstep⟩
    · have hb := mem_block.mp hright
      exact Finset.mem_Ico.mpr ⟨le_trans hlow hb.1, hb.2⟩

theorem positive_prefix_disjoint_block
    (X : ℕ → ℕ) (j : ℕ) :
    Disjoint (Finset.Ico 1 (X j)) (Block X j) := by
  apply Finset.disjoint_left.mpr
  intro n hn hb
  simp [Block] at hn hb
  omega

/-! ============================================================
    Counting localization (SD4)
    ============================================================ -/

theorem countingDensity_union_localization
    (A : Set ℕ) {s t : Finset ℕ}
    (hdis : Disjoint s t)
    (hs : 0 < s.card)
    (ht : 0 < t.card) :
    |countingDensity A (s ∪ t) - countingDensity A t|
      ≤ (s.card : ℝ) / ((s ∪ t).card : ℝ) := by
  have hO : (0 : ℝ) < s.card := by exact_mod_cast hs
  have hC : (0 : ℝ) < t.card := by exact_mod_cast ht
  have ho0 := countMass_nonneg A s
  have hoO := countMass_le_card A s
  have hc0 := countMass_nonneg A t
  have hcC := countMass_le_card A t
  have hloc := density_localization hO hC ho0 hoO hc0 hcC
  rw [countingDensity, countingDensity]
  rw [countMass_union A hdis]
  rw [Finset.card_union_of_disjoint hdis]
  norm_num at hloc ⊢
  exact hloc

theorem counting_localization_bound_scale
    (X : ℕ → ℕ)
    (hX0 : 4 ≤ X 0)
    (hrec : ∀ j, X (j + 1) = 2 ^ X j)
    (A : Set ℕ)
    (j : ℕ) :
    |globalCountingDensity X A j - blockCountingDensity X A j|
      ≤ (X j : ℝ) / X (j + 1) := by
  have hmono := scale_strictMono X hX0 hrec
  have hs : 0 < (Finset.range (X j)).card := by
    simp
    exact lt_of_lt_of_le (by norm_num : 0 < 4) (scale_four_le X hX0 hrec j)
  have ht : 0 < (Block X j).card := by
    rw [block_card]
    exact Nat.sub_pos_of_lt (scale_lt_next X hX0 hrec j)
  have hloc := countingDensity_union_localization
    A (range_disjoint_block X j) hs ht
  rw [← range_union_block X hmono j] at hloc
  simpa [globalCountingDensity, blockCountingDensity] using hloc

theorem counting_localization_bound_index
    (X : ℕ → ℕ)
    (hX0 : 4 ≤ X 0)
    (hrec : ∀ j, X (j + 1) = 2 ^ X j)
    (A : Set ℕ)
    (j : ℕ) :
    |globalCountingDensity X A j - blockCountingDensity X A j|
      ≤ 1 / ((j : ℝ) + 4) := by
  have hmain := counting_localization_bound_scale X hX0 hrec A j
  have hx : (0 : ℝ) < X j := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 4) (scale_four_le X hX0 hrec j)
  have hy : (0 : ℝ) < X (j + 1) := by
    have h4 := scale_four_le X hX0 hrec (j + 1)
    exact_mod_cast (show 0 < X (j + 1) by omega)
  have hsquare : ((X j : ℝ) ^ 2) ≤ X (j + 1) := by
    exact_mod_cast scale_square_le_next X hX0 hrec j
  have hratio : (X j : ℝ) / X (j + 1) ≤ 1 / X j := by
    rw [div_le_div_iff₀ hy hx]
    nlinarith
  have hidx : (j : ℝ) + 4 ≤ X j := by
    exact_mod_cast index_add_four_le_scale X hX0 hrec j
  have hpos : 0 < (j : ℝ) + 4 := by positivity
  have hinv := one_div_le_one_div_of_le hpos hidx
  exact hmain.trans (hratio.trans hinv)

/-! ============================================================
    Harmonic localization (SD6)
    ============================================================ -/

theorem harmonicDensity_union_localization
    (A : Set ℕ) {s t : Finset ℕ}
    (hdis : Disjoint s t)
    (hs : 0 < harmonicMass s)
    (ht : 0 < harmonicMass t) :
    |harmonicDensity A (s ∪ t) - harmonicDensity A t|
      ≤ harmonicMass s / (harmonicMass s + harmonicMass t) := by
  have ho0 := restrictedHarmonicMass_nonneg A s
  have hoO := restrictedHarmonicMass_le A s
  have hc0 := restrictedHarmonicMass_nonneg A t
  have hcC := restrictedHarmonicMass_le A t
  have hloc := density_localization hs ht ho0 hoO hc0 hcC
  rw [harmonicDensity, harmonicDensity]
  rw [restrictedHarmonicMass_union A hdis, harmonicMass_union hdis]
  exact hloc

theorem harmonic_localization_bound_succ
    (X : ℕ → ℕ)
    (hX0 : 4 ≤ X 0)
    (hrec : ∀ j, X (j + 1) = 2 ^ X j)
    (A : Set ℕ)
    (j : ℕ) :
    |globalHarmonicDensity X A (j + 1) - blockHarmonicDensity X A (j + 1)|
      ≤ 2 / ((X j : ℝ) - 1) := by
  have hmono := scale_strictMono X hX0 hrec
  have h1 : 1 ≤ X 0 := by omega
  let s := Finset.Ico 1 (X (j + 1))
  let t := Block X (j + 1)
  have hdis : Disjoint s t := by
    dsimp [s, t]
    exact positive_prefix_disjoint_block X (j + 1)
  have hspos : 0 < harmonicMass s := by
    have hmem : 1 ∈ s := by
      dsimp [s]
      apply Finset.mem_Ico.mpr
      constructor
      · exact le_rfl
      · have h4 := scale_four_le X hX0 hrec (j + 1)
        omega
    have hsub : ({1} : Finset ℕ) ⊆ s := by
      intro n hn
      have hn1 : n = 1 := by simpa using hn
      simpa [hn1] using hmem
    have hle := harmonicMass_mono hsub
    have hone : harmonicMass ({1} : Finset ℕ) = 1 := by
      simp [harmonicMass]
    rw [hone] at hle
    linarith
  have htpos : 0 < harmonicMass t := by
    dsimp [t]
    have hl := harmonic_block_lower_succ X hX0 hrec j
    have hd : 0 < ((X (j + 1) - X j : ℕ) : ℝ) / 2 := by
      have hp : 0 < X (j + 1) - X j := Nat.sub_pos_of_lt (scale_lt_next X hX0 hrec j)
      positivity
    exact lt_of_lt_of_le hd hl
  have hloc := harmonicDensity_union_localization A hdis hspos htpos
  have hunion : Finset.Ico 1 (X (j + 2)) = s ∪ t := by
    dsimp [s, t]
    simpa [Nat.add_assoc] using
      positive_prefix_union_block X hmono h1 (j + 1)
  rw [← hunion] at hloc
  have hweight : harmonicMass s / (harmonicMass s + harmonicMass t)
      ≤ harmonicMass s / harmonicMass t := by
    have hs0 : 0 ≤ harmonicMass s := harmonicMass_nonneg _
    have hinv := one_div_le_one_div_of_le htpos (by linarith [harmonicMass_nonneg s] :
      harmonicMass t ≤ harmonicMass s + harmonicMass t)
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv hs0
  have hratio : harmonicMass s / harmonicMass t ≤ 2 / ((X j : ℝ) - 1) := by
    dsimp [s, t]
    exact harmonic_prefix_block_ratio_bound X hX0 hrec j
  simpa [globalHarmonicDensity, blockHarmonicDensity] using hloc.trans (hweight.trans hratio)

theorem harmonic_localization_bound_index_succ
    (X : ℕ → ℕ)
    (hX0 : 4 ≤ X 0)
    (hrec : ∀ j, X (j + 1) = 2 ^ X j)
    (A : Set ℕ)
    (j : ℕ) :
    |globalHarmonicDensity X A (j + 1) - blockHarmonicDensity X A (j + 1)|
      ≤ 2 / ((j : ℝ) + 3) := by
  have hmain := harmonic_localization_bound_succ X hX0 hrec A j
  have hs : (j : ℝ) + 4 ≤ X j := by
    exact_mod_cast index_add_four_le_scale X hX0 hrec j
  have hden : (j : ℝ) + 3 ≤ (X j : ℝ) - 1 := by nlinarith
  have hp : 0 < (j : ℝ) + 3 := by positivity
  have hinv := one_div_le_one_div_of_le hp hden
  calc
    |globalHarmonicDensity X A (j + 1) - blockHarmonicDensity X A (j + 1)|
        ≤ 2 / ((X j : ℝ) - 1) := hmain
    _ = 2 * (1 / ((X j : ℝ) - 1)) := by ring
    _ ≤ 2 * (1 / ((j : ℝ) + 3)) := by
      exact mul_le_mul_of_nonneg_left hinv (by norm_num)
    _ = 2 / ((j : ℝ) + 3) := by ring

theorem harmonic_localization_bound_index
    (X : ℕ → ℕ)
    (hX0 : 4 ≤ X 0)
    (hrec : ∀ j, X (j + 1) = 2 ^ X j)
    (A : Set ℕ)
    (j : ℕ)
    (hj : 1 ≤ j) :
    |globalHarmonicDensity X A j - blockHarmonicDensity X A j|
      ≤ 2 / ((j : ℝ) + 2) := by
  cases j with
  | zero => omega
  | succ k =>
      have h := harmonic_localization_bound_index_succ X hX0 hrec A k
      convert h using 1 <;> norm_num <;> ring

/-! ============================================================
    Scalar tail helper and final limits
    ============================================================ -/

theorem eventually_const_div_nat_add_lt
    (K : ℝ) (hK : 0 < K) (c : ℕ) (hc : 0 < c) :
    ∀ ε : ℝ, 0 < ε →
      ∃ J : ℕ, ∀ j ≥ J, K / ((j : ℝ) + c) < ε := by
  intro ε hε
  obtain ⟨J, hJ⟩ := exists_nat_gt (K / ε)
  refine ⟨J, ?_⟩
  intro j hj
  have hJj : (J : ℝ) ≤ j := by exact_mod_cast hj
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hKJ : K < (J : ℝ) * ε := by
    have := (div_lt_iff₀ hε).mp hJ
    nlinarith
  have hden : 0 < (j : ℝ) + c := by positivity
  apply (div_lt_iff₀ hden).2
  nlinarith

theorem counting_old_mass_vanishes
    (X : ℕ → ℕ)
    (hX0 : 4 ≤ X 0)
    (hrec : ∀ j, X (j + 1) = 2 ^ X j) :
    Tendsto (fun j => previousCountingRatio X j) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨J, hJ⟩ := eventually_const_div_nat_add_lt 1 (by norm_num) 3 (by norm_num) ε hε
  refine ⟨J, ?_⟩
  intro j hj
  have h0 := previousCountingRatio_nonneg X j
  have hb := previousCountingRatio_bound_index X hX0 hrec j
  have hs := hJ j hj
  rw [Real.dist_0_eq_abs, abs_of_nonneg h0]
  exact lt_of_le_of_lt hb hs

theorem counting_localizes_uniformly
    (X : ℕ → ℕ)
    (hX0 : 4 ≤ X 0)
    (hrec : ∀ j, X (j + 1) = 2 ^ X j) :
    UniformlyVanishes
      (fun j (A : Set ℕ) => globalCountingDensity X A j - blockCountingDensity X A j) := by
  intro ε hε
  obtain ⟨J, hJ⟩ := eventually_const_div_nat_add_lt 1 (by norm_num) 4 (by norm_num) ε hε
  refine ⟨J, ?_⟩
  intro j hj A
  exact lt_of_le_of_lt (counting_localization_bound_index X hX0 hrec A j) (hJ j hj)

theorem harmonic_old_mass_vanishes
    (X : ℕ → ℕ)
    (hX0 : 4 ≤ X 0)
    (hrec : ∀ j, X (j + 1) = 2 ^ X j) :
    Tendsto (fun j => previousHarmonicRatio X j) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨J0, hJ0⟩ := eventually_const_div_nat_add_lt 2 (by norm_num) 2 (by norm_num) ε hε
  let J := max 1 J0
  refine ⟨J, ?_⟩
  intro j hj
  have hj1 : 1 ≤ j := le_trans (le_max_left 1 J0) hj
  have hj0 : J0 ≤ j := le_trans (le_max_right 1 J0) hj
  have h0 := previousHarmonicRatio_nonneg X j
  have hb := previousHarmonicRatio_bound_index X hX0 hrec j hj1
  have hs := hJ0 j hj0
  rw [Real.dist_0_eq_abs, abs_of_nonneg h0]
  exact lt_of_le_of_lt hb hs

theorem harmonic_localizes_uniformly
    (X : ℕ → ℕ)
    (hX0 : 4 ≤ X 0)
    (hrec : ∀ j, X (j + 1) = 2 ^ X j) :
    UniformlyVanishes
      (fun j (A : Set ℕ) => globalHarmonicDensity X A j - blockHarmonicDensity X A j) := by
  intro ε hε
  obtain ⟨J0, hJ0⟩ := eventually_const_div_nat_add_lt 2 (by norm_num) 2 (by norm_num) ε hε
  let J := max 1 J0
  refine ⟨J, ?_⟩
  intro j hj A
  have hj1 : 1 ≤ j := le_trans (le_max_left 1 J0) hj
  have hj0 : J0 ≤ j := le_trans (le_max_right 1 J0) hj
  exact lt_of_le_of_lt (harmonic_localization_bound_index X hX0 hrec A j hj1) (hJ0 j hj0)

/-! ============================================================
    Public fine-layer exports used by SuperdyadicAnchor.lean
    ============================================================ -/

theorem superdyadic_partition
    (X : ℕ → ℕ)
    (hX0 : 4 ≤ X 0)
    (hrec : ∀ j, X (j + 1) = 2 ^ X j) :
    ∀ j, PreviousBlocks X j = Finset.Ico (X 0) (X j) := by
  intro j
  exact previousBlocks_eq_Ico X (scale_strictMono X hX0 hrec) j

theorem superdyadic_blocks_disjoint
    (X : ℕ → ℕ)
    (hX0 : 4 ≤ X 0)
    (hrec : ∀ j, X (j + 1) = 2 ^ X j) :
    ∀ ⦃i k : ℕ⦄, i ≠ k → Disjoint (Block X i) (Block X k) := by
  intro i k hik
  exact blocks_disjoint X (scale_strictMono X hX0 hrec) hik

end Superdyadic
