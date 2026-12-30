import CollatzReciprocal20.Spine.Local

/-!
# From a bound on finite bands to bounded reciprocal weight

The bands have dyadic shell endpoints. Each shell is charged once and
the sum over the bands is bounded by an elementary telescoping estimate.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace CollatzRS20

open ConditionalClosure Finset
open scoped BigOperators

/-- The counting estimate needed only up to the end of each finite band. -/
def BandBound : Prop :=
  ∃ (C : ℝ) (J : ℕ), 0 ≤ C ∧ ∀ j ≥ J, ∀ X : ℕ,
    X ≤ 2 ^ (2 * 2 ^ (50000 * (j + 1))) →
    ((survivors j X).card : ℝ) * (2 : ℝ) ^ (50001 * j) ≤ C * X

private def bandIndex (j : ℕ) : ℕ := 2 * 2 ^ (50000 * j)

private noncomputable def terminalWeight (k : ℕ) : ℝ :=
  logWeight Exceptional20 (2 ^ k - 1)

private theorem terminal_weight_mono {X Y : ℕ} (hXY : X ≤ Y) :
    logWeight Exceptional20 X ≤ logWeight Exceptional20 Y := by
  classical
  unfold logWeight
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨h1, h2.trans hXY⟩
  · intro n _ _
    split_ifs <;> positivity

private theorem terminal_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  rw [Real.log_inv, ← one_div] at h
  linarith

/-- The left endpoint of the band already guarantees the integer threshold. -/
private theorem terminal_threshold {j k n : ℕ} (hjk : bandIndex j ≤ k)
    (hkn : 2 ^ k ≤ n) : threshold j ≤ ⌊(Real.log (n : ℝ)) ^ 20⌋₊ := by
  have hp : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast hkn
  have hlog := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ k) hp
  rw [Real.log_pow] at hlog
  have hk : 2 * (2 : ℝ) ^ (50000 * j) ≤ (k : ℝ) := by
    unfold bandIndex at hjk
    exact_mod_cast hjk
  have hlo : (2 : ℝ) ^ (50000 * j) ≤ Real.log (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left terminal_log_two
      (by positivity : (0 : ℝ) ≤ (k : ℝ))
    linarith
  have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 ^ (50000 * j)) hlo 20
  rw [← pow_mul, show (50000 * j) * 20 = 1000000 * j by omega] at hpow
  apply Nat.le_floor
  unfold threshold
  push_cast
  exact hpow

/-- Adding the half-open shell [2^k, 2^(k+1)) incurs at most its survivor
count divided by 2^k. -/
private theorem terminal_increment {j k : ℕ} (hjk : bandIndex j ≤ k) :
    terminalWeight (k + 1) ≤ terminalWeight k +
      ((survivors j (2 ^ (k + 1))).card : ℝ) / (2 : ℝ) ^ k := by
  classical
  let lo := Finset.Icc 1 ((2 : ℕ) ^ k - 1)
  let hi := Finset.Icc 1 ((2 : ℕ) ^ (k + 1) - 1)
  let f : ℕ → ℝ := fun n => if Exceptional20 n then (n : ℝ)⁻¹ else 0
  let A := (hi \ lo).filter Exceptional20
  have hsub : lo ⊆ hi := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
    have hpow : (2 : ℕ) ^ k ≤ 2 ^ (k + 1) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ k)
    exact Finset.mem_Icc.mpr ⟨h1, Nat.le_trans h2 (Nat.sub_le_sub_right hpow 1)⟩
  have hsplit : terminalWeight (k + 1) =
      terminalWeight k + ∑ n ∈ A, (n : ℝ)⁻¹ := by
    change (∑ n ∈ hi, f n) = (∑ n ∈ lo, f n) + ∑ n ∈ A, (n : ℝ)⁻¹
    dsimp only [A]
    rw [add_comm, Finset.sum_filter]
    exact (Finset.sum_sdiff hsub (f := f)).symm
  have hmem (n : ℕ) (hn : n ∈ A) :
      2 ^ k ≤ n ∧ n ∈ survivors j (2 ^ (k + 1)) := by
    obtain ⟨hn', he⟩ := Finset.mem_filter.mp hn
    obtain ⟨hh, hl⟩ := Finset.mem_sdiff.mp hn'
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hh
    have hkn : 2 ^ k ≤ n := by
      by_contra! hlt
      exact hl (Finset.mem_Icc.mpr ⟨h1, by omega⟩)
    have htail : OrbitTail (threshold j) n :=
      ⟨he.2.1, fun t => lt_of_le_of_lt (terminal_threshold hjk hkn) (he.2.2 t)⟩
    exact ⟨hkn, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨h1, h2.trans (Nat.sub_le _ _)⟩, htail⟩⟩
  have hcard : A.card ≤ (survivors j (2 ^ (k + 1))).card := by
    apply Finset.card_le_card
    intro n hn
    exact (hmem n hn).2
  rw [hsplit]
  refine add_le_add le_rfl ?_
  calc
    (∑ n ∈ A, (n : ℝ)⁻¹) ≤ ∑ _n ∈ A, ((2 : ℝ) ^ k)⁻¹ := by
      apply Finset.sum_le_sum
      intro n hn
      have hkn : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast (hmem n hn).1
      simpa only [one_div] using
        one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 2 ^ k) hkn
    _ = (A.card : ℝ) / (2 : ℝ) ^ k := by
      rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

private theorem terminal_shell {j k : ℕ} {C : ℝ} (hjk : bandIndex j ≤ k)
    (hc : ((survivors j (2 ^ (k + 1))).card : ℝ) * (2 : ℝ) ^ (50001 * j) ≤
      C * (((2 : ℕ) ^ (k + 1)) : ℝ)) :
    terminalWeight (k + 1) ≤ terminalWeight k + 2 * C / (2 : ℝ) ^ (50001 * j) := by
  refine (terminal_increment hjk).trans (add_le_add le_rfl ?_)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast at hc
  rw [pow_succ (2 : ℝ) k] at hc
  exact hc.trans (le_of_eq (by ring))

private theorem terminal_factor (C a b c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    2 * (a * b) * (2 * C / (a * c)) = 4 * C * b / c := by
  field_simp <;> ring

private theorem terminal_band {j : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ X : ℕ, X ≤ 2 ^ bandIndex (j + 1) →
      ((survivors j X).card : ℝ) * (2 : ℝ) ^ (50001 * j) ≤ C * X) :
    terminalWeight (bandIndex (j + 1)) ≤ terminalWeight (bandIndex j) +
      (4 * C * (2 : ℝ) ^ 50000) / (2 : ℝ) ^ j := by
  have steps : ∀ k ≥ bandIndex j, k ≤ bandIndex (j + 1) →
      terminalWeight k ≤ terminalWeight (bandIndex j) +
        (k : ℝ) * (2 * C / (2 : ℝ) ^ (50001 * j)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      exact le_add_of_nonneg_right (by positivity)
    | succ k hk ih =>
      intro he
      have hpow : (2 : ℕ) ^ (k + 1) ≤ 2 ^ bandIndex (j + 1) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) he
      have hstep := terminal_shell hk (hc _ hpow)
      have hprev := ih (Nat.le_trans (Nat.le_succ _) he)
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact hstep.trans (add_le_add hprev le_rfl)
  have horder : bandIndex j ≤ bandIndex (j + 1) := by
    unfold bandIndex
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have hfactor :
      (bandIndex (j + 1) : ℝ) * (2 * C / (2 : ℝ) ^ (50001 * j)) =
        4 * C * (2 : ℝ) ^ 50000 / (2 : ℝ) ^ j := by
    unfold bandIndex
    push_cast
    rw [show 50000 * (j + 1) = 50000 * j + 50000 by omega,
        show 50001 * j = 50000 * j + j by omega, pow_add, pow_add]
    exact terminal_factor _ _ _ _ (by positivity) (by positivity)
  rw [← hfactor]
  exact steps _ horder le_rfl

private theorem terminal_telescope {u v D : ℝ} {j : ℕ}
    (h : v ≤ u + D / (2 : ℝ) ^ j) :
    v + 2 * D / (2 : ℝ) ^ (j + 1) ≤ u + 2 * D / (2 : ℝ) ^ j := by
  have hhalf : 2 * D / (2 : ℝ) ^ (j + 1) = D / (2 : ℝ) ^ j := by
    rw [pow_succ]
    field_simp <;> ring
  have htwice : 2 * D / (2 : ℝ) ^ j = D / (2 : ℝ) ^ j + D / (2 : ℝ) ^ j := by
    ring
  rw [hhalf, htwice, ← add_assoc]
  exact add_le_add h le_rfl

private theorem terminal_pow_gt (m : ℕ) : m < 2 ^ m := by
  induction m with
  | zero => decide
  | succ m ih => rw [pow_succ]; omega

/-- Every cutoff is covered by a finite number of bands. The remaining
geometric allowance pays for all subsequent shells. -/
theorem summability_of_bands (h : BandBound) :
    ConditionalClosure.COLLATZ_RECIPROCAL_SUMMABILITY_20 := by
  obtain ⟨C, J, hC, hc⟩ := h
  let D : ℝ := 4 * C * (2 : ℝ) ^ 50000
  let P : ℕ → ℝ := fun j =>
    terminalWeight (bandIndex j) + 2 * D / (2 : ℝ) ^ j
  have hD : 0 ≤ D := by unfold D; positivity
  have hstep : ∀ j ≥ J, P (j + 1) ≤ P j := by
    intro j hj
    exact terminal_telescope (j := j) (D := D) (terminal_band hC (hc j hj))
  have hbound (m : ℕ) : P (J + m) ≤ P J := by
    induction m with
    | zero => exact le_rfl
    | succ m ih => exact (hstep (J + m) (by omega)).trans ih
  refine ⟨P J, ?_⟩
  intro X
  have hindex : X ≤ bandIndex (J + X) := by
    unfold bandIndex
    have hg := terminal_pow_gt (50000 * (J + X))
    omega
  have hcut : X ≤ 2 ^ bandIndex (J + X) - 1 := by
    have hg := terminal_pow_gt (bandIndex (J + X))
    omega
  calc
    logWeight Exceptional20 X ≤ terminalWeight (bandIndex (J + X)) :=
      terminal_weight_mono hcut
    _ ≤ P (J + X) := le_add_of_nonneg_right
      (by positivity : (0 : ℝ) ≤ 2 * D / (2 : ℝ) ^ (J + X))
    _ ≤ P J := hbound X

end CollatzRS20
