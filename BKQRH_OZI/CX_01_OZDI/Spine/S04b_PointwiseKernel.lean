import CX_01_OZDI.Spine.S04a_GenericEstimate

namespace CX01OZDI

-- R9: integer-square separation, in zero-based indexing.
theorem square_gap (n N : ℕ) (hne : n ≠ N) :
    (n + 1)^2 ≤ (N + 2) * ((n + 1)^2 - (N + 1)^2 + ((N + 1)^2 - (n + 1)^2)) := by
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 : n + 1 ≤ N := by omega
    have h2 : (n + 1)^2 ≤ (N + 1)^2 := by nlinarith
    rw [Nat.sub_eq_zero_of_le h2, zero_add]
    have h3 : n + 1 ≤ (N + 1)^2 - (n + 1)^2 := by
      have hg : (n + 1)^2 + (n + 1) ≤ (N + 1)^2 := by nlinarith
      omega
    calc
      (n + 1)^2 ≤ (N + 2) * (n + 1) := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_left _ h3
  · have h1 : N + 1 ≤ n := by omega
    have h2 : (N + 1)^2 ≤ (n + 1)^2 := by nlinarith
    rw [Nat.sub_eq_zero_of_le h2, add_zero]
    have h3 : n + 1 ≤ (n + 1)^2 - (N + 1)^2 := by
      have hg : (N + 1)^2 + (n + 1) ≤ (n + 1)^2 := by nlinarith
      omega
    -- Use n²/(n²-N²) = 1 + N²/(n²-N²).
    have h4 : (N + 1)^2 ≤ (N + 1) * ((n + 1)^2 - (N + 1)^2) := by
      calc
        (N + 1)^2 ≤ (N + 1) * (n + 1) := by nlinarith
        _ ≤ _ := Nat.mul_le_mul_left _ h3
    have he := Nat.sub_add_cancel h2
    nlinarith

end CX01OZDI
