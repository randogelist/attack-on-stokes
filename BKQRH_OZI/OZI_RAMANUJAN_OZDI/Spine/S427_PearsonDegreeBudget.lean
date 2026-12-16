import OZI_RAMANUJAN_OZDI.Spine.S264_ShiftEscapeReceiver

namespace OZI_RAMANUJAN_OZDI

/- Native Pearson partial fractions and pole persistence: paper candidates.
This module checks only the degree budget and its cancellation obstruction.
Harmonic recurrence exclusion, determinant integrality/decay and OZI–GRC
transfer remain open. -/

theorem pearson_degree_budget
    (n s z d : ℕ)
    (hAdmissible :
      (d : ℤ) + 2 ≤
        ((n : ℤ) + 1) * s - (n : ℤ) * z)
    (hLarge :
      (s : ℤ) - 2 < (n : ℤ) * z) :
    d < n * s := by
  have h : (d : ℤ) < (n : ℤ) * s := by
    linarith
  exact_mod_cast h

theorem pearson_cancellation_obstruction
    (n s z d : ℕ)
    (hAdmissible :
      (d : ℤ) + 2 ≤
        ((n : ℤ) + 1) * s - (n : ℤ) * z)
    (hLarge :
      (s : ℤ) - 2 < (n : ℤ) * z)
    (hCancel : n * s ≤ d) : False :=
  (not_lt_of_ge hCancel)
    (pearson_degree_budget n s z d hAdmissible hLarge)

#print axioms pearson_degree_budget
#print axioms pearson_cancellation_obstruction
end OZI_RAMANUJAN_OZDI
