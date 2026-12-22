import Mathlib

/-! Natural-number budget comparisons only. Intended for ordinary kernel reduction.
No native_decide, external oracle or imported conjectures. Static candidate. -/
set_option autoImplicit false
namespace CutConstruction.IntegerBounds

def divisorLHS (m : ℕ) : ℕ :=
  (if m < 100 then 55 else 37) * 7^m + 3*6^m +
    84*(m/2)*7^(m/2)*6^(m-m/2)

def rowLHS (k : ℕ) : ℕ :=
  (if k < 100 then 3860 else if k ≤ 130 then 133 else 140) * 7^k

set_option maxHeartbeats 1500000 in
theorem divisor_budget (m : ℕ) (hm : 1 ≤ m) (hu : m ≤ 115) :
    divisorLHS m < 1280*m^3*6^m := by
  interval_cases m <;> decide

set_option maxHeartbeats 1500000 in
theorem monic_budget (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ 130) :
    rowLHS k < 10*1024*3*k^3*6^k := by
  interval_cases k <;> decide

set_option maxHeartbeats 1500000 in
theorem cubic_budget (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ 144) :
    rowLHS k < 10*1024*21*k^3*6^k := by
  interval_cases k <;> decide

set_option maxHeartbeats 1500000 in
theorem registry_budget (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ 102) :
    39*15*15^k < 4*(if k ≤ 96 then 64 else 320)*(290*k)^3*11^k := by
  interval_cases k <;> decide

end CutConstruction.IntegerBounds
