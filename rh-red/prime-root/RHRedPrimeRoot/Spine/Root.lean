import PrimeRootDecomposition

/-! Only the generic predecessor theorem is used. Importing the original
decomposition preserves the exact public predicate and successor map. -/

namespace PrimeSeedAdmissibility

theorem primeStep_pred_dvd {r : ℕ} (hr : r.Prime) (_hr3 : 3 ≤ r) :
    r ∣ primeStep r - 1 :=
  (prime_factor_order_and_pred_dvd hr (primeStep_prime hr) (primeStep_dvd r)).2

end PrimeSeedAdmissibility
