import MonsterTheorem.Core.Torus

/-!
# Public polynomial root of MONSTER_THEOREM

This module contains only the generic full-fibre degree reduction and the public
Mersenne polynomial lower bound. Trace algebra lives in
`MonsterTheorem.Core.Algebra`; exact finite-field seed cardinality lives in
`MonsterTheorem.Core.Torus`.

The split preserves every declaration name and theorem statement. Prepared
source is not a native work pass or final certification.
-/

set_option autoImplicit false
noncomputable section

open Polynomial

namespace MonsterTheorem

/-- Generic root-count lower bound for conversion from a full source fibre. -/
theorem degree_lower_of_full_fibre {K : Type*} [Field K]
    {k n : ℕ} (hnk : n ≤ k) (hcard : (seedSet K k).card = 2 ^ k)
    (F : K[X]) (hF : 0 < F.natDegree)
    (hmap : ∀ x : K, traceIter x k = 0 → traceIter (F.eval x) n = 0) :
    2 ^ (k - n) ≤ F.natDegree := by
  have h := card_successful_inputs_le F hF n (seedSet K k)
    (fun x hx => hmap x (mem_seedSet.mp hx))
  rw [hcard, show (2 : ℕ) ^ k = 2 ^ n * 2 ^ (k - n) by
    rw [← pow_add]; congr 1; omega] at h
  exact Nat.le_of_mul_le_mul_left h (by positivity)

/-- Division-free single-input polynomial conversion optimality.
The theorem itself has no assumed root count or circuit complexity premise. -/
theorem MONSTER_THEOREM {p r : ℕ} [Fact (mersenne p).Prime]
    (h3 : 3 ≤ p) (hr : 2 ≤ r) (hrp : r ≤ p)
    (F : (ZMod (mersenne p))[X]) (hF : 0 < F.natDegree)
    (hmap : ∀ x : ZMod (mersenne p), traceIter x (p - 2) = 0 →
      traceIter (F.eval x) (r - 2) = 0) :
    2 ^ (p - r) ≤ F.natDegree := by
  have h := degree_lower_of_full_fibre (K := ZMod (mersenne p))
    (k := p - 2) (n := r - 2) (by omega)
    (mersenne_seedSet_card h3 (by omega : 2 ≤ p) le_rfl) F hF hmap
  rwa [show p - 2 - (r - 2) = p - r by omega] at h

end MonsterTheorem
