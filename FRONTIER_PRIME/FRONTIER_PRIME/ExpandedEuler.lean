import FRONTIER_PRIME.Euler.IdealSieve
import FRONTIER_PRIME.Euler.PrimeFibres
import FRONTIER_PRIME.Euler.Uniform

namespace FrontierPrime.Expanded
open Filter NumberField
open scoped Topology
attribute [local instance] kFieldNumberField
set_option autoImplicit false

theorem euler_pointwise (m n : ℕ) (z : ℂ) (hz : 1 < z.re) :
    HasProd (fun q => eulerFactor m n q z)
      (NumberField.dedekindZeta (KField m n) z) := by
  letI : IsGalois ℚ (KField m n) := galoisK m n
  have ht := EP.tendsto_inv_prod (KField m n) (l := atTop) hz (EP.T (KField m n))
    (fun _ _ hp => EP.prime_of_mem_T (KField m n) hp)
    (fun _ hp => EP.eventually_mem_T (KField m n) hp)
  change Tendsto (fun S : Finset ℕ => ∏ q ∈ S, eulerFactor m n q z)
    atTop (𝓝 (NumberField.dedekindZeta (KField m n) z))
  refine ht.congr' (Eventually.of_forall fun S => ?_)
  rw [EP.prod_T, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  by_cases hq : q.Prime
  · simp only [eulerFactor, if_pos hq, inertiaDegree, primesAbove, EP.f, EP.g]
  · simp only [eulerFactor, if_neg hq, inv_one]

/-- The locally uniform product, including all ramified primes. -/
theorem E08_closed (m n : ℕ) : E08_EulerProduct m n :=
  euler_uniform_of_pointwise (m := m) (n := n) (euler_pointwise m n)

end FrontierPrime.Expanded
