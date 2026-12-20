import FRONTIER_PRIME.ExpandedEuler
import FRONTIER_PRIME.ExpandedSplitting
import FRONTIER_PRIME.AxisUnit.AxisIdentity
import FRONTIER_PRIME.AxisUnit.KernelSeries

/-! E08 supplies the Euler factors here. The Hadamard statement remains a
proof obligation. Neither product is packaged into the zero-line law. -/
namespace FrontierPrime.Expanded
open TheEndOfRH
attribute [local instance] kFieldNumberField
set_option autoImplicit false

open NumberField NumberField.InfinitePlace Filter
noncomputable section

/- Transport the full proposition as a function of one polynomial. All
dependent instances then refer to exactly the same splitting field. -/
namespace Transfer
variable (K : Type) [Field K] [NumberField K]

private def primesAbove (q : ℕ) : ℕ :=
  ((Ideal.span {(q : ℤ)} : Ideal ℤ).primesOver
    (𝓞 K)).ncard

private def inertiaDegree (q : ℕ) : ℕ :=
  (Ideal.span {(q : ℤ)} : Ideal ℤ).inertiaDegIn
    (𝓞 K)

private def logDiscK : ℝ :=
  Real.log |(NumberField.discr K : ℝ)|

private abbrev rCount :=
  nrRealPlaces K

private abbrev cCount :=
  nrComplexPlaces K

private def eulerFactor (q : ℕ) (z : ℂ) : ℂ :=
  if q.Prime then
    ((1 - Complex.exp
      (-(inertiaDegree K q : ℂ) *
        (Real.log q : ℂ) * z)) ^
          primesAbove K q)⁻¹
  else 1

private def E08_EulerProduct : Prop :=
  TendstoLocallyUniformlyOn
    (fun S : Finset ℕ =>
      fun z : ℂ =>
        ∏ q ∈ S, eulerFactor K q z)
    (NumberField.dedekindZeta K)
    atTop
    rightHalf

private abbrev ZeroIndex
    (F : DedekindContinuation K) :=
  Σ z : {z : ℂ //
    InCriticalStrip z ∧ F.value z = 0},
      Fin (analyticOrderNatAt F.value z.val)

private def zeroValue
    (F : DedekindContinuation K)
    (i : ZeroIndex K F) : ℂ :=
  i.1.val

private def E09_HadamardProduct
    (F : DedekindContinuation K) : Prop :=
  ∃ (Q : ℂ → ℂ) (A B : ℂ),
    (∀ z : ℂ,
      0 < z.re →
      z ≠ 1 →
      Q z =
        completed
          (rCount K)
          (cCount K)
          (logDiscK K)
          F.value z) ∧
    (∀ z : ℂ, Q (1 - z) = Q z) ∧
    TendstoLocallyUniformlyOn
      (fun S : Finset (ZeroIndex K F) =>
        fun z : ℂ =>
          exponential A B z *
            ∏ i ∈ S,
              genusFactor (zeroValue K F i) z)
      Q
      atTop
      Set.univ

private def eulerTerm (j q : ℕ) : ℝ :=
  if q.Prime then
    (primesAbove K q : ℝ) *
    (inertiaDegree K q : ℝ) *
    Real.log (q : ℝ) /
      ((q : ℝ) ^ (2 * j * inertiaDegree K q) - 1)
  else 0

private def E10_AxisIdentity
    (F : DedekindContinuation K) : Prop :=
  ∀ j : ℕ, 1 ≤ j →
    ∃ E : ℝ,
      HasSum (eulerTerm K j) E ∧
      HasSum
        (fun i : ZeroIndex K F =>
          poisson j (zeroValue K F i))
        (axis
          (rCount K)
          (cCount K)
          j
          (logDiscK K) - E)

private def localMass (v q : ℕ) : ℝ :=
  (primesAbove K q : ℝ) *
    ((inertiaDegree K q *
      (Nat.log q v / inertiaDegree K q) : ℕ) : ℝ) *
    Real.log (q : ℝ)

private def psi (v : ℕ) : ℝ :=
  ∑ q ∈ (Finset.Icc 2 v).filter Nat.Prime,
    localMass K v q

private def E11_UnitIdentity
    (F : DedekindContinuation K) : Prop :=
  ∀ v : ℕ, 2 ≤ v →
    HasSum
      (fun i : ZeroIndex K F =>
        (kernel v (zeroValue K F i)).re)
      ((v : ℝ) - 1 -
        arch (rCount K) (cCount K) v -
        psi K v)

private def prodAxis (p : Polynomial ℚ) : Prop :=
  letI : NumberField p.SplittingField := NumberField.of_module_finite ℚ p.SplittingField
  E08_EulerProduct p.SplittingField → ∀ F, E09_HadamardProduct p.SplittingField F →
    E10_AxisIdentity p.SplittingField F

private def axisUnit (p : Polynomial ℚ) : Prop :=
  letI : NumberField p.SplittingField := NumberField.of_module_finite ℚ p.SplittingField
  ∀ F, E10_AxisIdentity p.SplittingField F → E11_UnitIdentity p.SplittingField F

private def allAxis (p : Polynomial ℚ) : Prop :=
  letI : NumberField p.SplittingField := NumberField.of_module_finite ℚ p.SplittingField
  ∀ F, E10_AxisIdentity p.SplittingField F

end Transfer
end

theorem E10_of_E09 {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    ∀ F : DedekindContinuation (KField m n), E09_HadamardProduct F → E10_AxisIdentity F := by
  have h : Transfer.prodAxis (definingPolynomial m n) := by
    rw [definingPolynomial_eq]
    exact fun hp F hf => FrontierPrime.AU.axis_of_products (m := m) (n := n)
      (F := F) hm hn hp hf
  exact h (E08_closed m n)

theorem E11_of_E10 {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    ∀ F : DedekindContinuation (KField m n), E10_AxisIdentity F → E11_UnitIdentity F := by
  change Transfer.axisUnit (definingPolynomial m n)
  rw [definingPolynomial_eq]
  exact fun F h => FrontierPrime.AU.unit_of_axis (m := m) (n := n) (F := F) hm hn h

theorem E10_transport {m n : ℕ}
    (h : ∀ F : DedekindContinuation (KField m n), E10_AxisIdentity F) :
    ∀ F : DedekindContinuation (FrontierPrime.ES.KField m n), FrontierPrime.UC.AxisIdentity F := by
  change Transfer.allAxis (FrontierPrime.kummerPolynomial m n)
  rw [← definingPolynomial_eq]
  exact h

def E09_Family : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 2 ∣ m → 1 ≤ n → Squarefree n → Nat.Coprime n m →
    ∀ F : DedekindContinuation (KField m n), E09_HadamardProduct F

def E10_Family : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 2 ∣ m → 1 ≤ n → Squarefree n → Nat.Coprime n m →
    ∀ F : DedekindContinuation (KField m n), E10_AxisIdentity F

theorem E10_family_of_E09 (h : E09_Family) : E10_Family :=
  fun m n hm he hn hs hc F => E10_of_E09 hm hn F (h m n hm he hn hs hc F)

end FrontierPrime.Expanded
