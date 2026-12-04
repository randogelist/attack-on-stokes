import Mathlib

/-!
# AHVRPNT--QQRH fixed-prime Ramanujan endpoint

This file freezes the Lean-facing receiving theorem for the top-down proof.
It does not assume the Ramanujan root. Instead, the attack target is to
construct an `AHVRPNTQQRHRamanujanCertificate` from three independent bridges:

* an actual AHVRPNT arithmetic packet dominating the Kuznetsov energy;
* one QQRH coherent-energy receiver preserving the cross-row sum;
* a subexponential normalized control theorem for that QQRH energy.

The already-derived Kuznetsov exponent detector enters only through
`HasKuznetsovLowerRate`.
-/

namespace AttackOnRamanujan

/-- A nonnegative energy is subexponential at the scale `K` when every
positive exponential envelope eventually dominates it. Nonnegativity is not
needed by the endpoint proof and is therefore left to the concrete provider. -/
def EventuallySubexponential (a : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ K : ℕ, N ≤ K →
      a K ≤ Real.exp (ε * (K : ℝ))

/-- Lower half of the exact cumulative Kuznetsov exponent detector. The
B-Tier detector gives this with rate `4 * θ * log p`. -/
def HasKuznetsovLowerRate (p : ℕ) (θ : ℝ)
    (targetEnergy : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ N : ℕ, ∀ K : ℕ, N ≤ K →
      Real.exp ((4 * θ * Real.log (p : ℝ) - δ) * (K : ℝ)) ≤
        targetEnergy K

/-- Arithmetic realization contract. Any approximation error is absorbed
into `packetEnergy`; the independent bridge must prove this domination with
only subexponential distortion. -/
def AHVRPNTActualPacket
    (targetEnergy packetEnergy : ℕ → ℝ) : Prop :=
  ∀ K : ℕ, targetEnergy K ≤ packetEnergy K

/-- Regularity/identification contract. It must control the coherent packet
energy, not only the sum of separate diagonal energies. -/
def QQRHCoherentReceiver
    (packetEnergy qqrhEnergy : ℕ → ℝ) : Prop :=
  ∀ K : ℕ, packetEnergy K ≤ qqrhEnergy K

/-- The complete independent certificate that the top-down construction must
supply. The Ramanujan root is deliberately absent from this structure. -/
structure AHVRPNTQQRHRamanujanCertificate (p : ℕ) (θ : ℝ) where
  targetEnergy : ℕ → ℝ
  packetEnergy : ℕ → ℝ
  qqrhEnergy : ℕ → ℝ
  detector : HasKuznetsovLowerRate p θ targetEnergy
  arithmetic : AHVRPNTActualPacket targetEnergy packetEnergy
  receiver : QQRHCoherentReceiver packetEnergy qqrhEnergy
  control : EventuallySubexponential qqrhEnergy

/-- Scalar fixed-prime Ramanujan endpoint. -/
def FixedPrimeRamanujan (θ : ℝ) : Prop := θ = 0

/-- The abstract receiving argument. A positive Ramanujan exponent creates an
exponential lower bound with rate arbitrarily close to
`4 * θ * log p`, while the AHVRPNT--QQRH certificate gives every positive
exponential upper envelope. Choosing a quarter of the positive lower rate
produces the contradiction. -/
theorem ramanujanExponent_zero_of_energy_bridge
    {p : ℕ} {θ : ℝ}
    {targetEnergy packetEnergy qqrhEnergy : ℕ → ℝ}
    (hp : 1 < p)
    (hθ : 0 ≤ θ)
    (hDetector : HasKuznetsovLowerRate p θ targetEnergy)
    (hArithmetic : AHVRPNTActualPacket targetEnergy packetEnergy)
    (hReceiver : QQRHCoherentReceiver packetEnergy qqrhEnergy)
    (hControl : EventuallySubexponential qqrhEnergy) :
    θ = 0 := by
  by_contra hθ0
  have hθpos : 0 < θ := lt_of_le_of_ne hθ (Ne.symm hθ0)
  have hpReal : (1 : ℝ) < (p : ℝ) := by
    exact_mod_cast hp
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hpReal
  have hBaseRate : 0 < 4 * θ * Real.log (p : ℝ) := by
    positivity
  let quarter : ℝ := (4 * θ * Real.log (p : ℝ)) / 4
  have hquarter : 0 < quarter := by
    dsimp [quarter]
    positivity
  obtain ⟨N₁, hN₁⟩ := hDetector quarter hquarter
  obtain ⟨N₂, hN₂⟩ := hControl quarter hquarter
  let K : ℕ := max N₁ N₂ + 1
  have hN₁K : N₁ ≤ K := by
    dsimp [K]
    omega
  have hN₂K : N₂ ≤ K := by
    dsimp [K]
    omega
  have hKposNat : 0 < K := by
    dsimp [K]
    omega
  have hKpos : 0 < (K : ℝ) := by
    exact_mod_cast hKposNat
  have hLower := hN₁ K hN₁K
  have hUpper := hN₂ K hN₂K
  have hChain :
      Real.exp ((4 * θ * Real.log (p : ℝ) - quarter) * (K : ℝ)) ≤
        Real.exp (quarter * (K : ℝ)) := by
    calc
      Real.exp ((4 * θ * Real.log (p : ℝ) - quarter) * (K : ℝ))
          ≤ targetEnergy K := hLower
      _ ≤ packetEnergy K := hArithmetic K
      _ ≤ qqrhEnergy K := hReceiver K
      _ ≤ Real.exp (quarter * (K : ℝ)) := hUpper
  have hQuarterLess :
      quarter < 4 * θ * Real.log (p : ℝ) - quarter := by
    dsimp [quarter]
    nlinarith
  have hExponent :
      quarter * (K : ℝ) <
        (4 * θ * Real.log (p : ℝ) - quarter) * (K : ℝ) :=
    mul_lt_mul_of_pos_right hQuarterLess hKpos
  have hStrict :
      Real.exp (quarter * (K : ℝ)) <
        Real.exp ((4 * θ * Real.log (p : ℝ) - quarter) * (K : ℝ)) :=
    Real.exp_lt_exp.mpr hExponent
  exact (not_lt_of_ge hChain) hStrict

/-- Named endpoint to attack. Constructing the certificate independently of
`FixedPrimeRamanujan θ` closes the fixed-prime exponent root. -/
theorem AHVRPNT_QQRH_RAMANUJAN_ENDPOINT
    {p : ℕ} {θ : ℝ}
    (hp : 1 < p)
    (hθ : 0 ≤ θ)
    (certificate : AHVRPNTQQRHRamanujanCertificate p θ) :
    FixedPrimeRamanujan θ := by
  unfold FixedPrimeRamanujan
  exact ramanujanExponent_zero_of_energy_bridge hp hθ
    certificate.detector certificate.arithmetic certificate.receiver
    certificate.control

end AttackOnRamanujan
