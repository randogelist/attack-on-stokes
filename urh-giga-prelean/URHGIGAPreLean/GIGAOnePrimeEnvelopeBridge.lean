import RHRed.GIGAGP_E01.CX_GIGA_GP
import RHRed.GIGAGP_E01.Spine.Rows
import RHRed.GIGAGP_E01.Spine.Direct
import RHRed.GIGAGP_E01.Spine.Inverse
import RHRed.GIGAGP_E01.Spine.Budget

/-!
# GIGA direct/inverse envelope split for the one-prime denominator bridge

The E01 source already gives GPEnvelope bounds for both
`D.z(θ)/D.z(1)` and its reciprocal. The multipliers in these two
envelopes are the natural candidates for the analytic factors A0 and
Zplus. This module exposes the exact factorization needed to derive
the two local quotient inequalities used by OnePrimeSelection.

The factor identification is explicit data, not inferred from names.
-/

set_option autoImplicit false

namespace URHGIGAPreLean

open GPArithmetic

variable {P : Parameters} {D : Data P}
variable {θ : PrimePadicIso → D.MFoldTwist}

def volumeQuotient (D : Data P) (θ : PrimePadicIso → D.MFoldTwist)
    (i : PrimePadicIso) : ℂ :=
  D.𝔷 (θ i) / D.𝔷 (1 : D.MFoldTwist)

def directEnvelopeCost (D : Data P) (nt p : ℕ) : ℝ :=
  2 * D.gpIndex nt p +
    4 * (D.rowDim : ℝ) * D.m * D.m * D.t * D.gpUnit p

def inverseEnvelopeCost (D : Data P) (p : ℕ) : ℝ :=
  D.m * D.gpLiftCost p +
    (D.rowDim : ℝ) * ((D.m : ℝ) * D.m * D.t * D.gpUnit p)

def forcedEnvelopeCost (D : Data P) (p : ℕ) : ℝ :=
  (D.rowDim : ℝ) * D.m * D.k * D.gpForced p

/-- The two GPEnvelope witnesses, with their actual common multipliers
exposed. A0 and Zplus are required to be these exact factors; this is
the remaining normalization identity to authenticate against the
analytical scalar Wstar=A0*Zplus. -/
structure GIGAOnePrimeFactorization
    (Wstar : (Q : Parameters) → Data Q → ℂ)
    (Q : Parameters) (D : Data Q) (θ : PrimePadicIso → D.MFoldTwist)
    (nt : ℕ) (V : ℝ) where
  Hdir : ℂ
  Hinv : ℂ
  Hdir_ne : Hdir ≠ 0
  Hinv_ne : Hinv ≠ 0
  volume_ne : ∀ τ : D.MFoldTwist, D.𝔷 τ ≠ 0
  direct_arch :
    ∀ σ : ℂ ≃+* ℂ,
      ‖σ Hdir‖ ≤ exp (V + D.rowDim * D.b)
  direct_local :
    ∀ i : PrimePadicIso,
      ‖i.2 (Hdir * volumeQuotient D θ i)‖ ≤
        exp (directEnvelopeCost D nt i.1.val)
  inverse_arch :
    ∀ σ : ℂ ≃+* ℂ, ‖σ Hinv‖ ≤ exp (D.m * D.gpLiftArch)
  inverse_local :
    ∀ i : PrimePadicIso,
      ‖i.2 (Hinv *
        (D.𝔷 (1 : D.MFoldTwist) / D.𝔷 (θ i)))‖ ≤
        exp (inverseEnvelopeCost D i.1.val)
  A0 : ℂ
  Zplus : ℂ
  A0_eq : A0 = gpPplus D * Hdir
  Zplus_eq : Zplus = Hinv
  prescribed_scalar : Wstar Q D = A0 * Zplus

/-- The direct envelope and the forced prime product give the first
selected-place quotient estimate. Its exponent is exactly the direct
cost minus twice the forced cost. -/
theorem A0_volumeQuotient_local
    {Wstar : (Q : Parameters) → Data Q → ℂ}
    {nt : ℕ} {V : ℝ}
    (F : GIGAOnePrimeFactorization Wstar Q D θ nt V)
    (i : PrimePadicIso) :
    ‖i.2 (F.A0 * volumeQuotient D θ i)‖ ≤
      exp (directEnvelopeCost D nt i.1.val -
        2 * forcedEnvelopeCost D i.1.val) := by
  rw [F.A0_eq, map_mul, norm_mul]
  have hp := gp_forced D i
  have hd := F.direct_local i
  rw [← Real.exp_add]
  exact mul_le_mul hp hd (norm_nonneg _) (exp_pos _).le

/-- The inverse envelope gives the second selected-place quotient
estimate directly, with no reversal of GPFit.inv. -/
theorem Zplus_inverseVolumeQuotient_local
    {Wstar : (Q : Parameters) → Data Q → ℂ}
    {nt : ℕ} {V : ℝ}
    (F : GIGAOnePrimeFactorization Wstar Q D θ nt V)
    (i : PrimePadicIso) :
    ‖i.2 (F.Zplus * (volumeQuotient D θ i)⁻¹)‖ ≤
      exp (inverseEnvelopeCost D i.1.val) := by
  rw [F.Zplus_eq]
  have hEq : (volumeQuotient D θ i)⁻¹ =
      D.𝔷 (1 : D.MFoldTwist) / D.𝔷 (θ i) := by
    simp [volumeQuotient, div_eq_mul_inv, inv_div, F.volume_ne]
  rw [hEq]
  exact F.inverse_local i

/-- The two local costs fit the exact E01 table budget. -/
theorem onePrime_cost_le_nativeTable
    {nt : ℕ} (p : ℕ) :
    (directEnvelopeCost D nt p - 2 * forcedEnvelopeCost D p) +
      inverseEnvelopeCost D p ≤ gpTableCost D nt p := by
  simpa [directEnvelopeCost, inverseEnvelopeCost, forcedEnvelopeCost]
    using gp_absorb D nt p

/-- The prescribed scalar is the product of the two analytic factors;
this is the fixed-scalar gate required before applying CX_GIGA_GP. -/
theorem prescribed_scalar_factorization
    {Wstar : (Q : Parameters) → Data Q → ℂ}
    {nt : ℕ} {V : ℝ}
    (F : GIGAOnePrimeFactorization Wstar Q D θ nt V) :
    Wstar Q D = F.A0 * F.Zplus :=
  F.prescribed_scalar

/-- Recombine the two local quotient estimates. This recovers the exact
native scalar bound, now with the two factors exposed separately. -/
theorem prescribed_scalar_local_from_factors
    {Wstar : (Q : Parameters) → Data Q → ℂ}
    {nt : ℕ} {V : ℝ}
    (F : GIGAOnePrimeFactorization Wstar Q D θ nt V)
    (i : PrimePadicIso) :
    ‖i.2 (Wstar Q D)‖ ≤ exp (gpTableCost D nt i.1.val) := by
  have hq : volumeQuotient D θ i ≠ 0 :=
    div_ne_zero (F.volume_ne (θ i)) (F.volume_ne 1)
  have hfactor : F.A0 * F.Zplus =
      (F.A0 * volumeQuotient D θ i) *
        (F.Zplus * (volumeQuotient D θ i)⁻¹) := by
    field_simp
  rw [F.prescribed_scalar, hfactor, map_mul, norm_mul]
  have hA := A0_volumeQuotient_local F i
  have hZ := Zplus_inverseVolumeQuotient_local F i
  calc
    ‖i.2 (F.A0 * volumeQuotient D θ i)‖ *
        ‖i.2 (F.Zplus * (volumeQuotient D θ i)⁻¹)‖
      ≤ exp (directEnvelopeCost D nt i.1.val -
          2 * forcedEnvelopeCost D i.1.val) *
        exp (inverseEnvelopeCost D i.1.val) :=
          mul_le_mul hA hZ (norm_nonneg _) (exp_pos _).le
    _ = exp ((directEnvelopeCost D nt i.1.val -
          2 * forcedEnvelopeCost D i.1.val) +
          inverseEnvelopeCost D i.1.val) := by rw [← Real.exp_add]
    _ ≤ exp (gpTableCost D nt i.1.val) :=
          Real.exp_le_exp.mpr (onePrime_cost_le_nativeTable D nt i.1.val)


end URHGIGAPreLean
