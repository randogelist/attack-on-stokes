import ODD_ZETA_SERIOUS_CANDIDATE_KGRH.Spine.AHVRPNT_HVR_Packet

set_option autoImplicit false
noncomputable section

namespace AttackOnZetaSeriousCandidateKGRH

/--
A scale-dependent HVR Herglotz packet for the AHVRPNT germ.

At scale rho, the spectral moments are exactly rho^(n+1) times the
AHVRPNT coefficients. The uniform bound by the finite spectral mass is
the decisive HVR positivity estimate. This is the direct attachment
suggested by the KGRH Toeplitz-Herglotz equivalence.
-/
structure KGRHHVRHerglotzScale (k L : ℕ)
    (A : AHVRPNTKGRHAttachmentSlice k L) (rho : ℝ) where
  rho_pos : 0 < rho
  rho_lt_one : rho < 1
  mass : ℝ
  mass_nonneg : 0 ≤ mass
  spectralMoment : ℕ → ℂ
  spectralMoment_norm_le_mass : ∀ n : ℕ,
    ‖spectralMoment n‖ ≤ mass
  moment_identification : ∀ n : ℕ,
    spectralMoment n = (rho : ℂ) ^ (n + 1) * A.moment n

/-- HVR supplies a positive spectral packet at every interior scale. -/
def KGRHHVRHerglotzFamily (k L : ℕ)
    (A : AHVRPNTKGRHAttachmentSlice k L) : Prop :=
  ∀ rho : ℝ, 0 < rho → rho < 1 →
    Nonempty (KGRHHVRHerglotzScale k L A rho)

/--
A bounded Herglotz moment sequence at every scale forces
subexponential growth of the unscaled AHVRPNT coefficients.

For a requested base b>1, choose rho=1/b. The spectral mass at that
scale is the allowed constant C_b; it may depend on b,k,L.
-/
theorem KGRHHVRHerglotzFamily.coefficientSubexponential
    {k L : ℕ} {A : AHVRPNTKGRHAttachmentSlice k L}
    (h : KGRHHVRHerglotzFamily k L A) :
    KGRHCoefficientSubexponential A.moment := by
  intro b hb
  have hbpos : 0 < b := lt_trans zero_lt_one hb
  let rho : ℝ := b⁻¹
  have hrho : 0 < rho := by
    dsimp [rho]
    exact inv_pos.mpr hbpos
  have hrho_lt : rho < 1 := by
    dsimp [rho]
    exact (inv_lt_one₀ hbpos).2 hb
  obtain ⟨H⟩ := h rho hrho hrho_lt
  refine ⟨H.mass * b + 1, by positivity, ?_⟩
  intro n
  have hscaled :
      rho ^ (n + 1) * ‖A.moment n‖ ≤ H.mass := by
    have hm := H.spectralMoment_norm_le_mass n
    rw [H.moment_identification n, norm_mul, norm_pow,
      Complex.norm_real, abs_of_pos hrho] at hm
    simpa [Nat.cast_add, Nat.cast_one, mul_comm] using hm
  have hcoeff :
      ‖A.moment n‖ ≤ H.mass * b ^ (n + 1) := by
    have hp : 0 < rho ^ (n + 1) := pow_pos hrho _
    have hdiv := (le_div_iff₀ hp).2 hscaled
    have hrpow : rho ^ (n + 1) = (b ^ (n + 1))⁻¹ := by
      simp [rho, inv_pow]
    rw [hrpow] at hdiv
    simpa [div_eq_mul_inv] using hdiv
  have hpow : 0 < b ^ n := pow_pos hbpos _
  calc
    ‖A.moment n‖ ≤ H.mass * b ^ (n + 1) := hcoeff
    _ = (H.mass * b) * b ^ n := by rw [pow_succ]; ring
    _ ≤ (H.mass * b + 1) * b ^ n := by
      nlinarith [mul_nonneg H.mass_nonneg (le_of_lt hpow)]

/--
The HVR Herglotz family supplies the pointwise coefficient-growth
obligation, without specializing k or L.
-/
def KGRHUniversalHVRAdmission : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∀ L : ℕ, 2 ≤ L →
      ∃ A : AHVRPNTKGRHAttachmentSlice k L,
        KGRHHVRHerglotzFamily k L A

/-- Universal HVR admission yields universal AHVRPNT coefficient growth. -/
theorem KGRHUniversalHVRAdmission.coefficientSubexponential
    (h : KGRHUniversalHVRAdmission) :
    ∀ (k : ℕ) (hk : 1 ≤ k) (L : ℕ) (hL : 2 ≤ L),
      ∃ A : AHVRPNTKGRHAttachmentSlice k L,
        KGRHCoefficientSubexponential A.moment := by
  intro k hk L hL
  obtain ⟨A, hA⟩ := h k hk L hL
  exact ⟨A, hA.coefficientSubexponential⟩

/--
The final analytic conversion is kept explicit: the coefficient
subexponential bound must be converted into full-disk analyticity of
the represented power series. This is a standard Cauchy-Hadamard
obligation, but it is not inferred merely from Herglotz positivity.
-/
structure KGRHCoefficientAnalyticConversion
    (k L : ℕ) (A : AHVRPNTKGRHAttachmentSlice k L) where
  toFullDisk :
    KGRHCoefficientSubexponential A.moment →
      ∀ w : ℂ, ‖w‖ < 1 → AnalyticAt ℂ A.C w

/-- Once the HVR measure family and the power-series conversion are
supplied, the AHVRPNT attachment gives the actual KGRH logarithmic
derivative for this same pair (k,L). -/
theorem KGRHHVRHerglotzScale.toActualLogDerivative
    {k L : ℕ} {A : AHVRPNTKGRHAttachmentSlice k L}
    (h : KGRHHVRHerglotzFamily k L A)
    (C : KGRHCoefficientAnalyticConversion k L A) :
    Nonempty (StrongKGRHActualLogDerivativeSlice k L) := by
  have hcoeff : KGRHCoefficientSubexponential A.moment :=
    h.coefficientSubexponential
  have hanalytic := C.toFullDisk hcoeff
  let A' : AHVRPNTKGRHAttachmentSlice k L :=
    { A with C_analytic := hanalytic }
  exact A'.toActualLogDerivative

end AttackOnZetaSeriousCandidateKGRH
