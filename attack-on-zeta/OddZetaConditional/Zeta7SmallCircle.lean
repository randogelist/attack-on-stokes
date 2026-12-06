import OddZetaConditional
import Mathlib.Tactic.Linarith

/-!
# Zeta(7): controlled-prime minor-arc / small-circle receiver

The arithmetic input is the actual von Mangoldt sum at PhaseData 3's
determinant-generated additive phase. No irrationality measure, rationality
conclusion or abstract replacement of zeta(7) is assumed.

The theorem arguments separate the cofinal minor-arc saving, the uniform
Mellin pointwise estimate, and the radius-dependent Jensen obstruction.
The Mellin and Jensen estimates are paper-level providers, not Lean
theorems established by this module. The normalized L2 bound, absorption
of the constant, scalar packet construction and final contradiction are
proved in the receiving spine. No new custom axiom or sorry is declared.

The native-checked radius-1/4 receiver is not modified.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace AttackOnZeta.Zeta7SmallCircle

def saving : ℝ := 1 / 400
def radius : ℝ := 1 / 500

theorem radius_pos : 0 < radius := by norm_num [radius]
theorem radius_lt_saving : radius < saving := by norm_num [radius, saving]
theorem saving_lt_quarter : saving < 1 / 4 := by norm_num [saving]
theorem saving_margin : saving - radius = 1 / 2000 := by
  norm_num [saving, radius]

/-- Literal additive prime-power sum through the inclusive integer cutoff X. -/
def primeSum (P : PhaseData 3) (m X : ℕ) : ℂ :=
  (Finset.range (X + 1)).sum (fun ell =>
    ((ArithmeticFunction.vonMangoldt ell : ℝ) : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (phase P.numerator P.modulus m : ℂ) * (ell : ℂ)))

/-- Uniform saving on one conductor row, including all cutoffs 2<=X<=p^2. -/
def MinorArcAt (P : PhaseData 3) (m : ℕ) (B : ℝ) : Prop :=
  ∀ X : ℕ, 2 ≤ X → X ≤ P.modulus m ^ 2 →
    ‖primeSum P m X‖ ≤ B *
      Real.rpow (X : ℝ) (1 - saving) *
      (Real.log (2 * (X : ℝ))) ^ (4 : ℕ)

/-- OPEN arithmetic admission. exp(epsilon*m) is the same cofinal
subexponential majorant scale as p_m^epsilon, up to rescaling epsilon,
since PhaseData 3 gives log(p_m)=12*m*log(2)+O(1).
The same selected m must work at all cutoffs. -/
def AHVRPNT_ZETA7_POSITIVE_MINOR_ARC_SAVING (P : PhaseData 3) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
    MinorArcAt P m (Real.exp (ε * (m : ℝ)))

def circlePointAt (ρ θ : ℝ) : ℂ :=
  1 + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))

def traceAt {P : PhaseData 3} (C : CircleRealization P)
    (ρ : ℝ) (m : ℕ) (θ : ℝ) : ℂ :=
  C.regularized m (circlePointAt ρ θ)

def energyAt {P : PhaseData 3} (C : CircleRealization P)
    (ρ : ℝ) (m : ℕ) : ℝ :=
  circleEnergy (traceAt C ρ m)

/-- Paper-level analytic provider, intended from the centered Mellin
identity and uniform GRH character tail, splitting at p^2.
The uniform pointwise constant may depend on the fixed radius but not
on the growing conductor, cutoff or selected minor-arc row.
Integrability of the actual angular trace is made explicit. -/
def MellinPointwiseInput (P : PhaseData 3) (C : CircleRealization P)
    (ρ : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧
    ∀ (m : ℕ) (B : ℝ), 1 ≤ m → 1 ≤ B →
      MinorArcAt P m B →
      IntervalIntegrable (fun θ : ℝ => ‖traceAt C ρ m θ‖ ^ (2 : ℕ))
        volume 0 (2 * Real.pi) ∧
      ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖traceAt C ρ m θ‖ ≤ K * B

/-- Elementary positive normalized L2 estimate, proved from the integral. -/
theorem circleNorm_le_of_pointwise (f : ℝ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hf : IntervalIntegrable (fun θ : ℝ => ‖f θ‖ ^ (2 : ℕ))
      volume 0 (2 * Real.pi))
    (h : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖f θ‖ ≤ B) :
    circleNorm f ≤ B := by
  have hπ : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hg : IntervalIntegrable (fun _ : ℝ => B ^ (2 : ℕ))
      volume 0 (2 * Real.pi) :=
    continuous_const.intervalIntegrable _ _
  have hI : (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f θ‖ ^ (2 : ℕ)) ≤
      ∫ _θ in (0 : ℝ)..(2 * Real.pi), B ^ (2 : ℕ) := by
    apply intervalIntegral.integral_mono_on hπ.le hf hg
    intro θ hθ
    exact pow_le_pow_left₀ (norm_nonneg _) (h θ hθ) 2
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hI
  have hE : circleEnergy f ≤ B ^ (2 : ℕ) := by
    unfold circleEnergy
    calc
      _ ≤ (2 * Real.pi)⁻¹ * ((2 * Real.pi) * B ^ (2 : ℕ)) :=
        mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr hπ.le)
      _ = B ^ (2 : ℕ) := by
        rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hπ), one_mul]
  unfold circleNorm
  calc
    _ ≤ Real.sqrt (B ^ (2 : ℕ)) := Real.sqrt_le_sqrt hE
    _ = B := Real.sqrt_sq hB

/-- Cofinal small-circle HVR energy condition for the same resolvent. -/
def SmallCircleAdmission {P : PhaseData 3} (C : CircleRealization P)
    (ρ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
    Real.log (1 + Real.sqrt (energyAt C ρ m)) ≤ ε * (m : ℝ)

/-- The actual prime saving transfers to cofinal small-circle energy,
conditional on the uniform Mellin pointwise estimate.
The constant is absorbed explicitly; no rate conclusion is an axiom. -/
theorem minorArc_to_smallCircle {P : PhaseData 3}
    (C : CircleRealization P) {ρ : ℝ}
    (T : MellinPointwiseInput P C ρ)
    (A : AHVRPNT_ZETA7_POSITIVE_MINOR_ARC_SAVING P) :
    SmallCircleAdmission C ρ := by
  obtain ⟨K, hK, hT⟩ := T
  intro ε hε N
  let e : ℝ := ε / 2
  have he : 0 < e := half_pos hε
  obtain ⟨j, hj⟩ := exists_nat_gt (Real.log (1 + K) / e)
  obtain ⟨m, hm, ha⟩ := A e he (max (max N 1) j)
  have hmN1 : max N 1 ≤ m := (le_max_left (max N 1) j).trans hm
  have hmN : N ≤ m := (le_max_left N 1).trans hmN1
  have hm1 : 1 ≤ m := (le_max_right N 1).trans hmN1
  have hmj : j ≤ m := (le_max_right (max N 1) j).trans hm
  have hmjR : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmj
  have hconst : Real.log (1 + K) < e * (m : ℝ) := by
    have hh := (div_lt_iff₀ he).mp (lt_of_lt_of_le hj hmjR)
    simpa only [mul_comm] using hh
  have hB : 1 ≤ Real.exp (e * (m : ℝ)) :=
    Real.one_le_exp_iff.mpr (mul_nonneg he.le (Nat.cast_nonneg m))
  obtain ⟨hi, hp⟩ := hT m (Real.exp (e * (m : ℝ))) hm1 hB ha
  have hs : Real.sqrt (energyAt C ρ m) ≤ K * Real.exp (e * (m : ℝ)) := by
    change circleNorm (traceAt C ρ m) ≤ _
    exact circleNorm_le_of_pointwise _ _
      (mul_nonneg hK.le (Real.exp_pos _).le) hi hp
  have hu : 1 + Real.sqrt (energyAt C ρ m) ≤
      (1 + K) * Real.exp (e * (m : ℝ)) := by
    rw [add_mul, one_mul]
    exact add_le_add hB hs
  have hlog := Real.log_le_log
    (add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)) hu
  rw [Real.log_mul (ne_of_gt (add_pos zero_lt_one hK))
    (Real.exp_ne_zero _), Real.log_exp] at hlog
  refine ⟨m, hmN, ?_⟩
  dsimp only [e] at hconst hlog
  linarith only [hconst, hlog]

/-- The interval formulation of rho_* >= 1/400. No assertion at the
endpoint itself, and no global analytic extension beyond the old disk. -/
def RadiusProfile {P : PhaseData 3} (C : CircleRealization P) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ < saving → SmallCircleAdmission C ρ

theorem ZETA7_MINOR_ARC_TO_RADIUS_PROFILE {P : PhaseData 3}
    (C : CircleRealization P)
    (T : ∀ ρ : ℝ, 0 < ρ → ρ < saving → MellinPointwiseInput P C ρ)
    (A : AHVRPNT_ZETA7_POSITIVE_MINOR_ARC_SAVING P) :
    RadiusProfile C := by
  intro ρ hρ hδ
  exact minorArc_to_smallCircle C (T ρ hρ hδ) A

/-- Cofinal scalar HVR receiver at a variable radius. This is a new
packet contract, not an identification with a historical donor packet. -/
structure SmallScalarHVRPacket {P : PhaseData 3}
    (C : CircleRealization P) (ρ : ℝ) where
  cell : ℕ → ℕ → ℂ
  normReadout : ∀ m : ℕ, ‖cell m 0‖ = Real.sqrt (energyAt C ρ m)
  cofinalGrowth : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
    Real.log (1 + (Finset.range (m + 1)).sum
      (fun j => ‖cell m j‖)) ≤ ε * (m : ℝ)

def oneCell {P : PhaseData 3} (C : CircleRealization P)
    (ρ : ℝ) (m j : ℕ) : ℂ :=
  if j = 0 then (Real.sqrt (energyAt C ρ m) : ℂ) else 0

theorem oneCell_norm_zero {P : PhaseData 3} (C : CircleRealization P)
    (ρ : ℝ) (m : ℕ) : ‖oneCell C ρ m 0‖ = Real.sqrt (energyAt C ρ m) := by
  simp [oneCell, Complex.norm_real, abs_of_nonneg (Real.sqrt_nonneg _)]

theorem oneCell_variation {P : PhaseData 3} (C : CircleRealization P)
    (ρ : ℝ) (m : ℕ) :
    (Finset.range (m + 1)).sum (fun j => ‖oneCell C ρ m j‖) =
      Real.sqrt (energyAt C ρ m) := by
  classical
  rw [Finset.sum_eq_single 0]
  · exact oneCell_norm_zero C ρ m
  · intro j _ hj
    simp [oneCell, hj]
  · intro hn
    exact (hn (Finset.mem_range.mpr (Nat.zero_lt_succ m))).elim

/-- Actual one-cell construction from the small-circle admission. -/
def packetOfAdmission {P : PhaseData 3} (C : CircleRealization P)
    (ρ : ℝ) (H : SmallCircleAdmission C ρ) : SmallScalarHVRPacket C ρ where
  cell := oneCell C ρ
  normReadout := oneCell_norm_zero C ρ
  cofinalGrowth := by
    intro ε hε N
    obtain ⟨m, hm, hs⟩ := H ε hε N
    refine ⟨m, hm, ?_⟩
    rw [oneCell_variation]
    exact hs

theorem smallCircle_of_packet {P : PhaseData 3}
    {C : CircleRealization P} {ρ : ℝ} (H : SmallScalarHVRPacket C ρ) :
    SmallCircleAdmission C ρ := by
  intro ε hε N
  obtain ⟨m, hm, hV⟩ := H.cofinalGrowth ε hε N
  have hcell : Real.sqrt (energyAt C ρ m) ≤
      (Finset.range (m + 1)).sum (fun j => ‖H.cell m j‖) := by
    rw [← H.normReadout m]
    exact Finset.single_le_sum (fun j _ => norm_nonneg (H.cell m j))
      (Finset.mem_range.mpr (Nat.zero_lt_succ m))
  refine ⟨m, hm, ?_⟩
  exact (Real.log_le_log
    (add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _))
    (add_le_add (le_refl (1 : ℝ)) hcell)).trans hV

theorem ZETA7_MINOR_ARC_TO_O4 {P : PhaseData 3}
    (C : CircleRealization P)
    (T : MellinPointwiseInput P C radius)
    (A : AHVRPNT_ZETA7_POSITIVE_MINOR_ARC_SAVING P) :
    Nonempty (SmallScalarHVRPacket C radius) :=
  ⟨packetOfAdmission C radius (minorArc_to_smallCircle C T A)⟩

/-- The paper Jensen lower rate on log(1+sqrt(E))/m for k=3. -/
def jensenRateAt (ρ : ℝ) : ℝ := 24 * ρ * Real.log 2 / Real.pi

theorem jensenRateAt_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < jensenRateAt ρ := by
  unfold jensenRateAt
  exact div_pos (mul_pos (mul_pos (by norm_num) hρ)
    (Real.log_pos (by norm_num))) Real.pi_pos

/-- New-radius analytic provider. The old radius-1/4 JensenInput cannot
be used automatically on a smaller circle. -/
def JensenInputAt (P : PhaseData 3) (C : CircleRealization P)
    (ρ : ℝ) : Prop :=
  NearPrincipal P → ∀ c : ℝ, 0 < c → c < jensenRateAt ρ →
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      c * (m : ℝ) ≤ Real.log (1 + Real.sqrt (energyAt C ρ m))

theorem ZETA7_IRRATIONAL_OF_SMALL_CIRCLE {P : PhaseData 3}
    (C : CircleRealization P) {ρ : ℝ} (hρ : 0 < ρ)
    (J : JensenInputAt P C ρ) (H : SmallCircleAdmission C ρ) :
    Irrational (oddZeta 3) := by
  classical
  by_contra hn
  let c : ℝ := jensenRateAt ρ / 2
  have hc : 0 < c := half_pos (jensenRateAt_pos hρ)
  have hcr : c < jensenRateAt ρ := half_lt_self (jensenRateAt_pos hρ)
  obtain ⟨M, hM⟩ := J (nearPrincipal_of_not_irrational P hn) c hc hcr
  obtain ⟨m, hm, hs⟩ := H (c / 2) (half_pos hc) (max M 1)
  have hmM : M ≤ m := (le_max_left M 1).trans hm
  have hm1 : 1 ≤ m := (le_max_right M 1).trans hm
  have hmpos : 0 < (m : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm1)
  have hbig := hM m hmM
  have hlt : (c / 2) * (m : ℝ) < c * (m : ℝ) :=
    mul_lt_mul_of_pos_right (half_lt_self hc) hmpos
  exact (not_lt_of_ge (hbig.trans hs)) hlt

/-- Main weight-seven specialization: only explicit mathematical providers.
The actual minor-arc estimate remains the new arithmetic obligation. -/
theorem AHVRPNT_ZETA7_IRRATIONALITY_FROM_MINOR_ARC_SAVING
    (P : PhaseData 3) (C : CircleRealization P)
    (T : MellinPointwiseInput P C radius)
    (J : JensenInputAt P C radius)
    (A : AHVRPNT_ZETA7_POSITIVE_MINOR_ARC_SAVING P) :
    Irrational (oddZeta 3) := by
  obtain ⟨H⟩ := ZETA7_MINOR_ARC_TO_O4 C T A
  exact ZETA7_IRRATIONAL_OF_SMALL_CIRCLE C radius_pos J (smallCircle_of_packet H)

end AttackOnZeta.Zeta7SmallCircle
