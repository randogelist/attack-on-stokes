import RHRed.GIGAGP_E01.CX_GIGA_GP
import RHRed.GIGAGP_E01.Spine.Rows

/-!
PreLean: construct ONE particular fixed scalar from the actual paired
GPEnvelope multipliers. The row/twist selection and the two multipliers
are defined before the reduced-norm certificate. This does not identify
any previously prescribed external analytic A0 or Zplus with these choices.
-/
set_option autoImplicit false

namespace GPArithmetic.M149Envelope
open Finset Real LinearMap Submodule LevelPlaces.LevelForm
noncomputable section

def rowVolume {Q : Parameters} (D : Data Q) (l : ℕ) : ℝ :=
  l * (D.mainHeight - D.m * D.remainder + D.logB * D.budget)

structure RowChoice {Q : Parameters} (D : Data Q) where
  l : ℕ
  nt : ℕ
  y : Fin l → D.rows
  δ : ℝ
  theta : PrimePadicIso → D.MFoldTwist
  independent : LinearIndependent ℂ y
  large : (1 - 4 / D.b ^ 2) * D.rowDim ≤ l
  budget : δ ≤ 5 * D.rowDim * log (1 + D.b ^ 2) * D.budget
  index : D.GPIndexLe y nt δ
  volume : ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp (rowVolume D l)
  fit : D.GPFit theta

theorem rowChoice_nonempty {Q : Parameters} (D : Data Q) :
    Nonempty (RowChoice D) := by
  obtain ⟨theta, fit⟩ := D.exists_gpFit
  obtain ⟨l, y, hi, hl, ⟨nt, δ, hδ, hI⟩, hV⟩ := D.gp_family
  exact ⟨⟨l, nt, y, δ, theta, hi, hl, hδ, hI, hV, fit⟩⟩

def selectedRows {Q : Parameters} (D : Data Q) : RowChoice D :=
  Classical.choice (rowChoice_nonempty D)

def directCost {Q : Parameters} (D : Data Q) (nt p : ℕ) : ℝ :=
  2 * D.gpIndex nt p + 4 * (D.rowDim : ℝ) * D.m * D.m * D.t * D.gpUnit p

def inverseCost {Q : Parameters} (D : Data Q) (p : ℕ) : ℝ :=
  D.m * D.gpLiftCost p + D.rowDim * ((D.m : ℝ) * D.m * D.t * D.gpUnit p)

-- Expose the witness of a GPEnvelope without choosing a later norm certificate.
def HasEnvelopeBounds (a : ℝ) (b : ℕ → ℝ) (z : PrimePadicIso → ℂ)
    (H : ℂ) : Prop :=
  H ≠ 0 ∧ (∀ σ : ℂ ≃+* ℂ, ‖σ H‖ ≤ exp a) ∧
    ∀ i : PrimePadicIso, ‖i.2 (H * z i)‖ ≤ exp (b i.1.val)

def selectMultiplier {a : ℝ} {b : ℕ → ℝ} {z : PrimePadicIso → ℂ}
    (h : GPEnvelope a b z) : ℂ :=
  Classical.choose (show ∃ H, HasEnvelopeBounds a b z H from h)

theorem selectMultiplier_spec {a : ℝ} {b : ℕ → ℝ} {z : PrimePadicIso → ℂ}
    (h : GPEnvelope a b z) : HasEnvelopeBounds a b z (selectMultiplier h) :=
  Classical.choose_spec (show ∃ H, HasEnvelopeBounds a b z H from h)

def qDir {Q : Parameters} {D : Data Q} (R : RowChoice D)
    (i : PrimePadicIso) : ℂ :=
  D.𝔷 (R.theta i) / D.𝔷 (1 : D.MFoldTwist)

def qInv {Q : Parameters} {D : Data Q} (R : RowChoice D)
    (i : PrimePadicIso) : ℂ :=
  D.𝔷 (1 : D.MFoldTwist) / D.𝔷 (R.theta i)

theorem directEnvelope {Q : Parameters} {D : Data Q} (R : RowChoice D) :
    GPEnvelope (rowVolume D R.l + D.rowDim * D.b)
      (directCost D R.nt) (qDir R) :=
  Data.gp_direct R.independent R.large R.index R.volume R.fit

theorem inverseEnvelope {Q : Parameters} {D : Data Q} (R : RowChoice D) :
    GPEnvelope (D.m * D.gpLiftArch) (inverseCost D) (qInv R) :=
  Data.gp_inverse R.fit

def Hdir {Q : Parameters} {D : Data Q} (R : RowChoice D) : ℂ :=
  selectMultiplier (directEnvelope R)

def Hinv {Q : Parameters} {D : Data Q} (R : RowChoice D) : ℂ :=
  selectMultiplier (inverseEnvelope R)

theorem Hdir_spec {Q : Parameters} {D : Data Q} (R : RowChoice D) :
    HasEnvelopeBounds (rowVolume D R.l + D.rowDim * D.b)
      (directCost D R.nt) (qDir R) (Hdir R) :=
  selectMultiplier_spec (directEnvelope R)

theorem Hinv_spec {Q : Parameters} {D : Data Q} (R : RowChoice D) :
    HasEnvelopeBounds (D.m * D.gpLiftArch) (inverseCost D)
      (qInv R) (Hinv R) :=
  selectMultiplier_spec (inverseEnvelope R)

-- These are named factors of the SAME scalar, not two certificate witnesses.
def A0At {Q : Parameters} {D : Data Q} (R : RowChoice D) : ℂ := gpPplus D * Hdir R

def ZplusAt {Q : Parameters} {D : Data Q} (R : RowChoice D) : ℂ := Hinv R

theorem q_cancel {Q : Parameters} {D : Data Q} (R : RowChoice D)
    (i : PrimePadicIso) : qDir R i * qInv R i = 1 := by
  obtain ⟨_, _, hZ⟩ := D.gp_volume
  unfold qDir qInv
  field_simp [(hZ (R.theta i)).1, (hZ 1).1]

-- Do not impose equality to the chosen witnesses on externally prescribed
-- factors. Any actual pair satisfying these same envelopes suffices.
theorem envelope_product_local_of_bounds {Q : Parameters} {D : Data Q}
    (R : RowChoice D) (H K : ℂ)
    (hd : HasEnvelopeBounds (rowVolume D R.l + D.rowDim * D.b)
      (directCost D R.nt) (qDir R) H)
    (hi : HasEnvelopeBounds (D.m * D.gpLiftArch) (inverseCost D) (qInv R) K)
    (i : PrimePadicIso) :
    ‖i.2 (H * K)‖ ≤ exp (directCost D R.nt i.1.val + inverseCost D i.1.val) := by
  have e : H * K = (H * qDir R i) * (K * qInv R i) := by
    calc
      _ = (H * K) * (qDir R i * qInv R i) := by rw [q_cancel R i, mul_one]
      _ = _ := by ring
  rw [e, map_mul, norm_mul, exp_add]
  exact mul_le_mul (hd.2.2 i) (hi.2.2 i) (norm_nonneg _) (exp_pos _).le

theorem factor_admission_of_bounds {Q : Parameters} {D : Data Q}
    (R : RowChoice D) (H K : ℂ)
    (hd : HasEnvelopeBounds (rowVolume D R.l + D.rowDim * D.b)
      (directCost D R.nt) (qDir R) H)
    (hi : HasEnvelopeBounds (D.m * D.gpLiftArch) (inverseCost D) (qInv R) K) :
    FixedScalarGIGAAdmission D ((gpPplus D * H) * K) := by
  have hindex : D.GPIndexLe R.y R.nt
      (5 * D.rowDim * log (1 + D.b ^ 2) * D.budget) :=
    ⟨fun U => (R.index.1 U).trans R.budget, R.index.2⟩
  refine ⟨R.l, R.nt, R.y, R.independent, R.large, hindex, ?_, ?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero (gpPplus_ne D) hd.1) hi.1
  · intro σ
    rw [map_mul, map_mul, norm_mul, norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    change ‖σ H‖ * ‖σ K‖ ≤
      exp ((rowVolume D R.l + D.rowDim * D.b) + D.m * D.gpLiftArch)
    rw [exp_add]
    exact mul_le_mul (hd.2.1 σ) (hi.2.1 σ) (norm_nonneg _) (exp_pos _).le
  · intro i
    rw [mul_assoc, map_mul, norm_mul]
    refine (mul_le_mul (gp_forced D i) (envelope_product_local_of_bounds R H K hd hi i)
      (norm_nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp, add_comm, ← sub_eq_add_neg]
    exact gp_absorb D R.nt _

theorem factor_admission {Q : Parameters} {D : Data Q} (R : RowChoice D) :
    FixedScalarGIGAAdmission D (A0At R * ZplusAt R) :=
  factor_admission_of_bounds R (Hdir R) (Hinv R) (Hdir_spec R) (Hinv_spec R)

-- Freeze the selection before invoking the native-certificate theorem.
def A0 {Q : Parameters} (D : Data Q) : ℂ := A0At (selectedRows D)

def Zplus {Q : Parameters} (D : Data Q) : ℂ := ZplusAt (selectedRows D)

def envelopeW (Q : Parameters) (D : Data Q) : ℂ := A0 D * Zplus D

theorem envelope_CX : CX_GIGA_GP envelopeW := by
  intro Q D
  exact factor_admission (selectedRows D)

theorem envelope_native {Q : Parameters} (D : Data Q) :
    NativeGIGACertificate D (envelopeW Q D) :=
  cx_giga_gp_nativeCertificate envelope_CX Q D

-- Transfer to a pre-existing, prescribed scalar ONLY after proving identity.
theorem prescribed_CX_of_identity
    (W : (Q : Parameters) → Data Q → ℂ)
    (hW : ∀ Q D, W Q D = envelopeW Q D) : CX_GIGA_GP W := by
  intro Q D
  rw [hW Q D]
  exact envelope_CX Q D

-- The useful receiving gate for arbitrary pre-existing analytic factors.
-- One common row/twist choice must verify BOTH named factors, not a
-- fresh witness substituted for either factor.
def PrescribedFactorBounds
    (A Z : (Q : Parameters) → Data Q → ℂ) : Prop :=
  ∀ (Q : Parameters) (D : Data Q), ∃ (R : RowChoice D) (H K : ℂ),
    A Q D = gpPplus D * H ∧ Z Q D = K ∧
    HasEnvelopeBounds (rowVolume D R.l + D.rowDim * D.b)
      (directCost D R.nt) (qDir R) H ∧
    HasEnvelopeBounds (D.m * D.gpLiftArch) (inverseCost D) (qInv R) K

theorem prescribed_CX_of_factor_bounds
    (A Z : (Q : Parameters) → Data Q → ℂ)
    (h : PrescribedFactorBounds A Z) :
    CX_GIGA_GP (fun Q D => A Q D * Z Q D) := by
  intro Q D
  obtain ⟨R, H, K, hA, hZ, hd, hi⟩ := h Q D
  change FixedScalarGIGAAdmission D (A Q D * Z Q D)
  rw [hA, hZ]
  exact factor_admission_of_bounds R H K hd hi

#print axioms GPArithmetic.M149Envelope.factor_admission_of_bounds
#print axioms GPArithmetic.M149Envelope.prescribed_CX_of_factor_bounds
#print axioms GPArithmetic.M149Envelope.factor_admission
#print axioms GPArithmetic.M149Envelope.envelope_CX
#print axioms GPArithmetic.M149Envelope.envelope_native
#print axioms GPArithmetic.M149Envelope.prescribed_CX_of_identity
end
end GPArithmetic.M149Envelope
