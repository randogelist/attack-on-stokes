import H12_SIGMA_SMALL_INSTANTIATION

set_option autoImplicit false

noncomputable section

namespace H12SigmaHierarchyInstantiation

open H12FourierFoundations
open H12SpectralEnergyBridge

/--
Complex Fourier carrier for homogeneous `H^(1/2)` solenoidal data on the
unit three-torus.  The zero Fourier coefficient is unrestricted.
-/
structure H12SigmaCarrier where
  coeff : Mode3 → CVec3
  solenoidal : ∀ k : Mode3, SolenoidalAt k (coeff k)
  hhalfSummable : Summable (hhalfTerm coeff)

/-- Fourier conjugation symmetry defining the real-valued slice. -/
def FourierReal (u : H12SigmaCarrier) : Prop :=
  ∀ k : Mode3, ∀ i : Fin 3,
    u.coeff (-k) i = star (u.coeff k i)

/-- Real-valued divergence-free homogeneous `H^(1/2)_sigma`. -/
abbrev H12Sigma :=
  {u : H12SigmaCarrier // FourierReal u}

/-- Mean-zero real-valued divergence-free homogeneous `H^(1/2)_(sigma,0)`. -/
abbrev H12Sigma0 :=
  {u : H12Sigma // u.1.coeff 0 = 0}

/-- Homogeneous critical norm on the real solenoidal Fourier space. -/
noncomputable def hhalfNorm (u : H12Sigma) : ℝ :=
  Real.sqrt (hhalfSq u.1.coeff)

theorem hhalfNorm_nonneg (u : H12Sigma) :
    0 ≤ hhalfNorm u := by
  exact Real.sqrt_nonneg _

theorem hhalfNorm_sq (u : H12Sigma) :
    hhalfNorm u ^ 2 = hhalfSq u.1.coeff := by
  unfold hhalfNorm
  exact Real.sq_sqrt (tsum_nonneg (fun k => hhalfTerm_nonneg u.1.coeff k))

/-- Radius `nu/(8*C3^3)` inherited from the certified critical package. -/
def smallRadius (ν C3 : ℝ) : ℝ :=
  H12SigmaSmallInstantiation.h12SigmaSmallRadius ν C3

/-- Radius `nu/(4*C3^3)` inherited from the certified absorption package. -/
def bootstrapRadius (ν C3 : ℝ) : ℝ :=
  H12SigmaSmallInstantiation.h12SigmaBootstrapRadius ν C3

theorem smallRadius_eq (ν C3 : ℝ) :
    smallRadius ν C3 = ν / (8 * C3 ^ 3) := by
  simpa [smallRadius] using
    H12SigmaSmallInstantiation.h12SigmaSmallRadius_eq ν C3

theorem bootstrapRadius_eq (ν C3 : ℝ) :
    bootstrapRadius ν C3 = ν / (4 * C3 ^ 3) := by
  simpa [bootstrapRadius] using
    H12SigmaSmallInstantiation.h12SigmaBootstrapRadius_eq ν C3

/-- Small real-valued solenoidal class; the zero mode remains unrestricted. -/
abbrev H12SigmaSmall (ν C3 : ℝ) :=
  {u : H12Sigma // hhalfNorm u < smallRadius ν C3}

/--
Mean-zero small class, defined literally as the mean-zero subtype of
`H12SigmaSmall`.
-/
abbrev H12Sigma0Small (ν C3 : ℝ) :=
  {u : H12SigmaSmall ν C3 // u.1.1.coeff 0 = 0}

/-- Canonical inclusion `H^(1/2)_(sigma,0) -> H^(1/2)_sigma`. -/
def H12_SIGMA0_TO_SIGMA (u : H12Sigma0) : H12Sigma :=
  u.1

/-- Canonical inclusion `H^(1/2)_(sigma,small) -> H^(1/2)_sigma`. -/
def H12_SIGMA_SMALL_TO_SIGMA
    {ν C3 : ℝ} (u : H12SigmaSmall ν C3) : H12Sigma :=
  u.1

/-- Canonical inclusion from the intersection to the small class. -/
def H12_SIGMA0_SMALL_TO_SIGMA_SMALL
    {ν C3 : ℝ} (u : H12Sigma0Small ν C3) :
    H12SigmaSmall ν C3 :=
  u.1

/-- Canonical inclusion from the intersection to the mean-zero class. -/
def H12_SIGMA0_SMALL_TO_SIGMA0
    {ν C3 : ℝ} (u : H12Sigma0Small ν C3) :
    H12Sigma0 :=
  ⟨u.1.1, u.2⟩

/-- Canonical inclusion from the intersection to the full solenoidal class. -/
def H12_SIGMA0_SMALL_TO_SIGMA
    {ν C3 : ℝ} (u : H12Sigma0Small ν C3) :
    H12Sigma :=
  u.1.1

/-- Conversion of the new mean-zero real space to the prior A-tier carrier. -/
def sigma0ToLegacyDatum (u : H12Sigma0) : H12Datum where
  coeff := u.1.1.coeff
  meanZero := u.2
  solenoidal := u.1.1.solenoidal
  hhalfSummable := u.1.1.hhalfSummable

/-- Conversion of the new intersection to the prior certified small subtype. -/
def sigma0SmallToLegacySmall
    {ν C3 : ℝ} (u : H12Sigma0Small ν C3) :
    H12SigmaSmallInstantiation.H12SigmaSmall ν C3 := by
  refine ⟨sigma0ToLegacyDatum (H12_SIGMA0_SMALL_TO_SIGMA0 u), ?_⟩
  change hhalfNorm u.1.1 < smallRadius ν C3
  exact u.1.2

/-- The defining smallness inequality in its explicit radius form. -/
theorem sigma0Small_initialSmall
    {ν C3 : ℝ} (u : H12Sigma0Small ν C3) :
    hhalfNorm (H12_SIGMA0_SMALL_TO_SIGMA u) <
      ν / (8 * C3 ^ 3) := by
  change hhalfNorm u.1.1 < smallRadius ν C3
  exact u.1.2

/-- Prior A-tier small certificate transported to the exact real hierarchy. -/
theorem H12_SIGMA0_SMALL_LEGACY_CERTIFICATE
    {ν C3 : ℝ}
    (hν : 0 < ν) (hC3 : 0 < C3)
    (u : H12Sigma0Small ν C3) :
    H12SigmaSmallInstantiation.SmallCertificate
      ν C3
      (sigma0ToLegacyDatum (H12_SIGMA0_SMALL_TO_SIGMA0 u)) := by
  exact H12SigmaSmallInstantiation.H12_SIGMA_SMALL_INSTANTIATION
    hν hC3 (sigma0SmallToLegacySmall u)

/-- Exact proposition exported by the four-space hierarchy. -/
structure Sigma0SmallCertificate
    (ν C3 : ℝ) (u : H12Sigma0Small ν C3) : Prop where
  fourierReal : FourierReal (H12_SIGMA0_SMALL_TO_SIGMA u).1
  meanZero : (H12_SIGMA0_SMALL_TO_SIGMA u).1.coeff 0 = 0
  solenoidal :
    ∀ k : Mode3,
      SolenoidalAt k ((H12_SIGMA0_SMALL_TO_SIGMA u).1.coeff k)
  hhalfSummable :
    Summable (hhalfTerm (H12_SIGMA0_SMALL_TO_SIGMA u).1.coeff)
  initialSmall :
    hhalfNorm (H12_SIGMA0_SMALL_TO_SIGMA u) < ν / (8 * C3 ^ 3)
  bootstrapSmall :
    hhalfNorm (H12_SIGMA0_SMALL_TO_SIGMA u) ≤ ν / (4 * C3 ^ 3)

/--
Root hierarchy theorem for
`H12Sigma`, `H12Sigma0`, `H12SigmaSmall`, and `H12Sigma0Small`.
-/
theorem H12_SIGMA_HIERARCHY_INSTANTIATION
    {ν C3 : ℝ}
    (hν : 0 < ν) (hC3 : 0 < C3)
    (u : H12Sigma0Small ν C3) :
    Sigma0SmallCertificate ν C3 u := by
  have hlegacy := H12_SIGMA0_SMALL_LEGACY_CERTIFICATE hν hC3 u
  refine
    { fourierReal := (H12_SIGMA0_SMALL_TO_SIGMA u).2
      meanZero := u.2
      solenoidal := (H12_SIGMA0_SMALL_TO_SIGMA u).1.solenoidal
      hhalfSummable := (H12_SIGMA0_SMALL_TO_SIGMA u).1.hhalfSummable
      initialSmall := sigma0Small_initialSmall u
      bootstrapSmall := ?_ }
  have hboot := hlegacy.bootstrapSmall
  change
    hhalfNorm (H12_SIGMA0_SMALL_TO_SIGMA u) ≤
      ν / (4 * C3 ^ 3) at hboot
  exact hboot

#print axioms H12SigmaHierarchyInstantiation.hhalfNorm_sq
#print axioms H12SigmaHierarchyInstantiation.sigma0Small_initialSmall
#print axioms H12SigmaHierarchyInstantiation.H12_SIGMA0_SMALL_LEGACY_CERTIFICATE
#print axioms H12SigmaHierarchyInstantiation.H12_SIGMA_HIERARCHY_INSTANTIATION

end H12SigmaHierarchyInstantiation
