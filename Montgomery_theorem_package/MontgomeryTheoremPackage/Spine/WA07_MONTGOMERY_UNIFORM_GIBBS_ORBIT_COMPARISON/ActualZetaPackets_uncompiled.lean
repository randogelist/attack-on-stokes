import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.PhaseDefects_uncompiled
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

set_option autoImplicit false
noncomputable section

open Metric Set

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

def zetaCriticalZerosUpToHeightSet (T : ℝ) : Set ℂ :=
  {s | s ∈ riemannZetaZeros ∧ s.re = (1 / 2 : ℝ) ∧ 0 < s.im ∧ s.im ≤ T}

theorem zetaCriticalZerosUpToHeightSet_finite (T : ℝ) :
    (zetaCriticalZerosUpToHeightSet T).Finite := by
  have hcompact :
      IsCompact (closedBall (0 : ℂ) (1 + |T|)) :=
    ProperSpace.isCompact_closedBall (0 : ℂ) (1 + |T|)
  apply hcompact.inter_riemannZetaZeros_finite.subset
  intro s hs
  refine ⟨?_, hs.1⟩
  rw [mem_closedBall, dist_zero_right]
  have hre : |s.re| = (1 / 2 : ℝ) := by
    rw [hs.2.1]
    norm_num
  have him : |s.im| = s.im := abs_of_pos hs.2.2.1
  calc
    ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
    _ = (1 / 2 : ℝ) + s.im := by rw [hre, him]
    _ ≤ 1 + |T| := by
      have hle : s.im ≤ |T| := hs.2.2.2.trans (le_abs_self T)
      linarith

def ZetaCriticalZeroUpToHeight (T : ℝ) : Type :=
  {s : ℂ // s ∈ zetaCriticalZerosUpToHeightSet T}

noncomputable instance zetaCriticalZeroUpToHeight_fintype (T : ℝ) :
    Fintype (ZetaCriticalZeroUpToHeight T) :=
  (zetaCriticalZerosUpToHeightSet_finite T).fintype


/-- Canonical finite reindexing used by every prepared WA07 packet. -/
noncomputable def criticalZeroEquivFin (T : ℝ) :
    ZetaCriticalZeroUpToHeight T ≃
      Fin (Fintype.card (ZetaCriticalZeroUpToHeight T)) :=
  Fintype.equivFin _


/-- Distinct critical-line zeros have distinct ordinates. -/
theorem zetaCriticalZero_ordinate_injective (T : ℝ) :
    Function.Injective (fun s : ZetaCriticalZeroUpToHeight T => s.1.im) := by
  intro s t hIm
  apply Subtype.ext
  apply Complex.ext
  · rw [s.property.2.1, t.property.2.1]
  · exact hIm


/-- Every actual critical-line zero has positive analytic multiplicity. -/
theorem zetaCriticalZero_multiplicity_pos
    {T : ℝ} (s : ZetaCriticalZeroUpToHeight T) :
    0 < analyticOrderNatAt riemannZeta s.1 := by
  have hs_ne_one : s.1 ≠ (1 : ℂ) := by
    intro hs
    have him := congrArg Complex.im hs
    simp at him
    linarith [s.property.2.2.1]
  have hs_mem : s.1 ∈ ({1}ᶜ : Set ℂ) := by
    simpa [Set.mem_compl_iff, Set.mem_singleton_iff]
  have h2_mem : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by simp
  have h2_an := analyticOn_riemannZeta (2 : ℂ) h2_mem
  have h2_ne : riemannZeta (2 : ℂ) ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by norm_num)
  have h2_order_zero :
      analyticOrderAt riemannZeta (2 : ℂ) = 0 :=
    h2_an.analyticOrderAt_eq_zero.mpr h2_ne
  have hfinite :
      analyticOrderAt riemannZeta s.1 ≠ ⊤ := by
    apply analyticOrderAt_ne_top_of_isPreconnected
      analyticOn_riemannZeta
      (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
      h2_mem hs_mem
    rw [h2_order_zero]
    simp
  have hs_an := analyticOn_riemannZeta s.1 hs_mem
  have hnonzero :
      analyticOrderAt riemannZeta s.1 ≠ 0 :=
    hs_an.analyticOrderAt_ne_zero.mpr s.property.1
  have hcast := Nat.cast_analyticOrderNatAt hfinite
  have hnat_ne : analyticOrderNatAt riemannZeta s.1 ≠ 0 := by
    intro hzero
    rw [hzero] at hcast
    simp at hcast
    exact hnonzero hcast.symm
  exact Nat.pos_of_ne_zero hnat_ne

noncomputable def ZetaCriticalOccurrenceUpToHeight (T : ℝ) : Type :=
  Sigma fun s : ZetaCriticalZeroUpToHeight T =>
    Fin (analyticOrderNatAt riemannZeta s.1)

noncomputable instance zetaCriticalOccurrenceUpToHeight_fintype (T : ℝ) :
    Fintype (ZetaCriticalOccurrenceUpToHeight T) :=
  inferInstance

def occurrenceOrdinate {T : ℝ}
    (o : ZetaCriticalOccurrenceUpToHeight T) : ℝ :=
  o.1.1.im

/--
Build a finite sine packet from the DISTINCT actual critical-line zeros.
Analytic multiplicity is absorbed into the coefficient of that one phase
coordinate.  This is essential: multiplicity copies are not independent torus
coordinates.
-/
noncomputable def zetaSinePacketUpToHeight
    (T : ℝ) (sineCoeff : ℝ → ℝ) : FinitePhasePacket := by
  let e := criticalZeroEquivFin T
  exact
    { n := Fintype.card (ZetaCriticalZeroUpToHeight T)
      frequency := fun i => (e.symm i).1.im
      coefficient := fun i =>
        let s := e.symm i
        let m : ℝ := analyticOrderNatAt riemannZeta s.1
        { cosine := 0
          sine := m * sineCoeff s.1.im } }

theorem zetaSinePacket_frequency_pos
    (T : ℝ) (sineCoeff : ℝ → ℝ)
    (i : Fin (zetaSinePacketUpToHeight T sineCoeff).n) :
    0 < (zetaSinePacketUpToHeight T sineCoeff).frequency i := by
  unfold zetaSinePacketUpToHeight
  dsimp
  let e := Fintype.equivFin (ZetaCriticalOccurrenceUpToHeight T)
  change 0 < occurrenceOrdinate (e.symm i)
  exact (e.symm i).1.property.2.2.1

theorem zetaSinePacket_frequency_le
    (T : ℝ) (sineCoeff : ℝ → ℝ)
    (i : Fin (zetaSinePacketUpToHeight T sineCoeff).n) :
    (zetaSinePacketUpToHeight T sineCoeff).frequency i ≤ T := by
  unfold zetaSinePacketUpToHeight
  dsimp
  let e := Fintype.equivFin (ZetaCriticalOccurrenceUpToHeight T)
  change occurrenceOrdinate (e.symm i) ≤ T
  exact (e.symm i).1.property.2.2.2

def signFlip (negative : Bool) (x : ℝ) : ℝ :=
  match negative with
  | false => x
  | true => -x

def upperBlockY (Y : ℕ) : ℝ := (Y : ℝ) + 2

def upperShellHeight (Y shell : ℕ) : ℝ :=
  (2 : ℝ) ^ shell * Real.log (upperBlockY Y)

def upperVarianceProxy (Y shell : ℕ) : ℝ :=
  (1 + |Real.log (2 + upperShellHeight Y shell)|) ^ 2 /
    (1 + upperShellHeight Y shell)

def upperPressureScale (Y shell : ℕ) : ℝ :=
  1 + |Real.log
    (2 + upperBlockY Y * (1 + upperShellHeight Y shell))|

def upperTilt (Y shell : ℕ) : ℝ :=
  Real.sqrt (upperPressureScale Y shell / upperVarianceProxy Y shell)

/-- Li_84 one-sided smoothing radius r_Y = exp(-Y) Y^(-2), with Y shifted away from zero. -/
def upperSmoothingRadius (Y : ℕ) : ℝ :=
  Real.exp (-(upperBlockY Y)) * (upperBlockY Y)⁻²

/-- Explicit Fejer/triangular-kernel Fourier multiplier sinc(r_Y gamma/2)^2. -/
def upperFejerWeight (Y : ℕ) (γ : ℝ) : ℝ :=
  (Real.sinc (upperSmoothingRadius Y * γ / 2)) ^ 2

/-- Li_84 shortened terminal zero height T_Y = exp(Y) Y^4. -/
def upperTerminalHeight (Y : ℕ) : ℝ :=
  Real.exp (upperBlockY Y) * (upperBlockY Y) ^ 4

/--
Actual smoothed dyadic reciprocal-zero packet. The last shell is truncated at
T_Y; the explicit sinc^2 multiplier is nonnegative and corresponds to the
triangular Fejer kernel.
-/
noncomputable def upperShellPacket
    (Y shell : ℕ) (negative : Bool) : FinitePhasePacket :=
  let h := upperShellHeight Y shell
  let T := upperTerminalHeight Y
  zetaSinePacketUpToHeight (min (2 * h) T) fun γ =>
    if h < γ then
      signFlip negative (-2 * upperFejerWeight Y γ / γ)
    else 0

noncomputable def upperShellRequest
    (Y shell : ℕ) (negative : Bool) : GibbsRequest := by
  let B := upperBlockY Y
  refine
    { packet := upperShellPacket Y shell negative
      left := B - 1
      right := 2 * B + 1
      tilt := upperTilt Y shell
      scale := upperPressureScale Y shell
      left_lt_right := ?_
      tilt_nonneg := Real.sqrt_nonneg _
      scale_pos := ?_ }
  · have hB : 0 < B := by
      dsimp [B, upperBlockY]
      positivity
    linarith
  · dsimp [upperPressureScale]
    positivity

def faceHeight (H : ℕ) : ℝ := (H : ℝ) + 2

/--
Actual Fejer positive-face packet with the nonnegative weights retained
explicitly. Each distinct zero coordinate satisfies 0 < gamma <= T.
-/
noncomputable def positiveFaceWeightedPacket (H : ℕ) : WeightedPhasePacket := by
  let T := faceHeight H
  let e := criticalZeroEquivFin T
  refine
    { n := Fintype.card (ZetaCriticalZeroUpToHeight T)
      frequency := fun i => (e.symm i).1.im
      weight := fun i =>
        let s := e.symm i
        let γ := s.1.im
        let m : ℝ := analyticOrderNatAt riemannZeta s.1
        m * (2 * (1 - γ / T) / γ)
      weight_nonneg := ?_ }
  intro i
  let s := e.symm i
  let γ := s.1.im
  let m : ℝ := analyticOrderNatAt riemannZeta s.1
  have hγpos : 0 < γ := s.property.2.2.1
  have hγT : γ ≤ T := s.property.2.2.2
  have hT : 0 < T := by
    dsimp [T, faceHeight]
    positivity
  have hratio : γ / T ≤ 1 := (div_le_one hT).2 hγT
  have hm : 0 ≤ m := by
    dsimp [m]
    positivity
  exact mul_nonneg hm
    (div_nonneg
      (mul_nonneg (by norm_num) (sub_nonneg.mpr hratio))
      hγpos.le)

/-- The actual positive-face sine packet is exactly the weighted defect packet. -/
noncomputable def positiveFacePacket (H : ℕ) : FinitePhasePacket :=
  (positiveFaceWeightedPacket H).toPositiveSinePacket


/-- Exact finite equivalence between face packet indices and distinct zeta zeros. -/
noncomputable def positiveFaceIndexEquivZero (H : ℕ) :
    Fin (positiveFaceWeightedPacket H).n ≃
      ZetaCriticalZeroUpToHeight (faceHeight H) := by
  simpa [positiveFaceWeightedPacket] using
    (criticalZeroEquivFin (faceHeight H)).symm

@[simp] theorem positiveFace_frequency_eq_zero_im
    (H : ℕ) (i : Fin (positiveFaceWeightedPacket H).n) :
    (positiveFaceWeightedPacket H).frequency i =
      (positiveFaceIndexEquivZero H i).1.im := by
  simp [positiveFaceWeightedPacket, positiveFaceIndexEquivZero]

@[simp] theorem positiveFace_weight_eq_zero_formula
    (H : ℕ) (i : Fin (positiveFaceWeightedPacket H).n) :
    (positiveFaceWeightedPacket H).weight i =
      (analyticOrderNatAt riemannZeta
        (positiveFaceIndexEquivZero H i).1 : ℝ) *
      (2 * (1 -
        (positiveFaceIndexEquivZero H i).1.im / faceHeight H) /
        (positiveFaceIndexEquivZero H i).1.im) := by
  simp [positiveFaceWeightedPacket, positiveFaceIndexEquivZero]

/--
Critical thermodynamic face tilt.  For reciprocal-zero weights this is the
Lamzouri/independent-model scale T/log T up to the harmless +1 regularization.
-/
def faceTilt (H : ℕ) : ℝ :=
  faceHeight H / (1 + |Real.log (faceHeight H)|)

def facePressureScale (H : ℕ) : ℝ :=
  faceTilt H * (1 + |Real.log (faceHeight H)|) ^ 2

/-- Critical-time exponent 1 + 1/(slack+1), decreasing to one. -/
def faceTimeExponent (slack : ℕ) : ℝ :=
  1 + 1 / ((slack : ℝ) + 1)

/-- Time-block scale exp(T^(1+1/(slack+1))). -/
def faceBlockY (slack H : ℕ) : ℝ :=
  Real.exp (Real.rpow (faceHeight H) (faceTimeExponent slack))

noncomputable def positiveFaceRequest (slack H : ℕ) : GibbsRequest := by
  let T := faceHeight H
  let Y := faceBlockY slack H
  refine
    { packet := positiveFacePacket H
      left := Y - 1
      right := 2 * Y + 1
      tilt := faceTilt H
      scale := facePressureScale H
      left_lt_right := ?_
      tilt_nonneg := ?_
      scale_pos := ?_ }
  · have hY : 0 < Y := by
      dsimp [Y, faceBlockY]
      exact Real.exp_pos _
    linarith
  · dsimp [faceTilt, faceHeight]
    positivity
  · dsimp [facePressureScale, faceTilt, faceHeight]
    positivity

def upperShellActive (Y shell : ℕ) : Prop :=
  upperShellHeight Y shell < upperTerminalHeight Y

def positiveFaceActive (H : ℕ) : Prop := 2 ≤ H

noncomputable def canonicalRequest : CriticalIndex → GibbsRequest
  | .upperShell Y shell negative => upperShellRequest Y shell negative
  | .positiveFace slack H => positiveFaceRequest slack H

def canonicalActive : CriticalIndex → Prop
  | .upperShell Y shell _ => upperShellActive Y shell
  | .positiveFace _ H => positiveFaceActive H

def canonicalComplexity : CriticalIndex → ℕ
  | .upperShell Y _ _ => Y
  | .positiveFace _ H => H

noncomputable def canonicalMontgomeryCriticalFamily : MontgomeryCriticalFamily where
  request := canonicalRequest
  active := canonicalActive
  complexity := canonicalComplexity

abbrev CanonicalWA07 : Prop :=
  UniformGibbsOrbitComparison canonicalMontgomeryCriticalFamily

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
