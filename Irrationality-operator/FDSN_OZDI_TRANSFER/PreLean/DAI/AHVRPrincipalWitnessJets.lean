import AHVRPrimeMoments
import FDSN_OZDI_TRANSFER.PreLean.DAI.AHVRPrincipalXiJets

/-!
# Principal CharacterWitness to the two shift responses

This optional module uses the actual AHVR source. No existence of a
CharacterWitness or vanishing of a relation response is postulated here.
-/

noncomputable section

namespace FDSNOZDITransfer.PreLean.DAI

open Filter CX01OZDI AHVR.PrimeReconstruction
open scoped Topology BigOperators

private abbrev chiOne : DirichletCharacter ℂ 1 := 1

variable {ι : Type} {γ : ι → ℝ}

theorem completion_one_eq_principalXi :
    AHVR.Character.completion chiOne = principalXi := by
  classical
  funext z
  simp [AHVR.Character.completion, chiOne, principalXi, OverflowResidueRH.entireRiemannXi]

theorem principalXi_real (x : ℝ) :
    ((principalXi (x : ℂ)).re : ℂ) = principalXi (x : ℂ) := by
  apply Complex.conj_eq_iff_re.mp
  have h := OverflowResidueRH.EntireXi.schwarzReflection_holds (x : ℂ)
  simpa only [Complex.star_def, Complex.conj_ofReal, principalXi,
    OverflowResidueRH.entireRiemannXi] using h.symm

theorem principalXiResponse_real (x : ℝ) :
    ((principalXiResponse (x : ℂ)).re : ℂ) = principalXiResponse (x : ℂ) := by
  have hf := (principalXi_analyticAt (x : ℂ)).differentiableAt.hasDerivAt
  have he : (fun y : ℝ => ((principalXi (y : ℂ)).re : ℂ)) =ᶠ[𝓝 x]
      (fun y : ℝ => principalXi (y : ℂ)) := Eventually.of_forall principalXi_real
  have hd : ((deriv principalXi (x : ℂ)).re : ℂ) = deriv principalXi (x : ℂ) :=
    hf.real_of_complex.ofReal_comp.deriv.symm.trans
      (he.deriv_eq.trans hf.comp_ofReal.deriv)
  apply Complex.conj_eq_iff_re.mp
  change (starRingEnd ℂ) (deriv principalXi (x : ℂ) / principalXi (x : ℂ)) =
    deriv principalXi (x : ℂ) / principalXi (x : ℂ)
  rw [map_div₀, Complex.conj_eq_iff_re.mpr hd,
    Complex.conj_eq_iff_re.mpr (principalXi_real x)]

/-- The witness indexes occurrences. Repeated ordinates stay repeated. -/
def principalTrace (γ : ι → ℝ) (x : ℝ) : ℂ :=
  ((∑' i, (x - 1 / 2) / ((γ i) ^ 2 + (x - 1 / 2) ^ 2) : ℝ) : ℂ)

theorem principalTrace_eq_response (W : AHVR.CharacterWitness chiOne ι γ)
    (x : ℝ) (hx : 1 < x) : principalTrace γ x = principalXiResponse (x : ℂ) := by
  have hp := poissonIdentity_of_characterWitness W 0 (x - 1 / 2) (by linarith)
  have hc : AHVR.chart (x - 1 / 2) 0 = (x : ℂ) := by
    apply Complex.ext
    · change 1 / 2 + (x - 1 / 2) = x
      ring
    · rfl
  have he := hp.tsum_eq
  simp only [hc, zero_sub, neg_sq, AHVR.characterResponse,
    completion_one_eq_principalXi] at he
  unfold principalTrace
  rw [he]
  exact principalXiResponse_real x

theorem principalTrace_jet_eq (W : AHVR.CharacterWitness chiOne ι γ)
    (m : ℕ) {x : ℝ} (hx : 1 < x) :
    iteratedDeriv m (principalTrace γ) x =
      iteratedDeriv m principalXiResponse (x : ℂ) :=
  principalXiResponse_real_jets (principalTrace_eq_response W) m x hx

/-- The weighted response is correction minus trace. -/
theorem signed_moment_eq_correction_sub_trace (W : AHVR.CharacterWitness chiOne ι γ)
    (m : ℕ) {x : ℝ} (hx : 1 < x) :
    (-1 : ℂ) ^ m * primePowerMoment chiOne m (x : ℂ) =
      iteratedDeriv m (eulerCorrection chiOne) (x : ℂ) -
        iteratedDeriv m (principalTrace γ) x := by
  have hx' : 1 < (x : ℂ).re := hx
  have hu : {z : ℂ | 1 < z.re} ∈ 𝓝 (x : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hx'
  have hg : eulerGermValue chiOne =ᶠ[𝓝 (x : ℂ)] principalXiResponse := by
    filter_upwards [hu] with z hz
    rw [eulerGermValue_eq_response chiOne DirichletCharacter.isPrimitive_one_level_one hz,
      AHVR.characterResponse, completion_one_eq_principalXi]
    <;> rfl
  rw [principalTrace_jet_eq W m hx, ← Filter.EventuallyEq.iteratedDeriv_eq m hg,
    eulerGerm_iteratedDeriv_eq_primePowerMoment chiOne
      DirichletCharacter.isPrimitive_one_level_one m hx', sub_sub_cancel]

/-- Ordinary zeta derivatives use the Bell table and the inverse completion. -/
def principalTraceZetaJet (γ : ι → ℝ) (m : ℕ) (x : ℝ) : ℂ :=
  ∑ r ∈ Finset.range (m + 1), (m.choose r : ℂ) *
    iteratedDeriv (m - r) principalArch (x : ℂ) *
    principalXiTable (principalTrace γ) x m r

theorem principalTraceZetaJet_eq (W : AHVR.CharacterWitness chiOne ι γ)
    (m : ℕ) {x : ℝ} (hx : 1 < x) :
    principalTraceZetaJet γ m x = iteratedDeriv m riemannZeta (x : ℂ) := by
  refine Eq.trans ?_ (principalXiProvider.leibniz (x : ℂ) m hx).symm
  unfold principalTraceZetaJet
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [principalXiTable_eq (principalTrace_eq_response W) hx m r
    (Nat.le_of_lt_succ (Finset.mem_range.mp hr))]
  <;> rfl

def principalWitnessShiftJet (γ : ι → ℝ) (i : Index) (a : ℕ) : ℂ :=
  principalTraceZetaJet γ i.2 (2 * (i.1 : ℝ) + 2 * (a : ℝ) + 3)

theorem principalWitnessShiftJet_eq (W : AHVR.CharacterWitness chiOne ι γ)
    (i : Index) (a : ℕ) : principalWitnessShiftJet γ i a = pfaShiftJet i a := by
  have hx : 1 < 2 * (i.1 : ℝ) + 2 * (a : ℝ) + 3 := by
    have hi : 0 ≤ (i.1 : ℝ) := Nat.cast_nonneg _
    have ha : 0 ≤ (a : ℝ) := Nat.cast_nonneg _
    linarith
  unfold principalWitnessShiftJet pfaShiftJet
  rw [principalTraceZetaJet_eq W i.2 hx]
  push_cast
  <;> rfl

/-- This consumes a detector and a separate zero pairing on its selected shifts. -/
theorem gradient_zero_of_principal_witness_block (W : AHVR.CharacterWitness chiOne ι γ)
    (P : Poly) (I : Finset Index) (D : PFAFiniteShiftDetector I)
    (hBlock : ∀ a ∈ D.shifts,
      (∑ i ∈ I, gradient P i * principalWitnessShiftJet γ i a) = 0) :
    ∀ i ∈ I, gradient P i = 0 := by
  apply gradient_zero_of_finite_pfa_shift_block P I D
  intro a ha
  simpa only [pfaShiftBlockResponse, principalWitnessShiftJet_eq W] using hBlock a ha

#print axioms principalTrace_eq_response
#print axioms signed_moment_eq_correction_sub_trace
#print axioms principalTraceZetaJet_eq
#print axioms gradient_zero_of_principal_witness_block

end FDSNOZDITransfer.PreLean.DAI
