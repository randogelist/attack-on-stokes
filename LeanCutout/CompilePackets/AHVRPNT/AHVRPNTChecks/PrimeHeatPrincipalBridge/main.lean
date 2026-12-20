import AHVRPNTChecks.PrimeHeatPrincipalBridge.Spine.FirstCertificate
import AHVRPNTChecks.PrimeHeatPrincipalBridge.Spine.CoeffRows
import AHVRPNTChecks.PrimeHeatPrincipalBridge.Spine.Converse

/-! Principal AHVRPNT. This root lives in the release workspace.
Neither A21 nor the historical principal witness is a premise of the
forward theorems. All approximation and localization inputs are explicit. -/

noncomputable section
open Filter OverflowResidueRH
open scoped Topology CompactlySupported

namespace AHVR.PrimeReconstruction.HeatLink
open PrimeRadialHeatIsometry.PrincipalBridge

theorem PRINCIPAL_A21_A28_IFF_RIGHT :
    (ContinuedPrimeReconstruction (1 : DirichletCharacter ℂ 1) ∧
        ∀ f : C_c(ℝ, ℝ),
          Tendsto (fun X : ℕ => weightedStatistic
            (fun t => (primeMomentResponse (1 : DirichletCharacter ℂ 1) (width X) t).re) f)
            atTop (𝓝 (zeroStatistic (1 : DirichletCharacter ℂ 1) f))) ↔
      (∀ s : ℂ, 1/2 < s.re → entireRiemannXi s ≠ 0) :=
  principal_iff_right

theorem PRINCIPAL_A21_A28_IFF_RH : PrincipalPair ↔ _root_.RiemannHypothesis := by
  constructor
  · intro h
    exact rh_of_right (principal_iff_right.mp h)
  · intro hr
    apply pair_of_right
    intro s hs hz
    have he := riemannHypothesis_iff_entireRiemannXi_zeros_on_critical_line.mp hr s hz
    exact (ne_of_gt hs) he

theorem PRINCIPAL_OF_PREFIXES (h : SmallPrefixes) :
    PrincipalPair ∧ ∀ t a : ℝ, 0 < a → a < 3 → A27At a t := by
  have hn : RightXi := fun _ hs => right_of_smallPrefixes h hs
  exact ⟨pair_of_right hn, fun t _ ha ha' => a27_of_right hn t ha ha'⟩

theorem PRINCIPAL_OF_HARDY (h : SmallHardy) : PrincipalPair :=
  pair_of_right (fun _ hs => right_of_smallHardy h hs)

theorem PRINCIPAL_OF_TRIALS {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (h : Realizes H) (hs : SmallTrials) : PrincipalPair :=
  PRINCIPAL_OF_HARDY (hardy_of_smallTrials h hs)

theorem PRINCIPAL_OF_GRAMS {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (h : Realizes H) (hlim : Tendsto defect atTop (𝓝 0)) : PrincipalPair :=
  PRINCIPAL_OF_HARDY (hardy_of_smallGrams h (smallGrams_of_limit hlim))

theorem PRINCIPAL_OF_ZERO_DEFECT (hz : hardyDefect = 0) :
    PrincipalPair ∧ ∀ t a : ℝ, 0 < a → a < 3 → A27At a t :=
  PRINCIPAL_OF_PREFIXES (smallPrefixes_iff_defect_zero.mpr hz)

theorem PRINCIPAL_OF_SMALL_GRAMS {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (h : Realizes H) (hs : SmallGrams) :
    PrincipalPair ∧ ∀ t a : ℝ, 0 < a → a < 3 → A27At a t :=
  PRINCIPAL_OF_PREFIXES (smallPrefixes_iff_smallHardy.mpr (hardy_of_smallGrams h hs))

/-- This is the interface supplied by one measured fourth-power exponent
in the separate arithmetic project. -/
theorem A27_OF_RIGHT_AT {a b t : ℝ}
    (hn : ∀ s : ℂ, a < s.re → entireRiemannXi s ≠ 0)
    (hb : a-1/2 < b) (hb' : b < 7/2-a) :
    HasSum (primeMomentTerm unitChar b t) (characterResponse unitChar (chart b t)) := by
  change A27At b t
  apply a27_of_disk (r := 2-a)
  · intro s hs
    have hleft := (Complex.abs_re_le_norm (s - taylorCenter t)).trans_lt
      (mem_ball_iff_norm.mp hs)
    change |s.re - 2| < 2-a at hleft
    exact hn s (by linarith only [(abs_lt.mp hleft).1])
  · rw [abs_lt]
    constructor <;> linarith only [hb, hb']

theorem LOCAL_A27_OF_HARDY_DEFECT {T u a t : ℝ}
    (hu : 0 < u) (hc : hardyDefect * (1+(T+3/2)^2) < 2*u)
    (ht : |t| ≤ T) (ha : u ≤ a) (ha' : a ≤ 3-u) :
    HasSum (primeMomentTerm unitChar a t) (characterResponse unitChar (chart a t)) :=
  a27_of_bound hardyDefect_bound hu hc ht ha ha'

theorem LOCAL_A27_OF_PREFIX {N : ℕ} {q : Fin N → ℝ} {E T u a t : ℝ}
    (h : PrefixBound q E) (hu : 0 < u) (hc : E * (1+(T+3/2)^2) < 2*u)
    (ht : |t| ≤ T) (ha : u ≤ a) (ha' : a ≤ 3-u) :
    HasSum (primeMomentTerm unitChar a t) (characterResponse unitChar (chart a t)) :=
  a27_of_bound (bound_of_prefix h) hu hc ht ha ha'

theorem LOCAL_A27_OF_TRIAL {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {N : ℕ} {hn : 0 < N} {U V : Fin N → H} (h : Rows hn U V) (q : Fin N → ℝ)
    {T u a t : ℝ} (hu : 0 < u) (hc : trialValue hn q * (1+(T+3/2)^2) < 2*u)
    (ht : |t| ≤ T) (ha : u ≤ a) (ha' : a ≤ 3-u) :
    HasSum (primeMomentTerm unitChar a t) (characterResponse unitChar (chart a t)) :=
  a27_of_bound (h.trial_bound q) hu hc ht ha ha'

theorem LOCAL_A27_OF_GRAM {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {N : ℕ} {hn : 0 < N} {U V : Fin N → H} (h : Rows hn U V)
    {T u a t : ℝ} (hu : 0 < u) (hc : defect N * (1+(T+3/2)^2) < 2*u)
    (ht : |t| ≤ T) (ha : u ≤ a) (ha' : a ≤ 3-u) :
    HasSum (primeMomentTerm unitChar a t) (characterResponse unitChar (chart a t)) :=
  a27_of_bound h.bound hu hc ht ha ha'

theorem LOCAL_A27_OF_CORRECTED_GRAM {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {N : ℕ} {hn : 0 < N} {U V : Fin N → H} (h : Rows hn U V)
    {T u a t : ℝ} (hu : 0 < u) (hc : correctedDefect N * (1+(T+3/2)^2) < 2*u)
    (ht : |t| ≤ T) (ha : u ≤ a) (ha' : a ≤ 3-u) :
    HasSum (primeMomentTerm unitChar a t) (characterResponse unitChar (chart a t)) :=
  a27_of_bound h.corrected_bound hu hc ht ha ha'

/-- One finite test is local only after establishing the base energy bound. -/
theorem LOCAL_A27_OF_FINITE_COST {d : ℕ} (q : Fin d → ℝ) (L : ℕ)
    {B T u a t : ℝ} (hb : BaseBound B)
    (hu : 0 < u) (hc : finiteCost B q L * (1+(T+3/2)^2) < 2*u)
    (ht : |t| ≤ T) (ha : u ≤ a) (ha' : a ≤ 3-u) :
    HasSum (primeMomentTerm unitChar a t) (characterResponse unitChar (chart a t)) :=
  LOCAL_A27_OF_PREFIX (finiteCost_prefix hb q L) hu hc ht ha ha'

theorem LOCAL_A27_OF_MOVING_COST {d : ℕ} (q : Fin d → ℚ) (L : ℕ)
    {T u a t : ℝ} (hb : BaseBound exactMass)
    (hu : 0 < u) (hc : movingCost (realTrial q) L * (1+(T+3/2)^2) < 2*u)
    (ht : |t| ≤ T) (ha : u ≤ a) (ha' : a ≤ 3-u) :
    HasSum (primeMomentTerm unitChar a t) (characterResponse unitChar (chart a t)) :=
  LOCAL_A27_OF_PREFIX (movingCost_prefix hb (realTrial q) L) hu hc ht ha ha'

theorem PRINCIPAL_OF_CERTIFICATES (h : CofinalCertificates) :
    PrincipalPair ∧ ∀ t a : ℝ, 0 < a → a < 3 → A27At a t :=
  PRINCIPAL_OF_PREFIXES h.prefixes

theorem PRINCIPAL_OF_LAGUERRE_TRIALS (h : LaguerreData) (hs : SmallTrials) :
    PrincipalPair ∧ ∀ t a : ℝ, 0 < a → a < 3 → A27At a t :=
  PRINCIPAL_OF_PREFIXES ((smallPrefixes_iff_trials (realizes_of_laguerre h)).mpr hs)

#print axioms euler_value
#print axioms principal_poisson_of_rh
#print axioms boundary_of_poisson
#print axioms right_of_germ
#print axioms a21_of_right
#print axioms a27_of_right
#print axioms PRINCIPAL_A21_A28_IFF_RIGHT
#print axioms PRINCIPAL_A21_A28_IFF_RH
#print axioms PRINCIPAL_OF_PREFIXES
#print axioms PRINCIPAL_OF_HARDY
#print axioms PRINCIPAL_OF_TRIALS
#print axioms PRINCIPAL_OF_GRAMS
#print axioms LOCAL_A27_OF_PREFIX
#print axioms LOCAL_A27_OF_TRIAL
#print axioms LOCAL_A27_OF_GRAM
#print axioms PRINCIPAL_OF_ZERO_DEFECT
#print axioms PRINCIPAL_OF_SMALL_GRAMS
#print axioms A27_OF_RIGHT_AT
#print axioms LOCAL_A27_OF_HARDY_DEFECT
#print axioms LOCAL_A27_OF_CORRECTED_GRAM
#print axioms LOCAL_A27_OF_FINITE_COST
#print axioms LOCAL_A27_OF_MOVING_COST
#print axioms PRINCIPAL_OF_CERTIFICATES
#print axioms PRINCIPAL_OF_LAGUERRE_TRIALS

end AHVR.PrimeReconstruction.HeatLink

end
