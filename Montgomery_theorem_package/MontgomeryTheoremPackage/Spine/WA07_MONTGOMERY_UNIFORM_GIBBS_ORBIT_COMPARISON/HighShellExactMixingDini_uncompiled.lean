import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellExactDiniFunctional_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.PairSumRigidity_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Positive excess of exact pair collisions above the safe complex Wick model. -/
def upperFourthExactCollisionExcess (Y shell : ℕ) : ℝ :=
  upperFourthExactPairCollisionEnergy Y shell -
    upperFourthPairSumWickUpper Y shell

/-- Fourth-root Dini cost of positive exact-collision excess. -/
def upperExactCollisionDiniCost (Y shell : ℕ) : ℝ :=
  Real.sqrt
    (Real.sqrt
      (max 0
        ((1 + upperShellHeight Y shell) *
          upperFourthExactCollisionExcess Y shell)))

/-- Fourth-root Dini cost of positive nonzero-frequency mixing. -/
def upperNonzeroMixingDiniCost (Y shell : ℕ) : ℝ :=
  Real.sqrt
    (Real.sqrt
      (max 0
        ((1 + upperShellHeight Y shell) *
          upperFourthNonzeroPairMixingEnergy Y shell)))

theorem upperExactCollisionDiniCost_nonneg (Y shell : ℕ) :
    0 ≤ upperExactCollisionDiniCost Y shell := by
  unfold upperExactCollisionDiniCost
  positivity

theorem upperNonzeroMixingDiniCost_nonneg (Y shell : ℕ) :
    0 ≤ upperNonzeroMixingDiniCost Y shell := by
  unfold upperNonzeroMixingDiniCost
  positivity

/-- Elementary square-root subadditivity on nonnegative reals. -/
theorem sqrt_add_le_add_sqrt
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  have hxy : 0 ≤ x + y := add_nonneg hx hy
  have hsxy := Real.sq_sqrt hxy
  have hsx := Real.sq_sqrt hx
  have hsy := Real.sq_sqrt hy
  have hsx0 := Real.sqrt_nonneg x
  have hsy0 := Real.sqrt_nonneg y
  have hsxy0 := Real.sqrt_nonneg (x + y)
  have hmul : 0 ≤ Real.sqrt x * Real.sqrt y :=
    mul_nonneg hsx0 hsy0
  nlinarith

/-- Fourth-root subadditivity on nonnegative reals. -/
theorem fourthRoot_add_le_add_fourthRoot
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (Real.sqrt (x + y)) ≤
      Real.sqrt (Real.sqrt x) + Real.sqrt (Real.sqrt y) := by
  have h1 := sqrt_add_le_add_sqrt hx hy
  have hsx : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
  have hsy : 0 ≤ Real.sqrt y := Real.sqrt_nonneg _
  have hmono :
      Real.sqrt (Real.sqrt (x + y)) ≤
        Real.sqrt (Real.sqrt x + Real.sqrt y) :=
    Real.sqrt_le_sqrt h1
  exact hmono.trans (sqrt_add_le_add_sqrt hsx hsy)

/-- Positive part is subadditive. -/
theorem max_zero_add_le_add_max_zero (a b : ℝ) :
    max 0 (a + b) ≤ max 0 a + max 0 b := by
  apply max_le
  · exact add_nonneg (le_max_left _ _) (le_max_left _ _)
  · exact add_le_add (le_max_right _ _) (le_max_right _ _)

/--
Exact algebraic identity: centered pair energy is exact-collision excess plus
nonzero-frequency mixing.
-/
theorem upperFourthCenteredPairSumEnergy_eq_excess_add_mixing
    (Y shell : ℕ) :
    upperFourthCenteredPairSumEnergy Y shell =
      upperFourthExactCollisionExcess Y shell +
        upperFourthNonzeroPairMixingEnergy Y shell := by
  unfold upperFourthCenteredPairSumEnergy upperFourthExactCollisionExcess
  rw [pairEnergyExactMixingSplit]
  ring

/--
The canonical shell Dini cost is bounded by the sum of exact-collision and
nonzero-mixing Dini costs.
-/
theorem upperCenteredPairDiniCost_le_exact_add_mixing
    (Y shell : ℕ) :
    upperCenteredPairDiniCost Y shell ≤
      upperExactCollisionDiniCost Y shell +
        upperNonzeroMixingDiniCost Y shell := by
  let h : ℝ := 1 + upperShellHeight Y shell
  let A : ℝ := h * upperFourthExactCollisionExcess Y shell
  let B : ℝ := h * upperFourthNonzeroPairMixingEnergy Y shell
  have hAB :
      h * upperFourthCenteredPairSumEnergy Y shell = A + B := by
    dsimp [A, B, h]
    rw [upperFourthCenteredPairSumEnergy_eq_excess_add_mixing]
    ring
  have hmax :
      max 0 (h * upperFourthCenteredPairSumEnergy Y shell) ≤
        max 0 A + max 0 B := by
    rw [hAB]
    exact max_zero_add_le_add_max_zero A B
  have hmono1 :
      Real.sqrt
          (max 0 (h * upperFourthCenteredPairSumEnergy Y shell))
        ≤
      Real.sqrt (max 0 A + max 0 B) :=
    Real.sqrt_le_sqrt hmax
  have hmono2 :
      Real.sqrt
        (Real.sqrt
          (max 0 (h * upperFourthCenteredPairSumEnergy Y shell)))
        ≤
      Real.sqrt (Real.sqrt (max 0 A + max 0 B)) :=
    Real.sqrt_le_sqrt hmono1
  have hsub :=
    fourthRoot_add_le_add_fourthRoot
      (le_max_left 0 A) (le_max_left 0 B)
  unfold upperCenteredPairDiniCost upperExactCollisionDiniCost
    upperNonzeroMixingDiniCost
  dsimp [h, A, B] at hmono2 hsub ⊢
  exact hmono2.trans hsub

/--
Exact Dini split law: the two positive fourth-root components are jointly
negligible at the Montgomery low-zero scale.
-/
def CriticalHighShellExactMixingDiniLaw : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ Y J : ℕ,
      N ≤ Y →
      (∀ shell : ℕ, shell < J → upperFourthActive Y shell) →
      ¬ upperFourthActive Y J →
      (∑ shell ∈ Finset.range J,
        (upperExactCollisionDiniCost Y shell +
          upperNonzeroMixingDiniCost Y shell)) ≤
        ε * upperDiniNormalization Y

/-- The exact/mixing Dini split implies the canonical exact pair-Dini law. -/
theorem exactMixingDini_to_exactPairDini
    (h : CriticalHighShellExactMixingDiniLaw) :
    CriticalHighShellExactPairDiniLaw := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, ?_⟩
  intro Y J hY hActive hTerminal
  calc
    (∑ shell ∈ Finset.range J, upperCenteredPairDiniCost Y shell)
      ≤
    ∑ shell ∈ Finset.range J,
      (upperExactCollisionDiniCost Y shell +
        upperNonzeroMixingDiniCost Y shell) := by
          apply Finset.sum_le_sum
          intro shell _
          exact upperCenteredPairDiniCost_le_exact_add_mixing Y shell
    _ ≤ ε * upperDiniNormalization Y :=
      hN Y J hY hActive hTerminal

/--
A pair-rigidity theorem annihilates the exact-collision Dini cost.
-/
theorem exactCollisionDiniCost_eq_zero_of_rigid
    {Y shell : ℕ}
    (hRig : (upperFourthWaveletPacket Y shell).PairSumRigid)
    (hExact : PairSumRigidExactCollisionBound) :
    upperExactCollisionDiniCost Y shell = 0 := by
  have he := hExact Y shell hRig
  unfold upperExactCollisionDiniCost upperFourthExactCollisionExcess
  have hnonpos :
      (1 + upperShellHeight Y shell) *
          (upperFourthExactPairCollisionEnergy Y shell -
            upperFourthPairSumWickUpper Y shell) ≤ 0 := by
    have hh : 0 ≤ 1 + upperShellHeight Y shell := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos hh (sub_nonpos.mpr he)
  rw [max_eq_left hnonpos]
  simp


/--
Exact Dini law for only the nonzero-frequency mixing component.
-/
def CriticalHighShellNonzeroMixingDiniLaw : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ Y J : ℕ,
      N ≤ Y →
      (∀ shell : ℕ, shell < J → upperFourthActive Y shell) →
      ¬ upperFourthActive Y J →
      (∑ shell ∈ Finset.range J,
        upperNonzeroMixingDiniCost Y shell) ≤
          ε * upperDiniNormalization Y

/--
Eventual pair-sum rigidity plus nonzero-mixing Dini control supplies the exact
canonical pair-Dini law.
-/
theorem rigidity_and_nonzeroMixingDini_to_exactPairDini
    (hExact : PairSumRigidExactCollisionBound)
    (hRig :
      ∃ N : ℕ, ∀ Y shell : ℕ,
        N ≤ Y →
        upperFourthActive Y shell →
        (upperFourthWaveletPacket Y shell).PairSumRigid)
    (hMix : CriticalHighShellNonzeroMixingDiniLaw) :
    CriticalHighShellExactPairDiniLaw := by
  rcases hRig with ⟨Nr, hRig⟩
  intro ε hε
  obtain ⟨Nm, hMix⟩ := hMix ε hε
  refine ⟨max Nr Nm, ?_⟩
  intro Y J hY hActive hTerminal
  have hYr : Nr ≤ Y := (le_max_left Nr Nm).trans hY
  have hYm : Nm ≤ Y := (le_max_right Nr Nm).trans hY
  have hzero :
      ∀ shell ∈ Finset.range J,
        upperExactCollisionDiniCost Y shell = 0 := by
    intro shell hs
    have hsJ := Finset.mem_range.mp hs
    have hact := hActive shell hsJ
    exact exactCollisionDiniCost_eq_zero_of_rigid
      (hRig Y shell hYr hact) hExact
  have hcost :
      ∀ shell ∈ Finset.range J,
        upperCenteredPairDiniCost Y shell ≤
          upperNonzeroMixingDiniCost Y shell := by
    intro shell hs
    have hle :=
      upperCenteredPairDiniCost_le_exact_add_mixing Y shell
    rw [hzero shell hs, zero_add] at hle
    exact hle
  calc
    (∑ shell ∈ Finset.range J, upperCenteredPairDiniCost Y shell)
      ≤
    ∑ shell ∈ Finset.range J,
      upperNonzeroMixingDiniCost Y shell := by
        exact Finset.sum_le_sum hcost
    _ ≤ ε * upperDiniNormalization Y :=
      hMix Y J hYm hActive hTerminal

/--
A logarithmic face-LI donor plus the exact Dini nonzero-mixing law is enough
for the sharp upper research law.
-/
theorem faceLI_and_nonzeroMixingDini_to_exactPairDini
    (hFace : CanonicalFaceKroneckerLogarithmicLI)
    (hMix : CriticalHighShellNonzeroMixingDiniLaw) :
    CriticalHighShellExactPairDiniLaw := by
  exact rigidity_and_nonzeroMixingDini_to_exactPairDini
    pairSumRigidExactCollisionBound
    (kroneckerFaceLI_to_upperPairSumRigidity hFace)
    hMix

/-- Dini law for the positive exact-collision excess alone. -/
def CriticalHighShellExactCollisionDiniLaw : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ Y J : ℕ,
      N ≤ Y →
      (∀ shell : ℕ, shell < J → upperFourthActive Y shell) →
      ¬ upperFourthActive Y J →
      (∑ shell ∈ Finset.range J,
        upperExactCollisionDiniCost Y shell) ≤
          ε * upperDiniNormalization Y

/--
Separate exact-collision and nonzero-mixing Dini laws imply the joint
exact/mixing Dini law.
-/
theorem collisionDini_and_mixingDini_to_exactMixingDini
    (hCollision : CriticalHighShellExactCollisionDiniLaw)
    (hMix : CriticalHighShellNonzeroMixingDiniLaw) :
    CriticalHighShellExactMixingDiniLaw := by
  intro ε hε
  have hhalf : 0 < ε / 2 := by linarith
  obtain ⟨Nc, hC⟩ := hCollision (ε / 2) hhalf
  obtain ⟨Nm, hM⟩ := hMix (ε / 2) hhalf
  refine ⟨max Nc Nm, ?_⟩
  intro Y J hY hActive hTerminal
  have hYc : Nc ≤ Y := (le_max_left Nc Nm).trans hY
  have hYm : Nm ≤ Y := (le_max_right Nc Nm).trans hY
  have hc := hC Y J hYc hActive hTerminal
  have hm := hM Y J hYm hActive hTerminal
  rw [Finset.sum_add_distrib]
  linarith

/-- Pair-sum rigidity theoremically supplies the exact-collision Dini law. -/
theorem pairSumRigid_to_exactCollisionDini
    (hRig : CanonicalCriticalZeroPairSumRigid) :
    CriticalHighShellExactCollisionDiniLaw := by
  intro ε hε
  refine ⟨0, ?_⟩
  intro Y J _hY _hActive _hTerminal
  calc
    (∑ shell ∈ Finset.range J,
      upperExactCollisionDiniCost Y shell) = 0 := by
        apply Finset.sum_eq_zero
        intro shell hs
        exact criticalZeroPairSumRigid_exactCollisionDini_zero hRig Y shell
    _ ≤ ε * upperDiniNormalization Y := by
      have hnorm : 0 ≤ upperDiniNormalization Y := by
        unfold upperDiniNormalization
        positivity
      exact mul_nonneg hε.le hnorm

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
