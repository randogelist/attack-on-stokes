import FrontierArchive.Imports

/-!
Frontier A: conditional deployment of a uniform depth-tail certificate.

Cutoffs and depths are natural numbers. For nonnegative bounded real masses,
`CofinalEpsilonZero` is exactly the epsilon formulation of sequential liminf
zero. It asks for arbitrarily late small values, NOT a full limit of zero.

The array is an abstract input. No source measure, Collatz stopping map, killed
operator, or identification with a project counting function is asserted here.
All research inputs, including fixed-depth smallness and the uniform tail
certificate, appear explicitly as hypotheses.

`envelope a X` is the actual conditionally complete real indexed supremum.
Its boundedness obligations are proved from `ProbabilityMasses`. The main
epsilon argument also works for an explicit scalar envelope and does not need
depth monotonicity; absorption monotonicity is nevertheless recorded separately.
-/

namespace FrontierA

/-- Arbitrarily late values are arbitrarily small. -/
def CofinalEpsilonZero (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧ f X < ε

/-- Exact epsilon formulation of a real sequence tending to zero. -/
def Vanishes (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X → |f X| < ε

def ProbabilityMasses (a : ℕ → ℕ → ℝ) : Prop :=
  ∀ k X, 0 ≤ a k X ∧ a k X ≤ 1

def AbsorbingMonotone (a : ℕ → ℕ → ℝ) : Prop :=
  ∀ X, Monotone (fun k => a k X)

def FixedDepthZero (a : ℕ → ℕ → ℝ) : Prop :=
  ∀ k, CofinalEpsilonZero (a k)

noncomputable def envelope (a : ℕ → ℕ → ℝ) (X : ℕ) : ℝ :=
  ⨆ k, a k X

def Goal (a : ℕ → ℕ → ℝ) : Prop :=
  CofinalEpsilonZero (envelope a)

/-- The cutoff may depend on K. Both error sequences have explicit arguments. -/
def EventualTailCertificate (a : ℕ → ℕ → ℝ)
    (b ε δ : ℕ → ℝ) : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    b X - a K X ≤ ε K + δ X

theorem mass_bddAbove (a : ℕ → ℕ → ℝ)
    (hMass : ProbabilityMasses a) (X : ℕ) :
    BddAbove (Set.range (fun k => a k X)) := by
  refine ⟨1, ?_⟩
  rintro y ⟨k, rfl⟩
  exact (hMass k X).2

theorem mass_le_envelope (a : ℕ → ℕ → ℝ)
    (hMass : ProbabilityMasses a) (k X : ℕ) :
    a k X ≤ envelope a X := by
  exact le_ciSup (mass_bddAbove a hMass X) k

theorem envelope_le_one (a : ℕ → ℕ → ℝ)
    (hMass : ProbabilityMasses a) (X : ℕ) :
    envelope a X ≤ 1 := by
  exact ciSup_le (fun k => (hMass k X).2)

theorem envelope_probability (a : ℕ → ℕ → ℝ)
    (hMass : ProbabilityMasses a) (X : ℕ) :
    0 ≤ envelope a X ∧ envelope a X ≤ 1 := by
  constructor
  · exact le_trans (hMass 0 X).1 (mass_le_envelope a hMass 0 X)
  · exact envelope_le_one a hMass X

/-- The core implication. The depth is chosen BEFORE the spatial cutoff. -/
theorem cofinal_zero_of_tail_certificate
    (a : ℕ → ℕ → ℝ) (b ε δ : ℕ → ℝ)
    (hFixed : FixedDepthZero a)
    (hε : Vanishes ε) (hδ : Vanishes δ)
    (hTail : EventualTailCertificate a b ε δ) :
    CofinalEpsilonZero b := by
  intro η hη N
  have hThird : (0 : ℝ) < η / 3 := by linarith
  obtain ⟨K₀, hK₀⟩ := hε (η / 3) hThird
  let K : ℕ := max K₀ 1
  have hK₀K : K₀ ≤ K := le_max_left _ _
  have hKPositive : 1 ≤ K := le_max_right _ _
  have hεSmall : ε K < η / 3 := (abs_lt.mp (hK₀ K hK₀K)).2
  obtain ⟨Nδ, hNδ⟩ := hδ (η / 3) hThird
  obtain ⟨NTail, hNTail⟩ := hTail K hKPositive
  obtain ⟨X, hX, hSmall⟩ :=
    hFixed K (η / 3) hThird (max N (max Nδ NTail))
  have hNX : N ≤ X := le_trans (le_max_left _ _) hX
  have hMiddle : max Nδ NTail ≤ X := le_trans (le_max_right _ _) hX
  have hδX : Nδ ≤ X := le_trans (le_max_left _ _) hMiddle
  have hTailX : NTail ≤ X := le_trans (le_max_right _ _) hMiddle
  have hδSmall : δ X < η / 3 := (abs_lt.mp (hNδ X hδX)).2
  have hBound := hNTail X hTailX
  refine ⟨X, hNX, ?_⟩
  linarith

/-- Apply the conditional argument to the genuine real supremum. -/
theorem goal_of_tail_certificate
    (a : ℕ → ℕ → ℝ) (ε δ : ℕ → ℝ)
    (hFixed : FixedDepthZero a)
    (hε : Vanishes ε) (hδ : Vanishes δ)
    (hTail : EventualTailCertificate a (envelope a) ε δ) : Goal a := by
  exact cofinal_zero_of_tail_certificate a (envelope a) ε δ hFixed hε hδ hTail

/-- Bounded absorbing-mass deployment, with all research inputs explicit. -/
theorem deployment
    (a : ℕ → ℕ → ℝ) (ε δ : ℕ → ℝ)
    (hMass : ProbabilityMasses a) (hAbsorbing : AbsorbingMonotone a)
    (hFixed : FixedDepthZero a)
    (hε : Vanishes ε) (hδ : Vanishes δ)
    (hTail : EventualTailCertificate a (envelope a) ε δ) :
    AbsorbingMonotone a ∧
      (∀ X, 0 ≤ envelope a X ∧ envelope a X ≤ 1) ∧ Goal a := by
  exact ⟨hAbsorbing, envelope_probability a hMass,
    goal_of_tail_certificate a ε δ hFixed hε hδ hTail⟩

/-- This is eventual cofinality, stronger than merely unbounded range. -/
def TendsToInfinity (τ : ℕ → ℕ) : Prop :=
  ∀ N : ℕ, ∃ J : ℕ, ∀ j : ℕ, J ≤ j → N ≤ τ j

theorem cofinal_zero_of_subsequence
    (f : ℕ → ℝ) (τ : ℕ → ℕ)
    (hτ : TendsToInfinity τ)
    (hLane : CofinalEpsilonZero (fun j => f (τ j))) :
    CofinalEpsilonZero f := by
  intro ε hε N
  obtain ⟨J, hJ⟩ := hτ N
  obtain ⟨j, hj, hSmall⟩ := hLane ε hε J
  exact ⟨τ j, hJ j hj, hSmall⟩

def superdyadic (j : ℕ) : ℕ := 2 ^ (2 ^ j)

theorem self_le_two_pow (j : ℕ) : j ≤ (2 : ℕ) ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
      have hPositive : 0 < (2 : ℕ) ^ j := pow_pos (by norm_num) j
      simp only [pow_succ]
      omega

theorem self_le_superdyadic (j : ℕ) : j ≤ superdyadic j := by
  exact le_trans (self_le_two_pow j) (self_le_two_pow ((2 : ℕ) ^ j))

theorem superdyadic_tendsToInfinity : TendsToInfinity superdyadic := by
  intro N
  refine ⟨N, ?_⟩
  intro j hj
  exact le_trans hj (self_le_superdyadic j)

/-- The fixed-depth lane assumption is supplied separately; it is not inferred
from arbitrary-cutoff fixed-depth liminf zero. The error δ here is indexed by j.
-/
theorem goal_of_superdyadic_tail
    (a : ℕ → ℕ → ℝ) (ε δ : ℕ → ℝ)
    (hFixedLane : ∀ K, CofinalEpsilonZero (fun j => a K (superdyadic j)))
    (hε : Vanishes ε) (hδ : Vanishes δ)
    (hTailLane : ∀ K, 1 ≤ K → ∃ J₀, ∀ j, J₀ ≤ j →
      envelope a (superdyadic j) - a K (superdyadic j) ≤ ε K + δ j) :
    Goal a := by
  have hLane : CofinalEpsilonZero (fun j => envelope a (superdyadic j)) :=
    cofinal_zero_of_tail_certificate
      (fun K j => a K (superdyadic j))
      (fun j => envelope a (superdyadic j)) ε δ hFixedLane hε hδ hTailLane
  exact cofinal_zero_of_subsequence (envelope a) superdyadic
    superdyadic_tendsToInfinity hLane

/-! A proved counterexample keeps the missing uniformity visible. -/

def diagonal (k X : ℕ) : ℝ := if X ≤ k then 1 else 0

theorem diagonal_probability : ProbabilityMasses diagonal := by
  intro k X
  by_cases h : X ≤ k <;> simp [diagonal, h]

theorem diagonal_absorbing : AbsorbingMonotone diagonal := by
  intro X k l hkl
  by_cases hk : X ≤ k
  · have hl : X ≤ l := le_trans hk hkl
    simp [diagonal, hk, hl]
  · by_cases hl : X ≤ l <;> simp [diagonal, hk, hl]

theorem diagonal_fixedDepth : FixedDepthZero diagonal := by
  intro k ε hε N
  refine ⟨max N (k + 1), le_max_left _ _, ?_⟩
  have hNot : ¬ max N (k + 1) ≤ k := by
    have h := le_max_right N (k + 1)
    omega
  simpa [diagonal, hNot] using hε

theorem diagonal_envelope (X : ℕ) : envelope diagonal X = 1 := by
  apply le_antisymm (envelope_le_one diagonal diagonal_probability X)
  have h := mass_le_envelope diagonal diagonal_probability X X
  simpa [diagonal] using h

theorem fixed_depth_zero_does_not_imply_goal : ¬ Goal diagonal := by
  intro h
  obtain ⟨X, _, hSmall⟩ := h (1 / 2) (by norm_num) 0
  rw [diagonal_envelope X] at hSmall
  norm_num at hSmall

end FrontierA
