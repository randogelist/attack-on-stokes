import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

/-! Prepared standalone matching harness. External physical functions are
explicit inputs, not claimed canonical realizations. -/
namespace IsingMatching

abbrev PercolationProbability := ℕ → ℝ → ℝ → ℝ

def Admissible (d : ℕ) (q : ℝ) : Prop := 2 ≤ d ∧ 1 ≤ q

noncomputable def pcInf (theta : ℝ → ℝ) : ℝ :=
  sInf {p : ℝ | p ∈ Set.Icc 0 1 ∧ 0 < theta p}

noncomputable def p_c (theta : PercolationProbability) (d : ℕ) (q : ℝ) : ℝ :=
  pcInf (theta d q)

def PC_CRITICAL_THRESHOLD (theta : PercolationProbability)
    (P : ℕ → ℝ → ℝ) : Prop :=
  ∀ d q, Admissible d q → P d q = p_c theta d q

noncomputable def isingCoupling (p : ℝ) : ℝ :=
  -(Real.log (1 - p)) / 2

noncomputable def externalBond (bondTheta : ℝ → ℝ) : ℝ :=
  sSup {p : ℝ | p ∈ Set.Icc 0 1 ∧ bondTheta p = 0}

noncomputable def externalIsing (magnetization : ℝ → ℝ) : ℝ :=
  sInf {K : ℝ | 0 < K ∧ 0 < magnetization K}

theorem bond_slice (theta : PercolationProbability) (P : ℕ → ℝ → ℝ)
    (h : PC_CRITICAL_THRESHOLD theta P) :
    P 3 1 = p_c theta 3 1 := by
  exact h 3 1 (by norm_num [Admissible])

theorem ising_slice (theta : PercolationProbability) (P : ℕ → ℝ → ℝ)
    (h : PC_CRITICAL_THRESHOLD theta P) :
    isingCoupling (P 3 2) = isingCoupling (p_c theta 3 2) := by
  rw [h 3 2 (by norm_num [Admissible])]

theorem bond_match (theta : PercolationProbability) (P : ℕ → ℝ → ℝ)
    (bondTheta : ℝ → ℝ) (h : PC_CRITICAL_THRESHOLD theta P)
    (bridge : p_c theta 3 1 = externalBond bondTheta) :
    P 3 1 = externalBond bondTheta :=
  (bond_slice theta P h).trans bridge

theorem ising_match (theta : PercolationProbability) (P : ℕ → ℝ → ℝ)
    (magnetization : ℝ → ℝ) (h : PC_CRITICAL_THRESHOLD theta P)
    (bridge : isingCoupling (p_c theta 3 2) = externalIsing magnetization) :
    isingCoupling (P 3 2) = externalIsing magnetization :=
  (ising_slice theta P h).trans bridge

/-- Pure specialization contract; no physical identification is asserted. -/
def EndpointSliceMatches (theta : PercolationProbability)
    (P : ℕ → ℝ → ℝ) : Prop :=
  P 3 1 = p_c theta 3 1 ∧
  isingCoupling (P 3 2) = isingCoupling (p_c theta 3 2)

theorem ENDPOINT_SLICE_MATCHES (theta : PercolationProbability)
    (P : ℕ → ℝ → ℝ) (h : PC_CRITICAL_THRESHOLD theta P) :
    EndpointSliceMatches theta P :=
  ⟨bond_slice theta P h, ising_slice theta P h⟩

/-- Local translations of the external mathematical quantities. -/
def ExternalSliceMatches (P : ℕ → ℝ → ℝ)
    (bondTheta magnetization : ℝ → ℝ) : Prop :=
  P 3 1 = externalBond bondTheta ∧
  isingCoupling (P 3 2) = externalIsing magnetization

theorem EXTERNAL_ENDPOINT_SLICE_MATCHES
    (theta : PercolationProbability) (P : ℕ → ℝ → ℝ)
    (bondTheta magnetization : ℝ → ℝ)
    (h : PC_CRITICAL_THRESHOLD theta P)
    (hb : p_c theta 3 1 = externalBond bondTheta)
    (hi : isingCoupling (p_c theta 3 2) = externalIsing magnetization) :
    ExternalSliceMatches P bondTheta magnetization :=
  ⟨bond_match theta P bondTheta h hb,
   ising_match theta P magnetization h hi⟩

end IsingMatching
