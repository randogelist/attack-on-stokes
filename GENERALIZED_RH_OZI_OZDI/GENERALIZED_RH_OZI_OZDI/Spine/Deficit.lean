import GENERALIZED_RH_OZI_OZDI.Spine.Nodes
open Filter Topology
namespace GeneralizedRHOdd

structure FoundationalSpine (GR RH BKQRH : Prop) : Prop where
  gr_rh : GR ∧ RH
  first : (GR ∧ RH) ↔ BKQRH
  second : BKQRH ↔ OZI

def StrictDeficit (D : ℕ → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ n ≥ N, ε ≤ D n

theorem strictDeficit_excludes_zero_limit
    (D : ℕ → ℝ)
    (hLimit : Tendsto D atTop (𝓝 0))
    (hDeficit : StrictDeficit D) : False := by
  obtain ⟨ε, hε, hLarge⟩ := hDeficit
  have hEventually : ∀ᶠ n in atTop, D n < ε :=
    hLimit.eventually (gt_mem_nhds hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hEventually
  obtain ⟨n, hn, hBound⟩ := hLarge N
  exact (not_lt_of_ge hBound) (hN n hn)

def AHVRPNT_POLYNOMIAL_STRICT_DEFICIT (D : Probe → ℕ → ℝ) : Prop :=
  ∀ P : Probe, P ≠ 0 → StrictDeficit (D P)

theorem probeNonvanishing (D : Probe → ℕ → ℝ)
    (hCollapse : ∀ P : Probe, probeValue P = 0 →
      Tendsto (D P) atTop (𝓝 0))
    (hWX : AHVRPNT_POLYNOMIAL_STRICT_DEFICIT D) :
    ∀ P : Probe, P ≠ 0 → probeValue P ≠ 0 := by
  intro P hP hZero
  exact strictDeficit_excludes_zero_limit (D P)
    (hCollapse P hZero) (hWX P hP)

end GeneralizedRHOdd
