import FrontierArchive.Profile.BoundaryAndBlocks
import FrontierArchive.Profile.Dagger.DensityTransfer

/-!
# Discharge of auxiliary hypotheses, with actual Collatz bad mass

The geometric selector is proved, not assumed. The harmonic error term is
shown to vanish. The Mazur-style harmonic gap is constructed from an explicit
predecessor-density premise for the actual ordinary Collatz map.

No literature theorem is introduced as a declaration. The predecessor-density
premise, the finite arithmetic tail estimate, and Frontier smallness are not
proved by this file. An equality binding the profile's bad mass to the actual
bad set remains visible in the final signatures.

The boundary and closure sources are unchanged. In FIX1 the Dagger imports
retain their statements with tactic sequencing adjusted for warnings-as-errors.
This extension is source-reviewed; compiler validation is pending the user's run.
-/

noncomputable section
open Filter
open scoped BigOperators Topology

namespace CollatzHypothesisDischarge

open CollatzBrutalChain CollatzFrontierBoundary

/-- Geometric convergence supplies a window beyond any requested lower index. -/
theorem GEOMETRIC_SELECTOR_AFTER
    (C₀ ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (ε : ℝ) (hε : 0 < ε) (M₀ : ℕ) :
    ∃ M : ℕ, max 1 M₀ ≤ M ∧ C₀ * ρ ^ M < ε := by
  have hPow : Tendsto (fun M : ℕ => ρ ^ M) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
  have hLim : Tendsto (fun M : ℕ => C₀ * ρ ^ M) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using hPow.const_mul C₀
  have hEventually : ∀ᶠ M : ℕ in atTop, C₀ * ρ ^ M < ε :=
    (tendsto_order.1 hLim).2 ε hε
  rcases eventually_atTop.1 hEventually with ⟨M₁, hM₁⟩
  refine ⟨max M₁ (max 1 M₀), le_max_right _ _, ?_⟩
  exact hM₁ _ (le_max_left _ _)

/-- The old selector hypothesis is a theorem for every finite C₀ and 0 <= ρ < 1. -/
theorem GEOMETRIC_SELECTOR_DISCHARGED
    (C₀ ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    GeometricWindowSelector C₀ ρ := by
  intro ε hε
  rcases GEOMETRIC_SELECTOR_AFTER C₀ ρ hρ0 hρ1 ε hε 1 with ⟨M, hM, hSmall⟩
  exact ⟨M, (le_max_left 1 1).trans hM, hSmall⟩

/-- B/H_{N} is eventually below any positive error; the cutoff here is inclusive. -/
theorem HARMONIC_ERROR_EVENTUALLY_SMALL
    (B ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      B / DaggerMazur.H (N + 1) < ε := by
  have he : ∀ᶠ X : ℕ in atTop,
      (|B| + 1) / ε ≤ DaggerMazur.H X :=
    DaggerMazur.H_tendsto_atTop.eventually
      (eventually_ge_atTop ((|B| + 1) / ε))
  rcases eventually_atTop.1 he with ⟨X₀, hX₀⟩
  refine ⟨max X₀ 1, ?_⟩
  intro N hN
  have hNX : X₀ ≤ N + 1 := by omega
  have hN1 : 1 ≤ N := by omega
  have hH : 0 < DaggerMazur.H (N + 1) :=
    DaggerMazur.H_pos (by omega)
  have hBound := (div_le_iff₀ hε).1 (hX₀ (N + 1) hNX)
  have hAbs : B ≤ |B| := le_abs_self B
  apply (div_lt_iff₀ hH).2
  nlinarith

/-- A genuine finite tail estimate supplies the old slack envelope automatically. -/
theorem FINITE_TAIL_DISCHARGES_ENVELOPE
    (p : RestartMassProfile) (C₀ ρ B : ℝ)
    (hFinite : ∀ (M N : ℕ), 1 ≤ N →
      p.reverseMass N M ≤ C₀ * ρ ^ M + B / DaggerMazur.H (N + 1)) :
    AsymptoticWindowEnvelope p (fun M => C₀ * ρ ^ M) := by
  intro M ε hε
  rcases HARMONIC_ERROR_EVENTUALLY_SMALL B ε hε with ⟨N₀, hError⟩
  refine ⟨max N₀ 1, ?_⟩
  intro N hN
  have hNN₀ : N₀ ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hF := hFinite M N hN1
  have hE := hError N hNN₀
  linarith

/-- Only widths M >= 3 need a finite tail estimate. Neither a selector nor an
asymptotic-envelope hypothesis occurs in this theorem's arguments. -/
theorem FINITE_HARMONIC_TAIL_IMPLIES_TIGHTNESS
    (p : RestartMassProfile) (C₀ ρ B : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hFinite : ∀ (M N : ℕ), 3 ≤ M → 1 ≤ N →
      p.reverseMass N M ≤ C₀ * ρ ^ M + B / DaggerMazur.H (N + 1)) :
    TaoTerminalTightness p := by
  intro ε hε
  have hHalf : 0 < ε / 2 := by linarith
  rcases GEOMETRIC_SELECTOR_AFTER C₀ ρ hρ0 hρ1 (ε / 2) hHalf 3 with
    ⟨M, hM, hSmall⟩
  rcases HARMONIC_ERROR_EVENTUALLY_SMALL B (ε / 2) hHalf with ⟨N₀, hError⟩
  have hM1 : 1 ≤ M := by omega
  have hM3 : 3 ≤ M := by omega
  refine ⟨M, hM1, max N₀ 1, ?_⟩
  intro N hN
  have hNN₀ : N₀ ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hF := hFinite M N hM3 hN1
  have hE := hError N hNN₀
  linarith

/-! ## Actual ordinary Collatz predicates, with the inherited map unchanged -/

def Good (n : ℕ) : Prop := ∃ k : ℕ, CollatzBrutalChain.iterate CollatzBrutalChain.C k n = 1

def Bad (n : ℕ) : Prop := 0 < n ∧ ¬ Good n

def Predecessor (c n : ℕ) : Prop :=
  0 < n ∧ ∃ k : ℕ, CollatzBrutalChain.iterate CollatzBrutalChain.C k n = c

/-- The published fixed-target density statement, retained as an explicit premise.
No universal numerical gap is assumed; constants may depend on c. -/
def ActualPredecessorDensity : Prop :=
  ∀ c : ℕ, 0 < c → c % 3 ≠ 0 →
    DaggerMazur.PosLowerDensity (Predecessor c)

/-- H(N+1) uses exactly the positive starts n <= N; its zero summand is zero. -/
def actualBadMass (N : ℕ) : ℝ := DaggerMazur.density Bad (N + 1)

/-- This equality is a visible proof obligation, not a naming convention. -/
def ActualBadMassBinding (p : RestartMassProfile) : Prop :=
  ∀ N : ℕ, p.bad N = actualBadMass N

theorem C_POS {n : ℕ} (hn : 0 < n) : 0 < CollatzBrutalChain.C n := by
  by_cases he : n % 2 = 0
  · rw [CollatzBrutalChain.C, if_pos he]
    omega
  · rw [CollatzBrutalChain.C, if_neg he]
    omega

theorem GOOD_BACKWARD_STEP {n : ℕ} (h : Good (CollatzBrutalChain.C n)) : Good n := by
  rcases h with ⟨k, hk⟩
  exact ⟨k + 1, hk⟩

theorem GOOD_FORWARD_STEP {n : ℕ} (h : Good n) : Good (CollatzBrutalChain.C n) := by
  rcases h with ⟨k, hk⟩
  cases k with
  | zero =>
      have hn : n = 1 := hk
      subst n
      refine ⟨2, ?_⟩
      norm_num [CollatzBrutalChain.iterate, CollatzBrutalChain.C]
  | succ k =>
      exact ⟨k, hk⟩

theorem GOOD_FORWARD_ITERATE (k : ℕ) :
    ∀ n : ℕ, Good n → Good (CollatzBrutalChain.iterate CollatzBrutalChain.C k n) := by
  induction k with
  | zero =>
      intro n hn
      exact hn
  | succ k ih =>
      intro n hn
      exact ih (CollatzBrutalChain.C n) (GOOD_FORWARD_STEP hn)

theorem BAD_STEP {n : ℕ} (h : Bad n) : Bad (CollatzBrutalChain.C n) := by
  refine ⟨C_POS h.1, ?_⟩
  intro hGood
  exact h.2 (GOOD_BACKWARD_STEP hGood)

/-- Every bad orbit contains an eligible target for the fixed-target density input. -/
theorem BAD_HAS_ELIGIBLE_TARGET :
    ∀ n : ℕ, Bad n → ∃ c : ℕ, Bad c ∧ c % 3 ≠ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases he : n % 2 = 0
      · have hStep0 : Bad (CollatzBrutalChain.C n) := BAD_STEP hn
        have hCn : CollatzBrutalChain.C n = n / 2 := by
          simp [CollatzBrutalChain.C, he]
        have hStep : Bad (n / 2) := by
          rw [hCn] at hStep0
          exact hStep0
        have hLt : n / 2 < n := Nat.div_lt_self hn.1 (by omega)
        exact ih (n / 2) hLt hStep
      · have hStep0 : Bad (CollatzBrutalChain.C n) := BAD_STEP hn
        have hCn : CollatzBrutalChain.C n = 3 * n + 1 := by
          simp [CollatzBrutalChain.C, he]
        have hStep : Bad (3 * n + 1) := by
          rw [hCn] at hStep0
          exact hStep0
        refine ⟨3 * n + 1, hStep, ?_⟩
        omega

theorem PREDECESSORS_OF_BAD_ARE_BAD {c n : ℕ}
    (hc : Bad c) (hn : Predecessor c n) : Bad n := by
  rcases hn with ⟨hnpos, k, hk⟩
  refine ⟨hnpos, ?_⟩
  intro hnGood
  have hcGood : Good c := by
    rw [← hk]
    exact GOOD_FORWARD_ITERATE k n hnGood
  exact hc.2 hcGood

theorem NOT_COLLATZ_HAS_BAD (hNot : ¬ CollatzBrutalChain.Collatz) : ∃ n : ℕ, Bad n := by
  classical
  by_contra hNoBad
  apply hNot
  intro n hn
  change Good n
  by_contra hBad
  exact hNoBad ⟨n, hn, hBad⟩

/-- Monotonicity of actual counting lower density under set inclusion. -/
theorem POS_LOWER_DENSITY_MONO {F G : ℕ → Prop}
    (hF : DaggerMazur.PosLowerDensity F) (hFG : ∀ n, F n → G n) :
    DaggerMazur.PosLowerDensity G := by
  classical
  rcases hF with ⟨δ, hδ, N₀, hN₀⟩
  refine ⟨δ, hδ, N₀, ?_⟩
  intro N hN
  have hCard : ((Finset.range N).filter F).card ≤
      ((Finset.range N).filter G).card := by
    apply Finset.card_le_card
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hFG n hn.2⟩
  have hReal : (((Finset.range N).filter F).card : ℝ) ≤
      (((Finset.range N).filter G).card : ℝ) := by
    exact_mod_cast hCard
  exact (hN₀ N hN).trans hReal

/-- No hypothetical bad orbit is classified as terminating in this proof. -/
theorem PREDECESSOR_DENSITY_IMPLIES_BAD_COUNTING_GAP
    (hPred : ActualPredecessorDensity) (hNot : ¬ CollatzBrutalChain.Collatz) :
    DaggerMazur.PosLowerDensity Bad := by
  rcases NOT_COLLATZ_HAS_BAD hNot with ⟨n, hn⟩
  rcases BAD_HAS_ELIGIBLE_TARGET n hn with ⟨c, hc, hc3⟩
  apply POS_LOWER_DENSITY_MONO (hPred c hc.1 hc3)
  intro m hm
  exact PREDECESSORS_OF_BAD_ARE_BAD hc hm

/-- The harmonic-gap consequence is constructed from the actual predecessor
premise and the inherited finite Abel lower-bound theorem. -/
theorem ACTUAL_MAZUR_HARMONIC_GAP
    (hPred : ActualPredecessorDensity) (hNot : ¬ CollatzBrutalChain.Collatz) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N : ℕ,
      N₀ ≤ N → η ≤ actualBadMass N := by
  have hCount := PREDECESSOR_DENSITY_IMPLIES_BAD_COUNTING_GAP hPred hNot
  rcases DaggerMazur.positive_harmonic_lower hCount with ⟨η, hη, hEvent⟩
  rcases eventually_atTop.1 hEvent with ⟨N₀, hN₀⟩
  refine ⟨η, hη, N₀, ?_⟩
  intro N hN
  exact hN₀ (N + 1) (by omega)

/-- Removes the separate reduced Mazur-gap assumption; hPred is NOT discharged. -/
theorem MAZUR_GAP_FROM_ACTUAL_PREDECESSORS
    (p : RestartMassProfile)
    (hActual : ActualBadMassBinding p)
    (hPred : ActualPredecessorDensity) :
    MazurBadMassGap p := by
  intro hNot
  rcases ACTUAL_MAZUR_HARMONIC_GAP hPred hNot with ⟨η, hη, N₀, hN₀⟩
  refine ⟨η, hη, N₀, ?_⟩
  intro N hN
  rw [hActual N]
  exact hN₀ N hN

/-- The original exponential closure, now without a selector parameter or a
separately assumed reduced harmonic-gap parameter. -/
theorem ASYMPTOTIC_CLOSURE_WITH_SELECTOR_AND_GAP_DERIVED
    (p : RestartMassProfile) (C₀ ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hActual : ActualBadMassBinding p)
    (hEnv : AsymptoticWindowEnvelope p (fun M => C₀ * ρ ^ M))
    (hFrontier : FrontierCofinalSmall p)
    (hPred : ActualPredecessorDensity) :
    Collatz := by
  exact ASYMPTOTIC_ENVELOPE_FRONTIER_MAZUR_CLOSURE p (fun M => C₀ * ρ ^ M)
    hEnv (GEOMETRIC_SELECTOR_DISCHARGED C₀ ρ hρ0 hρ1)
    hFrontier (MAZUR_GAP_FROM_ACTUAL_PREDECESSORS p hActual hPred)

/-- End-to-end conditional reduction with every unresolved input visible.
There is no hSelector, hEnv, or hMazurGap parameter. The concrete finite tail
estimate, actual mass binding, Frontier estimate, and predecessor input remain. -/
theorem FINITE_TAIL_FRONTIER_PREDECESSOR_CLOSURE
    (p : RestartMassProfile) (C₀ ρ B : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hActual : ActualBadMassBinding p)
    (hFinite : ∀ (M N : ℕ), 3 ≤ M → 1 ≤ N →
      p.reverseMass N M ≤ C₀ * ρ ^ M + B / DaggerMazur.H (N + 1))
    (hFrontier : FrontierCofinalSmall p)
    (hPred : ActualPredecessorDensity) :
    Collatz := by
  exact TAO_TERMINAL_WINDOW_FRONTIER_MAZUR_CLOSURE p
    (FINITE_HARMONIC_TAIL_IMPLIES_TIGHTNESS p C₀ ρ B hρ0 hρ1 hFinite)
    ((SCALED_COFINAL_IFF_UNSCALED p).2 hFrontier)
    (MAZUR_GAP_FROM_ACTUAL_PREDECESSORS p hActual hPred)

end CollatzHypothesisDischarge
