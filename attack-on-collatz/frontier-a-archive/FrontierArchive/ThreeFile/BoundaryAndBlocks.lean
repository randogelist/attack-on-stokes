import FrontierArchive.ThreeFile.BrutalChain

/-!
# Frontier A: boundary audit and logarithmic-block algebra

The inherited BrutalChain file is unchanged. This file adds finite algebra,
an epsilon-slack tail interface, and a countermodel to an abstract inference.
The countermodel is NOT an arithmetic Collatz counterexample.

The source-shell construction and its logarithmic/exponential identification
are derived in DERIVATION.txt. They are not formalized in this module.
No actual Tao input, actual restart profile, or Mazur input is constructed.
-/

namespace CollatzFrontierBoundary

open CollatzBrutalChain

/-- The finite Abel summation formula, retaining the endpoint term. -/
theorem DISCRETE_PARTIAL_INTEGRATION
    (a : ℕ → ℝ) (z : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range K, z ^ k * (a (k + 1) - a k)) =
      z ^ K * a K - a 0 +
        (1 - z) * (∑ k ∈ Finset.range K, z ^ k * a (k + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
      simp only [Finset.sum_range_succ, pow_succ]
      rw [ih]
      ring

/-- At unit weight only the unweighted boundary difference remains. -/
theorem UNIT_WEIGHT_BOUNDARY (a : ℕ → ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range K, (a (k + 1) - a k)) = a K - a 0 := by
  simpa only [one_pow, one_mul, sub_self, zero_mul, add_zero] using
    DISCRETE_PARTIAL_INTEGRATION a 1 K

/-- The unscaled cofinal-smallness statement; it retains all accuracy/cutoff quantifiers. -/
def FrontierCofinalSmall (p : RestartMassProfile) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ,
    ∃ N : ℕ, N₀ ≤ N ∧ p.layerMax N < ε

/-- The scale M is not an extra analytic obligation. -/
theorem SCALED_COFINAL_IFF_UNSCALED (p : RestartMassProfile) :
    FrontierScaledCofinalSmall p ↔ FrontierCofinalSmall p := by
  constructor
  · intro h ε hε N₀
    rcases h 1 (by omega) ε hε N₀ with ⟨N, hN, hSmall⟩
    refine ⟨N, hN, ?_⟩
    simpa only [Nat.cast_one, one_mul] using hSmall
  · intro h M hM ε hε N₀
    have hMpos : (0 : ℝ) < (M : ℝ) := by
      exact_mod_cast (show 0 < M by omega)
    have hQuot : 0 < ε / (M : ℝ) := div_pos hε hMpos
    rcases h (ε / (M : ℝ)) hQuot N₀ with ⟨N, hN, hSmall⟩
    refine ⟨N, hN, ?_⟩
    have hMul := mul_lt_mul_of_pos_left hSmall hMpos
    have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
    have hCancel : (M : ℝ) * (ε / (M : ℝ)) = ε := by
      calc
        (M : ℝ) * (ε / (M : ℝ)) = (ε / (M : ℝ)) * (M : ℝ) := mul_comm _ _
        _ = ε := div_mul_cancel₀ ε hMne
    simpa only [hCancel] using hMul

/--
An asymptotic envelope with arbitrary positive slack. This is the natural
quantifier form of a finite limsup upper bound; it does not assume an
exact eventual upper bound at the limiting constant.
-/
def AsymptoticWindowEnvelope
    (p : RestartMassProfile) (E : ℕ → ℝ) : Prop :=
  ∀ M : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → p.reverseMass N M ≤ E M + ε

/-- A vanishing envelope and its slack version suffice for tightness. -/
theorem ASYMPTOTIC_ENVELOPE_IMPLIES_TIGHTNESS
    (p : RestartMassProfile) (E : ℕ → ℝ)
    (hEnv : AsymptoticWindowEnvelope p E)
    (hSelect : ∀ ε : ℝ, 0 < ε →
      ∃ M : ℕ, 1 ≤ M ∧ E M < ε) :
    TaoTerminalTightness p := by
  intro ε hε
  have hHalf : 0 < ε / 2 := by linarith
  rcases hSelect (ε / 2) hHalf with ⟨M, hM, hEM⟩
  rcases hEnv M (ε / 2) hHalf with ⟨N₀, hN₀⟩
  refine ⟨M, hM, N₀, ?_⟩
  intro N hN
  have hBound := hN₀ N hN
  linarith

/-- Finite quantitative transfer from tail and maximal layer to total mass. -/
theorem FINITE_ENVELOPE_TRANSFER
    (p : RestartMassProfile) {N M : ℕ} {E err : ℝ}
    (hM : 1 ≤ M)
    (hTail : p.reverseMass N M ≤ E + err) :
    p.bad N ≤ (M : ℝ) * p.layerMax N + E + err := by
  have hSplit := p.layer_split N M hM
  linarith

/-- Closure consumes unscaled smallness and an envelope with slack. -/
theorem ASYMPTOTIC_ENVELOPE_FRONTIER_MAZUR_CLOSURE
    (p : RestartMassProfile) (E : ℕ → ℝ)
    (hEnv : AsymptoticWindowEnvelope p E)
    (hSelect : ∀ ε : ℝ, 0 < ε →
      ∃ M : ℕ, 1 ≤ M ∧ E M < ε)
    (hFrontier : FrontierCofinalSmall p)
    (hMazur : MazurBadMassGap p) :
    Collatz := by
  exact TAO_TERMINAL_WINDOW_FRONTIER_MAZUR_CLOSURE p
    (ASYMPTOTIC_ENVELOPE_IMPLIES_TIGHTNESS p E hEnv hSelect)
    ((SCALED_COFINAL_IFF_UNSCALED p).2 hFrontier) hMazur

/-- Exact geometric-block identity, with no division. -/
theorem GEOMETRIC_BLOCK_IDENTITY (r : ℝ) (J : ℕ) :
    (1 - r) * (∑ j ∈ Finset.range J, r ^ j) + r ^ J = 1 := by
  induction J with
  | zero => simp
  | succ J ih =>
      simp only [Finset.sum_range_succ, pow_succ]
      nlinarith [ih]

/-- Nonnegative geometric blocks have a uniform rescaled total. -/
theorem GEOMETRIC_BLOCK_BOUND
    (r : ℝ) (J : ℕ) (hr : 0 ≤ r) :
    (1 - r) * (∑ j ∈ Finset.range J, r ^ j) ≤ 1 := by
  have hId := GEOMETRIC_BLOCK_IDENTITY r J
  have hPow : 0 ≤ r ^ J := pow_nonneg hr J
  linarith

/--
The finite algebra of the improved logarithmic-block estimate.
Application: u=2^(-gamma*M), v=2^(-M), r=2^(gamma-1), 0<gamma<1.
The arithmetic source bound hBlocks must be proved separately.
-/
theorem LOG_BLOCK_SUM_TRANSFER
    (a A u v r : ℝ) (J : ℕ)
    (hA : 0 ≤ A) (hu : 0 ≤ u) (hv : v ≤ u)
    (hr : 0 ≤ r) (hr1 : r < 1)
    (hBlocks : a ≤ 4 * v + A * u * (∑ j ∈ Finset.range J, r ^ j)) :
    (1 - r) * a ≤ (4 * (1 - r) + A) * u := by
  have hOne : 0 ≤ 1 - r := by linarith
  have hGeom := GEOMETRIC_BLOCK_BOUND r J hr
  have hPos : 0 ≤ A * u := mul_nonneg hA hu
  have hWeighted := mul_le_mul_of_nonneg_left hGeom hPos
  have hRescaled := mul_le_mul_of_nonneg_left hBlocks hOne
  have hPrefix := mul_le_mul_of_nonneg_left hv hOne
  nlinarith [hWeighted, hRescaled, hPrefix]

/-- An abstract profile with unit mass entirely at the terminal edge. -/
def unitBoundary : RestartMassProfile where
  bad := fun _ => 1
  layerMax := fun _ => 1
  reverseMass := fun _ M => if M = 0 then 1 else 0
  layer_split := by
    intro N M hM
    have hMne : M ≠ 0 := by omega
    have hReal : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    simpa only [if_neg hMne, mul_one, add_zero] using hReal

/-- Tightness alone allows nonzero total mass. -/
theorem UNIT_BOUNDARY_TIGHT : TaoTerminalTightness unitBoundary := by
  intro ε hε
  refine ⟨1, by omega, 0, ?_⟩
  intro N _
  change (0 : ℝ) < ε
  exact hε

/-- The same profile does not satisfy Frontier cofinal smallness. -/
theorem UNIT_BOUNDARY_NOT_FRONTIER : ¬ FrontierScaledCofinalSmall unitBoundary := by
  intro h
  rcases h 1 (by omega) (1 / 2) (by norm_num) 0 with ⟨N, _, hSmall⟩
  norm_num [unitBoundary] at hSmall

/-- No purely abstract implication can remove the Frontier hypothesis. -/
theorem TERMINAL_TIGHTNESS_ALONE_IS_INSUFFICIENT :
    ¬ (∀ p : RestartMassProfile,
      TaoTerminalTightness p → FrontierScaledCofinalSmall p) := by
  intro h
  exact UNIT_BOUNDARY_NOT_FRONTIER (h unitBoundary UNIT_BOUNDARY_TIGHT)

/-- Absorption array illustrating the surviving diagonal boundary. -/
def triangleAbsorbed (N k : ℕ) : ℝ :=
  if N + 1 ≤ k then 1 else 0

theorem TRIANGLE_FIXED_DEPTH_ZERO (k : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → triangleAbsorbed N k = 0 := by
  refine ⟨k, ?_⟩
  intro N hN
  have hNot : ¬ N + 1 ≤ k := by omega
  simp only [triangleAbsorbed, if_neg hNot]

theorem TRIANGLE_DIAGONAL_ONE (N : ℕ) :
    triangleAbsorbed N (N + 1) = 1 := by
  simp only [triangleAbsorbed, le_refl, ite_true]

theorem TRIANGLE_TERMINAL_TAIL_ZERO (N M : ℕ) (hM : 1 ≤ M) :
    triangleAbsorbed N (N + 1 - M) = 0 := by
  have hNot : ¬ N + 1 ≤ N + 1 - M := by omega
  simp only [triangleAbsorbed, if_neg hNot]

end CollatzFrontierBoundary
