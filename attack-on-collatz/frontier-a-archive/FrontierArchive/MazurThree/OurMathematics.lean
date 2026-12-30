import FrontierArchive.MazurThree.Collatz

/-!
# File 2 of 3: what we do

All local mathematical proof bodies are included below; there are no hidden
project imports. Reading guide, in dependency order:

1. Abstract mass-profile and finite block algebra (inherited support).
2. Original-source harmonic weights and the finite Abel density transfer.
3. Actual bad starts, predecessors, and the explicit Mazur density predicate.
4. Actual square-root restarts, terminal roots, and unique failure layers.
5. Actual layer masses and the exact minimal depth cutoff K(N).
6. The fixed-basin estimate:
   basinMass c N <= M * layerMax N + A(c) * 2^(-M) + 1/H(N+1).
7. Frontier A, its dyadic form, and the common-cutoff majorant criterion.
8. Frontier A gives zero lower harmonic mass for each fixed bad basin.

At the bottom, `OurMathematics.FrontierA` and
`OurMathematics.MazurPredecessorDensity` are transparent public names.
No project axiom is declared in this file. Frontier A is defined and related
to the actual dynamics; a proof of Frontier A itself is not supplied.

Every source block is enclosed in a section to preserve its original local
options and open namespaces. Old namespace names and proof bodies are kept.
-/

/-! SOURCE BLOCK: BrutalChain_profiles_and_closure -/
section Source_BrutalChain_profiles_and_closure

/-!
# Tao terminal window + Frontier max-layer + Mazur bad-mass rigidity

This file proves the abstract analytic closure chain used by the Collatz
project.  It introduces no research axiom.  Tao, Frontier A/B_max and Mazur
enter only through explicit propositions supplied as hypotheses.

The central layer split is

  bad(N) <= M * layerMax(N) + reverseMass(N,M).

`reverseMass N M` is intended to be the mass before the final `M` restart
layers (the project's `a_{K(N)-M}(N)`).
-/

namespace CollatzBrutalChain

/--
The minimal numerical profile needed by the closure argument.

* `bad N` is total bad harmonic mass at cutoff `N`;
* `layerMax N` is the largest restart-failure layer;
* `reverseMass N M` is the mass outside the last `M` layers.
-/
structure RestartMassProfile where
  bad : ℕ → ℝ
  layerMax : ℕ → ℝ
  reverseMass : ℕ → ℕ → ℝ
  layer_split :
    ∀ (N M : ℕ), 1 ≤ M →
      bad N ≤ (M : ℝ) * layerMax N + reverseMass N M

/--
Tao reduced to exactly the terminal-window statement needed downstream:
for every positive error budget, one fixed terminal window makes the
remaining reverse mass eventually smaller than that budget.
-/
def TaoTerminalTightness (p : RestartMassProfile) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ M : ℕ, 1 ≤ M ∧
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → p.reverseMass N M < ε

/--
The exact Frontier input needed by the closure.  For each fixed window
width `M`, the scaled largest layer can be made arbitrarily small at an
arbitrarily late cutoff.
-/
def FrontierScaledCofinalSmall (p : RestartMassProfile) : Prop :=
  ∀ M : ℕ, 1 ≤ M →
    ∀ ε : ℝ, 0 < ε →
      ∀ N₀ : ℕ,
        ∃ N : ℕ, N₀ ≤ N ∧ (M : ℝ) * p.layerMax N < ε

/--
Mazur reduced to the only rigidity consequence needed here: if Collatz is
false, total bad mass has an eventual positive lower gap.
-/
def MazurBadMassGap (p : RestartMassProfile) : Prop :=
  ¬ Collatz →
    ∃ η : ℝ, 0 < η ∧
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → η ≤ p.bad N

/--
The quantitative Tao extension in the form produced by the restart geometry.
No limit formalism is needed: at every fixed terminal-window width, the tail
is eventually bounded by `C₀ * ρ^M`.
-/
def ExponentialTerminalWindow
    (p : RestartMassProfile) (C₀ ρ : ℝ) : Prop :=
  ∀ M : ℕ,
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      p.reverseMass N M ≤ C₀ * ρ ^ M

/--
The only numerical property of an exponential bound used by the closure:
its envelope can be pushed below every positive budget at some positive
integer window width.  For `0 <= ρ < 1` this is the standard geometric
convergence fact.
-/
def GeometricWindowSelector (C₀ ρ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ M : ℕ, 1 ≤ M ∧ C₀ * ρ ^ M < ε

/-- A selected exponential terminal window gives the corresponding tail budget. -/
theorem EXPONENTIAL_WINDOW_AT_SELECTED_M
    {p : RestartMassProfile} {C₀ ρ ε : ℝ} {M : ℕ}
    (hExp : ExponentialTerminalWindow p C₀ ρ)
    (hSel : C₀ * ρ ^ M < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → p.reverseMass N M < ε := by
  rcases hExp M with ⟨N₀, hN₀⟩
  refine ⟨N₀, ?_⟩
  intro N hN
  exact lt_of_le_of_lt (hN₀ N hN) hSel

/-- Exponential decay plus the standard geometric selector implies Tao terminal tightness. -/
theorem EXPONENTIAL_WINDOW_IMPLIES_TERMINAL_TIGHTNESS
    {p : RestartMassProfile} {C₀ ρ : ℝ}
    (hExp : ExponentialTerminalWindow p C₀ ρ)
    (hSel : GeometricWindowSelector C₀ ρ) :
    TaoTerminalTightness p := by
  intro ε hε
  rcases hSel ε hε with ⟨M, hM, hCM⟩
  rcases EXPONENTIAL_WINDOW_AT_SELECTED_M hExp hCM with ⟨N₀, hTail⟩
  exact ⟨M, hM, N₀, hTail⟩

/--
If Mazur's lower gap is present and Tao has already made the reverse tail
smaller than half the gap, then a counterexample forces a quantitatively
heavy terminal layer window.
-/
theorem MAZUR_TAO_FORCE_HEAVY_WINDOW
    (p : RestartMassProfile)
    {η : ℝ} {N M : ℕ}
    (hM : 1 ≤ M)
    (hGap : η ≤ p.bad N)
    (hTail : p.reverseMass N M < η / 2) :
    η / 2 < (M : ℝ) * p.layerMax N := by
  have hSplit := p.layer_split N M hM
  linarith

/-- Eventual version of the heavy-terminal-window reduction. -/
theorem MAZUR_TAO_FORCE_EVENTUAL_HEAVY_WINDOW
    (p : RestartMassProfile)
    {η : ℝ} {M NGap NTail : ℕ}
    (hM : 1 ≤ M)
    (hGap : ∀ N : ℕ, NGap ≤ N → η ≤ p.bad N)
    (hTail : ∀ N : ℕ, NTail ≤ N → p.reverseMass N M < η / 2) :
    ∀ N : ℕ, max NGap NTail ≤ N →
      η / 2 < (M : ℝ) * p.layerMax N := by
  intro N hN
  have hNG : NGap ≤ N := le_trans (le_max_left _ _) hN
  have hNT : NTail ≤ N := le_trans (le_max_right _ _) hN
  exact MAZUR_TAO_FORCE_HEAVY_WINDOW p hM (hGap N hNG) (hTail N hNT)

/--
The brutally reduced contradiction: after a fixed Tao terminal window and
an eventual Mazur gap are chosen, ONE sufficiently late Frontier hit closes
the argument.
-/
theorem ONE_TERMINAL_WINDOW_CONTRADICTION
    (p : RestartMassProfile)
    {η : ℝ} {M N₀ : ℕ}
    (hη : 0 < η)
    (hM : 1 ≤ M)
    (hGap : ∀ N : ℕ, N₀ ≤ N → η ≤ p.bad N)
    (hTail : ∀ N : ℕ, N₀ ≤ N → p.reverseMass N M < η / 3)
    (hFrontierHit :
      ∃ N : ℕ, N₀ ≤ N ∧ (M : ℝ) * p.layerMax N < η / 3) :
    False := by
  rcases hFrontierHit with ⟨N, hN, hLayer⟩
  have hBad := hGap N hN
  have hRev := hTail N hN
  have hSplit := p.layer_split N M hM
  linarith

/--
Main abstract closure theorem:

  Tao terminal tightness
  + Frontier max-layer cofinal smallness
  + Mazur bad-mass rigidity
  => ordinary Collatz.
-/
theorem TAO_TERMINAL_WINDOW_FRONTIER_MAZUR_CLOSURE
    (p : RestartMassProfile)
    (hTao : TaoTerminalTightness p)
    (hFrontier : FrontierScaledCofinalSmall p)
    (hMazur : MazurBadMassGap p) :
    Collatz := by
  by_contra hNotCollatz
  rcases hMazur hNotCollatz with ⟨η, hη, NGap, hGap⟩
  have hThird : 0 < η / 3 := by linarith
  rcases hTao (η / 3) hThird with ⟨M, hM, NTail, hTail⟩
  let N₀ := max NGap NTail
  rcases hFrontier M hM (η / 3) hThird N₀ with ⟨N, hN, hLayer⟩
  have hNG : NGap ≤ N := le_trans (le_max_left _ _) hN
  have hNT : NTail ≤ N := le_trans (le_max_right _ _) hN
  have hBad := hGap N hNG
  have hRev := hTail N hNT
  have hSplit := p.layer_split N M hM
  linarith

/--
Quantitative version using the exponential terminal-window theorem directly.
All `A, gamma` details have disappeared; only the resulting envelope and its
standard geometric selector remain.
-/
theorem EXPONENTIAL_TAO_FRONTIER_MAZUR_CLOSURE
    (p : RestartMassProfile)
    {C₀ ρ : ℝ}
    (hExp : ExponentialTerminalWindow p C₀ ρ)
    (hSelector : GeometricWindowSelector C₀ ρ)
    (hFrontier : FrontierScaledCofinalSmall p)
    (hMazur : MazurBadMassGap p) :
    Collatz := by
  apply TAO_TERMINAL_WINDOW_FRONTIER_MAZUR_CLOSURE p
  · exact EXPONENTIAL_WINDOW_IMPLIES_TERMINAL_TIGHTNESS hExp hSelector
  · exact hFrontier
  · exact hMazur

/--
Logical reduction summary: the final proof never needs the full Tao profile,
all restart layers, or the full Mazur predecessor tree.  It consumes only
three reduced interfaces and the elementary layer split.
-/
theorem REDUCED_CHAIN_IS_SUFFICIENT
    (p : RestartMassProfile)
    (hTao : TaoTerminalTightness p)
    (hFrontier : FrontierScaledCofinalSmall p)
    (hMazur : MazurBadMassGap p) :
    Collatz :=
  TAO_TERMINAL_WINDOW_FRONTIER_MAZUR_CLOSURE p hTao hFrontier hMazur

end CollatzBrutalChain

end Source_BrutalChain_profiles_and_closure

/-! SOURCE BLOCK: BoundaryAndBlocks.lean -/
section Source_BoundaryAndBlocks_lean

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

end Source_BoundaryAndBlocks_lean

/-! SOURCE BLOCK: Dagger/Harmonic.lean -/
section Source_Dagger_Harmonic_lean

/-!
Finite harmonic measures.  The cutoff convention is `n < X`; the term at
zero is zero.  This convention makes a vacant half-open interval give an
exact identity between its endpoint masses.
-/

noncomputable section
open Filter
open scoped BigOperators Topology

namespace DaggerMazur

def H (X : ℕ) : ℝ := ∑ n ∈ Finset.range X, (n : ℝ)⁻¹

def mass (F : ℕ → Prop) (X : ℕ) : ℝ := by
  classical
  exact ∑ n ∈ Finset.range X, if F n then (n : ℝ)⁻¹ else 0

def density (F : ℕ → Prop) (X : ℕ) : ℝ := mass F X / H X

def logDensityExists (F : ℕ → Prop) : Prop :=
  ∃ l : ℝ, Tendsto (density F) atTop (𝓝 l)

theorem H_nonneg (X : ℕ) : 0 ≤ H X := by
  exact Finset.sum_nonneg fun n _ => inv_nonneg.mpr (Nat.cast_nonneg n)

theorem H_pos {X : ℕ} (hX : 2 ≤ X) : 0 < H X := by
  have hmem : 1 ∈ Finset.range X := by simp only [Finset.mem_range]; omega
  have h : (1 : ℝ) ≤ H X := by
    simpa [H] using
      (Finset.single_le_sum
        (f := fun n : ℕ => (n : ℝ)⁻¹)
        (fun n _ => inv_nonneg.mpr (Nat.cast_nonneg n)) hmem)
  linarith

theorem H_step (X : ℕ) : H (X + 1) = H X + (X : ℝ)⁻¹ := by
  simp only [H, Finset.sum_range_succ]

theorem H_succ (X : ℕ) : H (X + 1) = (harmonic X : ℝ) := by
  induction X with
  | zero => norm_num [H, harmonic]
  | succ X ih =>
      rw [H_step, ih, harmonic_succ]
      push_cast; rfl

theorem H_eq_harmonic_sub_inv (X : ℕ) :
    H X = (harmonic X : ℝ) - (X : ℝ)⁻¹ := by
  have h := H_step X
  rw [H_succ] at h
  linarith

theorem log_le_H (X : ℕ) : Real.log (X : ℝ) ≤ H X := by
  cases X with
  | zero => simp [H]
  | succ X =>
      rw [H_succ]
      simpa only [Nat.succ_eq_add_one] using log_add_one_le_harmonic X

theorem H_tendsto_atTop : Tendsto H atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have hl : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually (eventually_ge_atTop b)] with n hn
  exact hn.trans (log_le_H n)

theorem H_sub_log_tendsto :
    Tendsto (fun n : ℕ => H n - Real.log (n : ℝ)) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
  have h := Real.tendsto_harmonic_sub_log.sub
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  have heq :
      (fun n : ℕ => ((harmonic n : ℝ) - Real.log (n : ℝ)) - (n : ℝ)⁻¹) =
      (fun n : ℕ => H n - Real.log (n : ℝ)) := by
    funext n
    rw [H_eq_harmonic_sub_inv]
    ring
  rw [heq] at h
  simpa only [sub_zero] using h

theorem H_pow_div_tendsto {b : ℕ} (hb : 1 < b) :
    Tendsto (fun k : ℕ => H (b ^ k) / (k : ℝ)) atTop
      (𝓝 (Real.log (b : ℝ))) := by
  have hp : Tendsto (fun k : ℕ => b ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hb
  have he := H_sub_log_tendsto.comp hp
  have hz := he.mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hs := hz.add
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => Real.log (b : ℝ)) atTop
      (𝓝 (Real.log (b : ℝ))))
  have hs' : Tendsto
      (fun k : ℕ => (H (b ^ k) - Real.log ((b ^ k : ℕ) : ℝ)) *
        (k : ℝ)⁻¹ + Real.log (b : ℝ)) atTop (𝓝 (Real.log (b : ℝ))) := by
    simpa only [Function.comp_apply, mul_zero, zero_add] using hs
  apply hs'.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [Nat.cast_pow, Real.log_pow]
  field_simp [hk0]; ring

theorem mass_nonneg (F : ℕ → Prop) (X : ℕ) : 0 ≤ mass F X := by
  classical
  unfold mass
  apply Finset.sum_nonneg
  intro n hn
  split_ifs <;> positivity

theorem mass_le_H (F : ℕ → Prop) (X : ℕ) : mass F X ≤ H X := by
  classical
  unfold mass H
  apply Finset.sum_le_sum
  intro n hn
  split_ifs
  · exact le_rfl
  · positivity

theorem mass_mono_set {F G : ℕ → Prop} (hFG : ∀ n, F n → G n) (X : ℕ) :
    mass F X ≤ mass G X := by
  classical
  unfold mass
  apply Finset.sum_le_sum
  intro n hn
  by_cases hF : F n
  · simp [hF, hFG n hF]
  · simp only [hF, if_false]
    split_ifs <;> positivity

theorem density_nonneg (F : ℕ → Prop) (X : ℕ) : 0 ≤ density F X :=
  div_nonneg (mass_nonneg F X) (H_nonneg X)

theorem density_mul_H (F : ℕ → Prop) (X : ℕ) :
    density F X * H X = mass F X := by
  by_cases h : H X = 0
  · have hm : mass F X = 0 := le_antisymm (by simpa [h] using mass_le_H F X)
      (mass_nonneg F X)
    simp [density, h, hm]
  · exact div_mul_cancel₀ _ h

theorem mass_gap_eq {F : ℕ → Prop} {U V : ℕ} (hUV : U ≤ V)
    (hgap : ∀ n, U ≤ n → n < V → ¬ F n) : mass F U = mass F V := by
  classical
  unfold mass
  apply Finset.sum_subset (Finset.range_mono hUV)
  intro n hnV hnU
  simp only [Finset.mem_range] at hnV hnU
  simp [hgap n (by omega) hnV]

theorem mass_false (X : ℕ) : mass (fun _ => False) X = 0 := by
  simp [mass]

theorem density_false (X : ℕ) : density (fun _ => False) X = 0 := by
  simp [density, mass_false]

end DaggerMazur

end

end Source_Dagger_Harmonic_lean

/-! SOURCE BLOCK: Dagger/DensityTransfer.lean -/
section Source_Dagger_DensityTransfer_lean

/-!
The density input in this file is an eventual lower bound on actual finite
cardinalities.  Its consequence for normalized harmonic mass is proved here,
not assumed.  The finite Abel inequality below is proved by induction.
-/

noncomputable section
open Filter
open scoped BigOperators Topology

namespace DaggerMazur

/-- Positive lower natural density, expressed without a liminf interface. -/
def PosLowerDensity (F : ℕ → Prop) : Prop := by
  classical
  exact ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    δ * (N : ℝ) ≤ (((Finset.range N).filter F).card : ℝ)

private def countR (F : ℕ → Prop) (N : ℕ) : ℝ := by
  classical
  exact (((Finset.range N).filter F).card : ℝ)

private theorem countR_nonneg (F : ℕ → Prop) (N : ℕ) :
    0 ≤ countR F N := by
  classical
  unfold countR
  positivity

private theorem countR_eq_sum (F : ℕ → Prop) [DecidablePred F] (N : ℕ) :
    countR F N = ∑ k ∈ Finset.range N, if F k then (1 : ℝ) else 0 := by
  classical
  simp [countR]
  congr 1; ext k; simp only [Finset.mem_filter]

private theorem range_sum_shift (f : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), f k) =
      f 0 + ∑ k ∈ Finset.range N, f (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      ring

/-- An elementary finite Abel inequality.  No sign restriction on the
individual `f k` is necessary; only their prefix sums are bounded below. -/
private theorem weighted_lower_of_prefix_lower
    (f : ℕ → ℝ) (δ C : ℝ)
    (hprefix : ∀ N : ℕ,
      δ * (N : ℝ) - C ≤ ∑ k ∈ Finset.range N, f k) :
    ∀ N : ℕ,
      δ * (∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹) - C ≤
        ∑ k ∈ Finset.range N, f k * ((k : ℝ) + 1)⁻¹ := by
  have hstrong : ∀ N : ℕ,
      δ * (∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹) - C +
          ((∑ k ∈ Finset.range N, f k) - δ * (N : ℝ) + C) /
            ((N : ℝ) + 1) ≤
        ∑ k ∈ Finset.range N, f k * ((k : ℝ) + 1)⁻¹ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        have hD : 0 ≤ (∑ k ∈ Finset.range N, f k) + f N -
            δ * ((N : ℝ) + 1) + C := by
          have hp := hprefix (N + 1)
          simp only [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one] at hp
          linarith
        have hdiv :
            ((∑ k ∈ Finset.range N, f k) + f N -
                δ * ((N : ℝ) + 1) + C) / ((N : ℝ) + 1 + 1) ≤
              ((∑ k ∈ Finset.range N, f k) + f N -
                δ * ((N : ℝ) + 1) + C) / ((N : ℝ) + 1) := by
          apply (div_le_div_iff₀ (by positivity) (by positivity)).2
          nlinarith
        simp only [Finset.sum_range_succ, Nat.cast_succ]
        calc
          δ * ((∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹) +
                ((N : ℝ) + 1)⁻¹) - C +
              ((∑ k ∈ Finset.range N, f k) + f N -
                  δ * ((N : ℝ) + 1) + C) / ((N : ℝ) + 1 + 1)
              = δ * (∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹) - C +
                  δ / ((N : ℝ) + 1) +
                  ((∑ k ∈ Finset.range N, f k) + f N -
                    δ * ((N : ℝ) + 1) + C) / ((N : ℝ) + 1 + 1) := by
                      simp only [div_eq_mul_inv]
                      ring
          _ ≤ δ * (∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹) - C +
                  δ / ((N : ℝ) + 1) +
                  ((∑ k ∈ Finset.range N, f k) + f N -
                    δ * ((N : ℝ) + 1) + C) / ((N : ℝ) + 1) :=
              add_le_add le_rfl hdiv
          _ = δ * (∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹) - C +
                  ((∑ k ∈ Finset.range N, f k) - δ * (N : ℝ) + C) /
                    ((N : ℝ) + 1) + f N * ((N : ℝ) + 1)⁻¹ := by
                      simp only [div_eq_mul_inv]
                      ring
          _ ≤ (∑ k ∈ Finset.range N, f k * ((k : ℝ) + 1)⁻¹) +
                  f N * ((N : ℝ) + 1)⁻¹ := add_le_add ih le_rfl
  intro N
  have hrest : 0 ≤
      ((∑ k ∈ Finset.range N, f k) - δ * (N : ℝ) + C) /
        ((N : ℝ) + 1) := by
    apply div_nonneg
    · have hp := hprefix N
      linarith
    · positivity
  exact (le_add_of_nonneg_right hrest).trans (hstrong N)

/-- Positive lower natural density gives a harmonic lower bound with a fixed
additive error.  The possible membership of zero only changes that error. -/
theorem harmonic_lower_with_constant {F : ℕ → Prop}
    (hF : PosLowerDensity F) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ X : ℕ,
      δ * H X - C ≤ mass F X := by
  classical
  obtain ⟨δ, hδ, N₀, hN₀⟩ := hF
  let C : ℝ := δ * (N₀ : ℝ) + 1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcount (N : ℕ) : δ * (N : ℝ) - δ * (N₀ : ℝ) ≤ countR F N := by
    by_cases hN : N₀ ≤ N
    · have hl : δ * (N : ℝ) ≤ countR F N := hN₀ N hN
      have hc : 0 ≤ δ * (N₀ : ℝ) := by positivity
      linarith
    · have hNN₀ : (N : ℝ) ≤ (N₀ : ℝ) := by
        exact_mod_cast (show N ≤ N₀ by omega)
      have hm := mul_le_mul_of_nonneg_left hNN₀ (le_of_lt hδ)
      exact (sub_nonpos.mpr hm).trans (countR_nonneg F N)
  let f : ℕ → ℝ := fun k => if F (k + 1) then 1 else 0
  have hprefix (N : ℕ) : δ * (N : ℝ) - C ≤ ∑ k ∈ Finset.range N, f k := by
    have hc := hcount (N + 1)
    rw [countR_eq_sum, range_sum_shift] at hc
    have hz : (if F 0 then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    simp only [Nat.cast_add, Nat.cast_one] at hc
    change δ * (N : ℝ) - (δ * (N₀ : ℝ) + 1) ≤
      ∑ k ∈ Finset.range N, if F (k + 1) then (1 : ℝ) else 0
    linarith
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro X
  cases X with
  | zero => simpa [H, mass] using (neg_nonpos.mpr hC)
  | succ N =>
      have hw := weighted_lower_of_prefix_lower f δ C hprefix N
      have hH : H (N + 1) = ∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹ := by
        unfold H
        rw [range_sum_shift]
        simp only [Nat.cast_zero, inv_zero, zero_add, Nat.cast_add, Nat.cast_one]
      have hm : mass F (N + 1) =
          ∑ k ∈ Finset.range N, f k * ((k : ℝ) + 1)⁻¹ := by
        unfold mass
        rw [range_sum_shift]
        simp only [Nat.cast_zero, inv_zero, ite_self, zero_add]
        apply Finset.sum_congr rfl
        intro k hk
        by_cases h : F (k + 1) <;>
          simp [f, h, Nat.cast_add, Nat.cast_one]
      simpa only [Nat.succ_eq_add_one, hH, hm] using hw

/-- The actual natural-density premise supplies a fixed positive eventual
lower bound for normalized harmonic mass. -/
theorem positive_harmonic_lower {F : ℕ → Prop} (hF : PosLowerDensity F) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ X : ℕ in atTop, ε ≤ density F X := by
  obtain ⟨δ, C, hδ, hC, hbound⟩ := harmonic_lower_with_constant hF
  refine ⟨δ / 2, by positivity, ?_⟩
  have he : ∀ᶠ X : ℕ in atTop, 2 * C / δ ≤ H X :=
    H_tendsto_atTop.eventually (eventually_ge_atTop (2 * C / δ))
  filter_upwards [he, eventually_ge_atTop 2] with X hX hX₂
  have hH : 0 < H X := H_pos hX₂
  have hc : 2 * C ≤ δ * H X := by
    have := (div_le_iff₀ hδ).mp hX
    nlinarith
  unfold density
  apply (le_div_iff₀ hH).2
  have hl := hbound X
  nlinarith

end DaggerMazur

end

end Source_Dagger_DensityTransfer_lean

/-! SOURCE BLOCK: HypothesisDischarge.lean -/
section Source_HypothesisDischarge_lean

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

end

end Source_HypothesisDischarge_lean

/-! SOURCE BLOCK: Dagger/Restart.lean -/
section Source_Dagger_Restart_lean

/-!
Actual first square-root restart for the ordinary Collatz map.
The value `0` encodes failure; `1` is kept fixed separately.  No analytic
or literature assumption occurs in this file.  This source is prepared
for the user's native Windows Lean compiler; it has not been compiled here.
-/

namespace CollatzDagger

open JointCollatz

def Bad (n : ℕ) : Prop := 0 < n ∧ ¬ JointCollatz.Reaches n

def HasCrossing (n : ℕ) : Prop :=
  ∃ t : ℕ, (JointCollatz.iter t n) ^ 2 ≤ n

noncomputable def J (n : ℕ) : ℕ := by
  classical
  exact if n ≤ 1 then n else
    if hc : HasCrossing n then JointCollatz.iter (Nat.find hc) n else 0

@[simp] theorem J_zero : J 0 = 0 := by simp [J]

@[simp] theorem J_one : J 1 = 1 := by simp [J]

theorem J_eq_iter {n : ℕ} (hn : 1 < n) (hc : HasCrossing n) :
    J n = JointCollatz.iter (Nat.find hc) n := by
  classical
  simp [J, Nat.not_le.mpr hn, hc]

theorem crossing_of_J_ne_zero {n : ℕ} (hn : 1 < n)
    (hj : J n ≠ 0) : HasCrossing n := by
  classical
  by_contra hc
  exact hj (by simp [J, Nat.not_le.mpr hn, hc])

theorem J_ne_zero_of_crossing {n : ℕ} (hn : 1 < n)
    (hc : HasCrossing n) : J n ≠ 0 := by
  rw [J_eq_iter hn hc]
  exact Nat.ne_of_gt (JointCollatz.iter_pos _ (by omega))

theorem J_eq_zero_iff_no_crossing {n : ℕ} (hn : 1 < n) :
    J n = 0 ↔ ¬ HasCrossing n := by
  classical
  constructor
  · intro hj hc
    exact J_ne_zero_of_crossing hn hc hj
  · intro hc
    simp [J, Nat.not_le.mpr hn, hc]

theorem J_orbit {n : ℕ} (hn : 0 < n) (hj : J n ≠ 0) :
    ∃ t : ℕ, JointCollatz.iter t n = J n := by
  by_cases h1 : n = 1
  · subst n
    exact ⟨0, by simp⟩
  · have hgt : 1 < n := by omega
    have hc := crossing_of_J_ne_zero hgt hj
    exact ⟨Nat.find hc, (J_eq_iter hgt hc).symm⟩

/-- The strict lower crossing bound comes from the actual halving step. -/
theorem successful_restart {n : ℕ} (hn : 1 < n) (hj : J n ≠ 0) :
    0 < J n ∧ (J n) ^ 2 ≤ n ∧ n < 4 * (J n) ^ 2 ∧ J n < n := by
  classical
  have hc := crossing_of_J_ne_zero hn hj
  have heq := J_eq_iter hn hc
  have hpos : 0 < J n := by
    rw [heq]
    exact JointCollatz.iter_pos _ (by omega)
  have hsq : (J n) ^ 2 ≤ n := by
    rw [heq]
    exact Nat.find_spec hc
  have ht : 0 < Nat.find hc := by
    by_contra h
    have hz : Nat.find hc = 0 := by omega
    have hh := Nat.find_spec hc
    rw [hz, JointCollatz.iter_zero] at hh
    nlinarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  have hprev : n < (JointCollatz.iter k n) ^ 2 := by
    have hmin := Nat.find_min hc (show k < Nat.find hc by omega)
    exact Nat.lt_of_not_ge hmin
  have hstep : J n = JointCollatz.step (JointCollatz.iter k n) := by
    rw [heq, hk, JointCollatz.iter_succ_last]
  have heven : JointCollatz.iter k n % 2 = 0 := by
    by_contra ho
    have hh : J n = 3 * JointCollatz.iter k n + 1 := by
      simpa [JointCollatz.step, PoincareSecond.ordinaryCollatz, ho] using hstep
    rw [hh] at hsq
    nlinarith
  have hdouble : JointCollatz.iter k n = 2 * J n := by
    have hh : J n = JointCollatz.iter k n / 2 := by
      simpa [JointCollatz.step, PoincareSecond.ordinaryCollatz, heven] using hstep
    omega
  have hupper : n < 4 * (J n) ^ 2 := by
    rw [hdouble] at hprev
    nlinarith [hprev]
  have hlt : J n < n := by
    by_contra h
    have hle : n ≤ J n := by omega
    nlinarith
  exact ⟨hpos, hsq, hupper, hlt⟩

theorem bad_gt_one {n : ℕ} (hn : Bad n) : 1 < n := by
  rcases hn with ⟨hpos, hbad⟩
  by_contra h
  have heq : n = 1 := by omega
  subst n
  exact hbad JointCollatz.reaches_one

theorem reaches_two : JointCollatz.Reaches 2 := ⟨1, rfl⟩

theorem reaches_three : JointCollatz.Reaches 3 := ⟨7, rfl⟩

theorem reaches_four : JointCollatz.Reaches 4 := ⟨2, rfl⟩

theorem bad_gt_four {n : ℕ} (hn : Bad n) : 4 < n := by
  have hgt := bad_gt_one hn
  by_contra h
  have hs : n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases hs with h2 | h3 | h4
  · subst n
    exact hn.2 reaches_two
  · subst n
    exact hn.2 reaches_three
  · subst n
    exact hn.2 reaches_four

theorem failure_ge_five {n : ℕ} (hn : Bad n) (_hf : J n = 0) :
    5 ≤ n := by
  have := bad_gt_four hn
  omega

theorem bad_ge_five {n : ℕ} (hn : Bad n) : 5 ≤ n := by
  have := bad_gt_four hn
  omega

theorem bad_of_failure {n : ℕ} (hn : 1 < n) (hf : J n = 0) : Bad n := by
  refine ⟨by omega, ?_⟩
  rintro ⟨t, ht⟩
  have ht' : JointCollatz.iter t n = 1 := ht
  have hc : HasCrossing n := by
    refine ⟨t, ?_⟩
    calc
      (JointCollatz.iter t n) ^ 2 = (1 : ℕ) ^ 2 :=
        congrArg (fun v : ℕ => v ^ 2) ht'
      _ ≤ n := by omega
  exact J_ne_zero_of_crossing hn hc hf

theorem bad_restart {n : ℕ} (hn : Bad n) (hj : J n ≠ 0) : Bad (J n) := by
  obtain ⟨t, ht⟩ := J_orbit hn.1 hj
  refine ⟨?_, ?_⟩
  · rw [← ht]
    exact JointCollatz.iter_pos t hn.1
  · intro hr
    exact hn.2 (JointCollatz.reaches_of_iter_eq ht hr)

theorem J_no_failure_small {n : ℕ} (hn : 0 < n) (hsmall : n ≤ 4) :
    J n ≠ 0 := by
  by_cases h1 : n = 1
  · subst n
    simp
  · intro hf
    have hb := bad_of_failure (show 1 < n by omega) hf
    have := bad_gt_four hb
    omega

/-- The least ordinary forward-orbit value, an actual natural minimum. -/
noncomputable def orbitMin (n : ℕ) : ℕ := by
  classical
  exact Nat.find (show ∃ m : ℕ, ∃ t : ℕ, JointCollatz.iter t n = m from
    ⟨n, 0, rfl⟩)

theorem orbitMin_hit (n : ℕ) :
    ∃ t : ℕ, JointCollatz.iter t n = orbitMin n := by
  classical
  exact Nat.find_spec (show ∃ m : ℕ, ∃ t : ℕ, JointCollatz.iter t n = m from
    ⟨n, 0, rfl⟩)

theorem orbitMin_le_of_hit {n m : ℕ}
    (h : ∃ t : ℕ, JointCollatz.iter t n = m) : orbitMin n ≤ m := by
  classical
  exact Nat.find_min' (show ∃ m : ℕ, ∃ t : ℕ, JointCollatz.iter t n = m from
    ⟨n, 0, rfl⟩) h

theorem orbitMin_le (n : ℕ) : orbitMin n ≤ n :=
  orbitMin_le_of_hit ⟨0, rfl⟩

theorem orbitMin_pos {n : ℕ} (hn : 0 < n) : 0 < orbitMin n := by
  obtain ⟨t, ht⟩ := orbitMin_hit n
  rw [← ht]
  exact JointCollatz.iter_pos t hn

theorem orbitMin_le_tail {n t : ℕ} :
    orbitMin n ≤ orbitMin (JointCollatz.iter t n) := by
  obtain ⟨k, hk⟩ := orbitMin_hit (JointCollatz.iter t n)
  apply orbitMin_le_of_hit
  exact ⟨t + k, by rw [JointCollatz.iter_add, hk]⟩

/-- First crossing occurs before the orbit's minimum is first encountered. -/
theorem orbitMin_J {n : ℕ} (hn : 0 < n) (hj : J n ≠ 0) :
    orbitMin (J n) = orbitMin n := by
  classical
  by_cases h1 : n = 1
  · subst n
    simp
  · have hgt : 1 < n := by omega
    have hc := crossing_of_J_ne_zero hgt hj
    have hsq := (successful_restart hgt hj).2.1
    have hminle : orbitMin n ≤ J n := orbitMin_le_of_hit (J_orbit hn hj)
    have hminsq : (orbitMin n) ^ 2 ≤ n := by
      have hm := Nat.mul_le_mul hminle hminle
      nlinarith
    obtain ⟨q, hq⟩ := orbitMin_hit n
    have hqcross : (JointCollatz.iter q n) ^ 2 ≤ n := by rw [hq]; exact hminsq
    have htq : Nat.find hc ≤ q := Nat.find_min' hc hqcross
    have hhit : ∃ k : ℕ, JointCollatz.iter k (J n) = orbitMin n := by
      refine ⟨q - Nat.find hc, ?_⟩
      have hsum : Nat.find hc + (q - Nat.find hc) = q := by omega
      rw [J_eq_iter hgt hc, ← JointCollatz.iter_add, hsum]
      exact hq
    apply Nat.le_antisymm (orbitMin_le_of_hit hhit)
    rw [J_eq_iter hgt hc]
    exact orbitMin_le_tail

theorem failure_lt_orbitMin_sq {n : ℕ} (hn : 1 < n) (hf : J n = 0) :
    n < (orbitMin n) ^ 2 := by
  by_contra h
  have hle : (orbitMin n) ^ 2 ≤ n := by omega
  obtain ⟨t, ht⟩ := orbitMin_hit n
  have hc : HasCrossing n := ⟨t, by rw [ht]; exact hle⟩
  exact J_ne_zero_of_crossing hn hc hf

end CollatzDagger

end Source_Dagger_Restart_lean

/-! SOURCE BLOCK: Dagger/Partition.lean -/
section Source_Dagger_Partition_lean

/-!
The actual square-root restart partitions the bad set into terminal-root basins.
All declarations in this file are theorems from the arithmetic restart; there
are no additional hypotheses on its dynamics.  The value 0 represents dagger.
This source is prepared for the user's native Windows Lean compiler.
-/

namespace CollatzDagger

noncomputable def jiter : ℕ → ℕ → ℕ
  | 0, n => n
  | d + 1, n => jiter d (J n)

@[simp] theorem jiter_zero (n : ℕ) : jiter 0 n = n := rfl

theorem jiter_succ (d n : ℕ) :
    jiter (d + 1) n = jiter d (J n) := rfl

@[simp] theorem jiter_zero_start (d : ℕ) : jiter d 0 = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simpa only [jiter_succ, J_zero] using ih

@[simp] theorem jiter_one_start (d : ℕ) : jiter d 1 = 1 := by
  induction d with
  | zero => rfl
  | succ d ih => simpa only [jiter_succ, J_one] using ih

theorem jiter_add (a b n : ℕ) :
    jiter (a + b) n = jiter b (jiter a n) := by
  induction a generalizing n with
  | zero => simp only [Nat.zero_add, jiter_zero]
  | succ a ih =>
      simpa only [Nat.succ_add, jiter_succ] using ih (J n)

def isFailure (r : ℕ) : Prop := 5 ≤ r ∧ J r = 0

def fibre (r d n : ℕ) : Prop := 0 < n ∧ jiter d n = r

def basin (r n : ℕ) : Prop := ∃ d : ℕ, fibre r d n

theorem failure_bad {r : ℕ} (hr : isFailure r) : Bad r :=
  bad_of_failure (by have := hr.1; omega) hr.2

theorem jiter_nontrivial_input {d n r : ℕ}
    (hr : 5 ≤ r) (h : jiter d n = r) : 1 < n := by
  by_contra hn
  have hsmall : n = 0 ∨ n = 1 := by omega
  rcases hsmall with hzero | hone
  · subst n
    rw [jiter_zero_start] at h
    omega
  · subst n
    rw [jiter_one_start] at h
    omega

theorem restart_ne_zero_of_terminal {d n r : ℕ}
    (hr : 5 ≤ r) (h : jiter (d + 1) n = r) : J n ≠ 0 := by
  intro hz
  rw [jiter_succ, hz, jiter_zero_start] at h
  omega

theorem jiter_orbit {d n r : ℕ}
    (hr : 5 ≤ r) (h : jiter d n = r) :
    ∃ t : ℕ, JointCollatz.iter t n = r := by
  induction d generalizing n with
  | zero => exact ⟨0, h⟩
  | succ d ih =>
      have hn : 0 < n := lt_trans (by omega : 0 < 1)
        (jiter_nontrivial_input hr h)
      have hj : J n ≠ 0 := restart_ne_zero_of_terminal hr h
      rcases J_orbit hn hj with ⟨a, ha⟩
      rcases ih (n := J n) h with ⟨b, hb⟩
      refine ⟨a + b, ?_⟩
      rw [JointCollatz.iter_add, ha, hb]

theorem bad_of_fibre {r d n : ℕ}
    (hr : isFailure r) (hn : fibre r d n) : Bad n := by
  refine ⟨hn.1, ?_⟩
  intro hgood
  rcases jiter_orbit hr.1 hn.2 with ⟨t, ht⟩
  have hgoodr : JointCollatz.Reaches r := by
    rw [← ht]
    exact (JointCollatz.reaches_iter_iff t n).mpr hgood
  exact (failure_bad hr).2 hgoodr

theorem bad_has_terminal {n : ℕ} (hn : Bad n) :
    ∃ d r : ℕ, isFailure r ∧ fibre r d n := by
  revert hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hj : J n = 0
      · exact ⟨0, n, ⟨by have := bad_gt_four hn; omega, hj⟩,
          hn.1, rfl⟩
      · have hs := successful_restart (bad_gt_one hn) hj
        rcases ih (J n) hs.2.2.2 (bad_restart hn hj) with
          ⟨d, r, hr, hfr⟩
        exact ⟨d + 1, r, hr, hn.1, hfr.2⟩

theorem bad_iff_exists_basin (n : ℕ) :
    Bad n ↔ ∃ r : ℕ, isFailure r ∧ basin r n := by
  constructor
  · intro hn
    rcases bad_has_terminal hn with ⟨d, r, hr, hfr⟩
    exact ⟨r, hr, d, hfr⟩
  · rintro ⟨r, hr, d, hfr⟩
    exact bad_of_fibre hr hfr

/-- A start cannot reach two different positive terminal roots, or reach its
terminal root at two different depths. Dagger is absorbing. -/
theorem terminal_unique {n d e r s : ℕ}
    (hr : isFailure r) (hs : isFailure s)
    (hdr : jiter d n = r) (hes : jiter e n = s) :
    d = e ∧ r = s := by
  induction d generalizing n e with
  | zero =>
      change n = r at hdr
      subst n
      cases e with
      | zero => exact ⟨rfl, hes⟩
      | succ e =>
          have hz : 0 = s := by
            simpa only [jiter_succ, hr.2, jiter_zero_start] using hes
          have := hs.1
          omega
  | succ d ih =>
      cases e with
      | zero =>
          change n = s at hes
          subst n
          have hz : 0 = r := by
            simpa only [jiter_succ, hs.2, jiter_zero_start] using hdr
          have := hr.1
          omega
      | succ e =>
          have hh := ih (n := J n) (e := e) hdr hes
          exact ⟨congrArg Nat.succ hh.1, hh.2⟩

theorem basin_disjoint {r s n : ℕ}
    (hr : isFailure r) (hs : isFailure s)
    (hnr : basin r n) (hns : basin s n) : r = s := by
  rcases hnr with ⟨d, hd⟩
  rcases hns with ⟨e, he⟩
  exact (terminal_unique hr hs hd.2 he.2).2

theorem orbitMin_of_terminal {d n r : ℕ}
    (hr : 5 ≤ r) (h : jiter d n = r) :
    orbitMin r = orbitMin n := by
  induction d generalizing n with
  | zero => simpa only [jiter_zero] using congrArg orbitMin h.symm
  | succ d ih =>
      have hn : 0 < n := by
        have := jiter_nontrivial_input hr h
        omega
      have hj := restart_ne_zero_of_terminal hr h
      exact (ih (n := J n) h).trans (orbitMin_J hn hj)

theorem terminal_lt_orbitMin_sq {r d n : ℕ}
    (hr : isFailure r) (h : fibre r d n) :
    r < (orbitMin n) ^ 2 := by
  have hroot := failure_lt_orbitMin_sq
    (by have := hr.1; omega : 1 < r) hr.2
  rw [orbitMin_of_terminal hr.1 h.2] at hroot
  exact hroot

/-- A predecessor of one bad target is localized to finitely many failure roots.
This statement uses no density assumption. -/
theorem predecessor_localization {n c : ℕ}
    (hc : Bad c) (hn : 0 < n)
    (hhit : ∃ t : ℕ, JointCollatz.iter t n = c) :
    ∃ r : ℕ, isFailure r ∧ r < c ^ 2 ∧ basin r n := by
  have hbad : Bad n := by
    refine ⟨hn, ?_⟩
    intro hgood
    rcases hhit with ⟨t, ht⟩
    have hgoodc : JointCollatz.Reaches c := by
      rw [← ht]
      exact (JointCollatz.reaches_iter_iff t n).mpr hgood
    exact hc.2 hgoodc
  rcases bad_has_terminal hbad with ⟨d, r, hr, hfr⟩
  have hroot := terminal_lt_orbitMin_sq hr hfr
  have hm : orbitMin n ≤ c := orbitMin_le_of_hit hhit
  have hsq : (orbitMin n) ^ 2 ≤ c ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul hm hm
  exact ⟨r, hr, lt_of_lt_of_le hroot hsq, d, hfr⟩

/-- Iterating the exact square-root crossing inequalities yields the scale band.
The upper bound is intentionally non-strict so that depth zero is included. -/
theorem terminal_band {d n r : ℕ}
    (hr : 5 ≤ r) (h : jiter d n = r) :
    r ^ (2 ^ d) ≤ n ∧ 4 * n ≤ (4 * r) ^ (2 ^ d) := by
  induction d generalizing n with
  | zero =>
      change n = r at h
      subst n
      simp
  | succ d ih =>
      have hn := jiter_nontrivial_input hr h
      have hj := restart_ne_zero_of_terminal hr h
      have hs := successful_restart hn hj
      have hi := ih (n := J n) h
      have hlower : (r ^ (2 ^ d)) ^ 2 ≤ (J n) ^ 2 := by
        simpa only [pow_two] using Nat.mul_le_mul hi.1 hi.1
      have hupper : (4 * J n) ^ 2 ≤ ((4 * r) ^ (2 ^ d)) ^ 2 := by
        simpa only [pow_two] using Nat.mul_le_mul hi.2 hi.2
      have hexp : 2 ^ (d + 1) = 2 ^ d * 2 := by rw [pow_succ]
      simp only [hexp, pow_mul]
      constructor
      · exact hlower.trans hs.2.1
      · nlinarith [hs.2.2.1]

theorem fibre_band {r d n : ℕ}
    (hr : isFailure r) (h : fibre r d n) :
    r ^ (2 ^ d) ≤ n ∧ 4 * n ≤ (4 * r) ^ (2 ^ d) :=
  terminal_band hr.1 h.2

end CollatzDagger

end Source_Dagger_Partition_lean

/-! SOURCE BLOCK: ActualRestartProfile.lean -/
section Source_ActualRestartProfile_lean

set_option autoImplicit false

/-!
# Canonical actual Collatz restart profile

The restart, terminal roots, and uniqueness results are inherited from the
arithmetic Dagger construction. Its ordinary map is explicitly identified
with the map used by HypothesisDischarge and BrutalChain.

All masses below use the original harmonic weights on positive n <= N.
The exact cutoff is the least K with N < 2^(2^K). No numerical profile is
assumed, and the layer-splitting field is derived from the actual partition.

This is a noncomputable mathematical profile: deciding failed first passage
is not provided by a bounded orbit calculation. No analytic smallness or
predecessor-density assertion is proved here. User compiler validation is
required for this new module.
-/

noncomputable section
open scoped BigOperators

namespace CollatzActualProfile

open CollatzBrutalChain CollatzFrontierBoundary

/-! ## Exact identification of the two retained ordinary dynamics -/

theorem STEP_EQ (n : ℕ) : JointCollatz.step n = C n := rfl

theorem ITER_EQ (k n : ℕ) : JointCollatz.iter k n = iterate C k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
      change JointCollatz.iter k (JointCollatz.step n) = iterate C k (C n)
      calc
        JointCollatz.iter k (JointCollatz.step n) =
            iterate C k (JointCollatz.step n) := ih (JointCollatz.step n)
        _ = iterate C k (C n) := by rw [STEP_EQ]

theorem GOOD_IFF_REACHES (n : ℕ) :
    CollatzHypothesisDischarge.Good n ↔ JointCollatz.Reaches n := by
  change (∃ k, iterate C k n = 1) ↔ (∃ k, JointCollatz.iter k n = 1)
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, (ITER_EQ k n).trans hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, (ITER_EQ k n).symm.trans hk⟩

theorem BAD_IFF_DAGGER_BAD (n : ℕ) :
    CollatzHypothesisDischarge.Bad n ↔ CollatzDagger.Bad n := by
  unfold CollatzHypothesisDischarge.Bad CollatzDagger.Bad
  rw [GOOD_IFF_REACHES]

theorem ACTUAL_RESTART_IS_ORBIT_POINT {n : ℕ}
    (hn : 0 < n) (hj : CollatzDagger.J n ≠ 0) :
    ∃ t, iterate C t n = CollatzDagger.J n := by
  rcases CollatzDagger.J_orbit hn hj with ⟨t, ht⟩
  exact ⟨t, (ITER_EQ t n).symm.trans ht⟩

theorem ACTUAL_RESTART_ARITHMETIC {n : ℕ}
    (hn : 1 < n) (hj : CollatzDagger.J n ≠ 0) :
    0 < CollatzDagger.J n ∧
    (CollatzDagger.J n) ^ 2 ≤ n ∧
    n < 4 * (CollatzDagger.J n) ^ 2 ∧
    CollatzDagger.J n < n :=
  CollatzDagger.successful_restart hn hj

/-! ## Actual disjoint failure layers -/

/-- k successful square-root restarts, followed by first failure. -/
def failureLayer (k n : ℕ) : Prop :=
  ∃ r : ℕ, CollatzDagger.isFailure r ∧ CollatzDagger.fibre r k n

/-- First failure on one of attempts 1,...,k. -/
def absorbed (k n : ℕ) : Prop := ∃ i : ℕ, i < k ∧ failureLayer i n

theorem FAILURE_LAYER_BAD {k n : ℕ} (h : failureLayer k n) :
    CollatzHypothesisDischarge.Bad n := by
  rcases h with ⟨r, hr, hf⟩
  exact (BAD_IFF_DAGGER_BAD n).2 (CollatzDagger.bad_of_fibre hr hf)

theorem BAD_IFF_EXISTS_FAILURE_LAYER (n : ℕ) :
    CollatzHypothesisDischarge.Bad n ↔ ∃ k, failureLayer k n := by
  constructor
  · intro hn
    rcases CollatzDagger.bad_has_terminal ((BAD_IFF_DAGGER_BAD n).1 hn) with
      ⟨k, r, hr, hf⟩
    exact ⟨k, r, hr, hf⟩
  · rintro ⟨k, hk⟩
    exact FAILURE_LAYER_BAD hk

theorem FAILURE_LAYER_UNIQUE {i j n : ℕ}
    (hi : failureLayer i n) (hj : failureLayer j n) : i = j := by
  rcases hi with ⟨r, hr, hir⟩
  rcases hj with ⟨s, hs, hjs⟩
  exact (CollatzDagger.terminal_unique hr hs hir.2 hjs.2).1

theorem ABSORBED_SUCC (k n : ℕ) :
    absorbed (k + 1) n ↔ absorbed k n ∨ failureLayer k n := by
  constructor
  · rintro ⟨i, hi, hLayer⟩
    by_cases hik : i = k
    · exact Or.inr (hik ▸ hLayer)
    · exact Or.inl ⟨i, by omega, hLayer⟩
  · rintro (⟨i, hi, hLayer⟩ | hLayer)
    · exact ⟨i, by omega, hLayer⟩
    · exact ⟨k, by omega, hLayer⟩

theorem ABSORBED_LAYER_DISJOINT (k n : ℕ) :
    absorbed k n → ¬ failureLayer k n := by
  rintro ⟨i, hi, hLayer⟩ hk
  have heq := FAILURE_LAYER_UNIQUE hLayer hk
  omega

theorem ABSORBED_BAD {k n : ℕ} (h : absorbed k n) :
    CollatzHypothesisDischarge.Bad n := by
  rcases h with ⟨i, _, hi⟩
  exact FAILURE_LAYER_BAD hi

theorem FAILURE_LAYER_KILLS {k n : ℕ} (h : failureLayer k n) :
    CollatzDagger.jiter (k + 1) n = 0 := by
  rcases h with ⟨r, hr, hf⟩
  rw [CollatzDagger.jiter_add, hf.2]
  change CollatzDagger.J r = 0
  exact hr.2

theorem KILLED_PERSISTS {i k n : ℕ} (hik : i ≤ k)
    (hi : CollatzDagger.jiter i n = 0) :
    CollatzDagger.jiter k n = 0 := by
  have hk : k = i + (k - i) := by omega
  rw [hk, CollatzDagger.jiter_add, hi, CollatzDagger.jiter_zero_start]

theorem KILLED_HAS_LAYER (k n : ℕ) (hn : 0 < n)
    (hk : CollatzDagger.jiter k n = 0) : absorbed k n := by
  induction k generalizing n with
  | zero =>
      change n = 0 at hk
      omega
  | succ k ih =>
      by_cases hj : CollatzDagger.J n = 0
      · have hn1 : 1 < n := by
          by_contra h
          have hnEq : n = 1 := by omega
          have hJone : CollatzDagger.J n = 1 :=
            (congrArg CollatzDagger.J hnEq).trans CollatzDagger.J_one
          omega
        have hb := CollatzDagger.bad_of_failure hn1 hj
        refine ⟨0, Nat.zero_lt_succ k, n, ?_, hn, rfl⟩
        exact ⟨CollatzDagger.bad_ge_five hb, hj⟩
      · have hjpos : 0 < CollatzDagger.J n := Nat.pos_of_ne_zero hj
        have htail : CollatzDagger.jiter k (CollatzDagger.J n) = 0 := hk
        rcases ih (CollatzDagger.J n) hjpos htail with ⟨i, hi, r, hr, hf⟩
        refine ⟨i + 1, by omega, r, hr, hn, ?_⟩
        exact hf.2

/-- Identifies the layer union with actual dagger absorption, not a surrogate. -/
theorem ABSORBED_IFF_JITER_ZERO (k n : ℕ) :
    absorbed k n ↔ 0 < n ∧ CollatzDagger.jiter k n = 0 := by
  constructor
  · rintro ⟨i, hi, hLayer⟩
    refine ⟨(FAILURE_LAYER_BAD hLayer).1, ?_⟩
    exact KILLED_PERSISTS (by omega) (FAILURE_LAYER_KILLS hLayer)
  · rintro ⟨hn, hk⟩
    exact KILLED_HAS_LAYER k n hn hk

/-! ## Exact minimal superlogarithmic depth cutoff -/

private theorem pow_mono_base_nat {a b : ℕ} (hab : a ≤ b) (k : ℕ) :
    a ^ k ≤ b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      simpa only [pow_succ] using Nat.mul_le_mul ih hab

private theorem pow_mono_exp_nat {a m n : ℕ}
    (ha : 1 ≤ a) (hmn : m ≤ n) : a ^ m ≤ a ^ n := by
  have hs : n = m + (n - m) := by omega
  rw [hs, pow_add]
  have hp : 0 < a ^ (n - m) := pow_pos (by omega) _
  have hone : 1 ≤ a ^ (n - m) := by omega
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left (a ^ m) hone

private theorem index_lt_two_pow (n : ℕ) : n < (2 : ℕ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [pow_succ]
      have hp : 0 < (2 : ℕ) ^ n := pow_pos (by omega) _
      omega

def tower (k : ℕ) : ℕ := 2 ^ (2 ^ k)

private theorem index_lt_tower (n : ℕ) : n < tower n := by
  have h := index_lt_two_pow n
  exact lt_of_lt_of_le h (pow_mono_exp_nat (by omega) (Nat.le_of_lt h))

/-- The exact cutoff from the source: min {k : N < 2^(2^k)}. -/
def K (N : ℕ) : ℕ := Nat.find (show ∃ k, N < tower k from ⟨N, index_lt_tower N⟩)

theorem K_SPEC (N : ℕ) : N < tower (K N) :=
  Nat.find_spec (show ∃ k, N < tower k from ⟨N, index_lt_tower N⟩)

theorem K_MINIMAL {N k : ℕ} (hk : k < K N) : tower k ≤ N := by
  have h := Nat.find_min
    (show ∃ k, N < tower k from ⟨N, index_lt_tower N⟩) hk
  omega

theorem FAILURE_LAYER_LOWER_BAND {k n : ℕ} (h : failureLayer k n) :
    tower k ≤ n := by
  rcases h with ⟨r, hr, hf⟩
  have hband := (CollatzDagger.fibre_band hr hf).1
  have hr2 : 2 ≤ r := by have := hr.1; omega
  exact (pow_mono_base_nat hr2 (2 ^ k)).trans hband

/-- The orbit minimum is for the same ordinary map as the closure theorem. -/
theorem ACTUAL_MINIMUM_LE_ITERATE (n t : ℕ) :
    CollatzDagger.orbitMin n ≤ iterate C t n :=
  CollatzDagger.orbitMin_le_of_hit ⟨t, ITER_EQ t n⟩

/-- Arithmetic entry point for the logarithmic-block tail proof. -/
theorem FAILURE_LAYER_MINIMUM_BOUND {k n : ℕ} (h : failureLayer k n) :
    n < (2 * CollatzDagger.orbitMin n) ^ (2 ^ (k + 1)) := by
  rcases h with ⟨r, hr, hf⟩
  have hBand := (CollatzDagger.fibre_band hr hf).2
  have hRoot := CollatzDagger.terminal_lt_orbitMin_sq hr hf
  have hCoeff : 4 * r ≤ 4 * (CollatzDagger.orbitMin n) ^ 2 :=
    Nat.mul_le_mul_left 4 (Nat.le_of_lt hRoot)
  have hPower := pow_mono_base_nat hCoeff (2 ^ k)
  have hExp : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by
    rw [pow_succ, Nat.mul_comm]
  have hIdentity : (4 * (CollatzDagger.orbitMin n) ^ 2) ^ (2 ^ k) =
      (2 * CollatzDagger.orbitMin n) ^ (2 ^ (k + 1)) := by
    rw [hExp, pow_mul]
    congr 1
    ring
  have hStrict : n < 4 * n := by have := hf.1; omega
  exact lt_of_lt_of_le hStrict (hBand.trans (hPower.trans (le_of_eq hIdentity)))

theorem EARLY_FAILURE_MINIMUM_BOUND {k n : ℕ} (h : absorbed k n) :
    n < (2 * CollatzDagger.orbitMin n) ^ (2 ^ k) := by
  rcases h with ⟨i, hi, hLayer⟩
  have hBound := FAILURE_LAYER_MINIMUM_BOUND hLayer
  have hExp : (2 : ℕ) ^ (i + 1) ≤ 2 ^ k :=
    pow_mono_exp_nat (by omega) (by omega)
  have hMin : 0 < CollatzDagger.orbitMin n :=
    CollatzDagger.orbitMin_pos (FAILURE_LAYER_BAD hLayer).1
  have hBase : 1 ≤ 2 * CollatzDagger.orbitMin n := by omega
  exact lt_of_lt_of_le hBound (pow_mono_exp_nat hBase hExp)

theorem FAILURE_DEPTH_LT_K {N k n : ℕ}
    (hn : n ≤ N) (hLayer : failureLayer k n) : k < K N := by
  by_contra hk
  have hKk : K N ≤ k := by omega
  have hExp : (2 : ℕ) ^ K N ≤ 2 ^ k :=
    pow_mono_exp_nat (by omega) hKk
  have hTower : tower (K N) ≤ tower k :=
    pow_mono_exp_nat (by omega) hExp
  have hBand := FAILURE_LAYER_LOWER_BAND hLayer
  have hCut := K_SPEC N
  omega

/-- On the inclusive prefix n <= N, all bad mass has failed by attempt K(N). -/
theorem BAD_IFF_ABSORBED_CUTOFF {N k n : ℕ}
    (hK : K N ≤ k) (hn : n ≤ N) :
    CollatzHypothesisDischarge.Bad n ↔ absorbed k n := by
  constructor
  · intro hBad
    rcases (BAD_IFF_EXISTS_FAILURE_LAYER n).1 hBad with ⟨i, hi⟩
    exact ⟨i, lt_of_lt_of_le (FAILURE_DEPTH_LT_K hn hi) hK, hi⟩
  · exact ABSORBED_BAD

theorem NO_LAYER_AFTER_K {N k n : ℕ}
    (hK : K N ≤ k) (hn : n ≤ N) : ¬ failureLayer k n := by
  intro hLayer
  have := FAILURE_DEPTH_LT_K hn hLayer
  omega

/-! ## Finite original-source harmonic masses -/

private theorem density_congr_on_prefix (F G : ℕ → Prop) (N : ℕ)
    (h : ∀ n : ℕ, n ≤ N → (F n ↔ G n)) :
    DaggerMazur.density F (N + 1) = DaggerMazur.density G (N + 1) := by
  classical
  unfold DaggerMazur.density
  congr 1
  unfold DaggerMazur.mass
  apply Finset.sum_congr rfl
  intro n hn
  have hnN : n ≤ N := by have := Finset.mem_range.mp hn; omega
  simp only [h n hnN]

private theorem density_disjoint_union (F G : ℕ → Prop) (X : ℕ)
    (hDisj : ∀ n, F n → ¬ G n) :
    DaggerMazur.density (fun n => F n ∨ G n) X =
      DaggerMazur.density F X + DaggerMazur.density G X := by
  classical
  have hm : DaggerMazur.mass (fun n => F n ∨ G n) X =
      DaggerMazur.mass F X + DaggerMazur.mass G X := by
    unfold DaggerMazur.mass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hf : F n
    · have hg : ¬ G n := hDisj n hf
      simp [hf, hg]
    · by_cases hg : G n
      · simp [hf, hg]
      · simp [hf, hg]
  unfold DaggerMazur.density
  rw [hm, add_div]

private theorem density_mono (F G : ℕ → Prop) (X : ℕ)
    (hFG : ∀ n, F n → G n) :
    DaggerMazur.density F X ≤ DaggerMazur.density G X := by
  exact div_le_div_of_nonneg_right
    (DaggerMazur.mass_mono_set hFG X) (DaggerMazur.H_nonneg X)

def layerMass (N k : ℕ) : ℝ :=
  DaggerMazur.density (failureLayer k) (N + 1)

def absorbedMass (N k : ℕ) : ℝ :=
  DaggerMazur.density (absorbed k) (N + 1)

theorem LAYER_MASS_NONNEG (N k : ℕ) : 0 ≤ layerMass N k :=
  DaggerMazur.density_nonneg _ _

theorem ABSORBED_MASS_NONNEG (N k : ℕ) : 0 ≤ absorbedMass N k :=
  DaggerMazur.density_nonneg _ _

theorem LAYER_MASS_LE_BAD (N k : ℕ) :
    layerMass N k ≤ CollatzHypothesisDischarge.actualBadMass N := by
  exact density_mono _ _ _ (fun _ h => FAILURE_LAYER_BAD h)

theorem ABSORBED_MASS_LE_BAD (N k : ℕ) :
    absorbedMass N k ≤ CollatzHypothesisDischarge.actualBadMass N := by
  exact density_mono _ _ _ (fun _ h => ABSORBED_BAD h)

theorem ABSORBED_MASS_ZERO (N : ℕ) : absorbedMass N 0 = 0 := by
  classical
  simp [absorbedMass, absorbed, DaggerMazur.density, DaggerMazur.mass]

theorem ABSORBED_MASS_STEP (N k : ℕ) :
    absorbedMass N (k + 1) = absorbedMass N k + layerMass N k := by
  calc
    absorbedMass N (k + 1) =
        DaggerMazur.density (fun n => absorbed k n ∨ failureLayer k n) (N + 1) :=
      density_congr_on_prefix _ _ N (fun n _ => ABSORBED_SUCC k n)
    _ = absorbedMass N k + layerMass N k :=
      density_disjoint_union _ _ _ (ABSORBED_LAYER_DISJOINT k)

theorem ABSORBED_MASS_EQ_SUM (N k : ℕ) :
    absorbedMass N k = ∑ i ∈ Finset.range k, layerMass N i := by
  induction k with
  | zero => simp [ABSORBED_MASS_ZERO]
  | succ k ih => rw [ABSORBED_MASS_STEP, ih, Finset.sum_range_succ]

theorem ABSORBED_MASS_SATURATES (N k : ℕ) (hK : K N ≤ k) :
    absorbedMass N k = CollatzHypothesisDischarge.actualBadMass N := by
  exact density_congr_on_prefix _ _ N
    (fun _ hn => (BAD_IFF_ABSORBED_CUTOFF hK hn).symm)

theorem ACTUAL_BAD_MASS_EQ_LAYER_SUM (N : ℕ) :
    CollatzHypothesisDischarge.actualBadMass N =
      ∑ k ∈ Finset.range (K N), layerMass N k := by
  exact (ABSORBED_MASS_SATURATES N (K N) (le_refl _)).symm.trans
    (ABSORBED_MASS_EQ_SUM N (K N))

theorem LAYER_MASS_ZERO_AFTER_K (N k : ℕ) (hK : K N ≤ k) :
    layerMass N k = 0 := by
  calc
    layerMass N k = DaggerMazur.density (fun _ => False) (N + 1) := by
      apply density_congr_on_prefix
      intro n hn
      exact iff_false_intro (NO_LAYER_AFTER_K hK hn)
    _ = 0 := DaggerMazur.density_false _

/-! ## Actual finite maximum and the proved split -/

def maxPrefix (N : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => max (maxPrefix N k) (layerMass N k)

def layerMax (N : ℕ) : ℝ := maxPrefix N (K N)

private theorem maxPrefix_nonneg (N k : ℕ) : 0 ≤ maxPrefix N k := by
  induction k with
  | zero => exact le_refl 0
  | succ k ih => exact ih.trans (le_max_left _ _)

private theorem layer_le_maxPrefix (N k : ℕ) :
    ∀ i : ℕ, i < k → layerMass N i ≤ maxPrefix N k := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
      intro i hi
      by_cases hik : i = k
      · subst i
        exact le_max_right _ _
      · exact (ih i (by omega)).trans (le_max_left _ _)

private theorem maxPrefix_le_bad (N k : ℕ) :
    maxPrefix N k ≤ CollatzHypothesisDischarge.actualBadMass N := by
  induction k with
  | zero => exact DaggerMazur.density_nonneg _ _
  | succ k ih => exact max_le ih (LAYER_MASS_LE_BAD N k)

theorem LAYER_MAX_NONNEG (N : ℕ) : 0 ≤ layerMax N :=
  maxPrefix_nonneg N (K N)

theorem LAYER_MAX_LE_BAD (N : ℕ) :
    layerMax N ≤ CollatzHypothesisDischarge.actualBadMass N :=
  maxPrefix_le_bad N (K N)

theorem LAYER_LE_MAX (N k : ℕ) : layerMass N k ≤ layerMax N := by
  by_cases hk : k < K N
  · exact layer_le_maxPrefix N (K N) k hk
  · rw [LAYER_MASS_ZERO_AFTER_K N k (by omega)]
    exact LAYER_MAX_NONNEG N

private theorem maxPrefix_le_of (N k : ℕ) (t : ℝ) :
    0 ≤ t → (∀ i : ℕ, i < k → layerMass N i ≤ t) → maxPrefix N k ≤ t := by
  induction k with
  | zero => intro h0 _; exact h0
  | succ k ih =>
      intro h0 hLayers
      exact max_le (ih h0 (fun i hi => hLayers i (by omega)))
        (hLayers k (Nat.lt_succ_self k))

/-- Exact maximum property, with value zero on an empty prefix. -/
theorem LAYER_MAX_LE_IFF (N : ℕ) (t : ℝ) :
    layerMax N ≤ t ↔ 0 ≤ t ∧ ∀ k : ℕ, k < K N → layerMass N k ≤ t := by
  constructor
  · intro h
    refine ⟨(LAYER_MAX_NONNEG N).trans h, ?_⟩
    intro k _hk
    exact (LAYER_LE_MAX N k).trans h
  · rintro ⟨h0, hLayers⟩
    exact maxPrefix_le_of N (K N) t h0 hLayers

theorem ABSORBED_ADD_BOUND (N k M : ℕ) :
    absorbedMass N (k + M) ≤ absorbedMass N k + (M : ℝ) * layerMax N := by
  induction M with
  | zero => simp
  | succ M ih =>
      calc
        absorbedMass N (k + (M + 1)) =
            absorbedMass N (k + M) + layerMass N (k + M) := by
          rw [Nat.add_succ, ABSORBED_MASS_STEP]
        _ ≤ (absorbedMass N k + (M : ℝ) * layerMax N) + layerMax N :=
          add_le_add ih (LAYER_LE_MAX N (k + M))
        _ = absorbedMass N k + ((M + 1 : ℕ) : ℝ) * layerMax N := by
          push_cast; ring

/-- The layer split is derived for every N and M, including empty cutoffs. -/
theorem ACTUAL_LAYER_SPLIT (N M : ℕ) :
    CollatzHypothesisDischarge.actualBadMass N ≤
      (M : ℝ) * layerMax N + absorbedMass N (K N - M) := by
  have hCover : K N ≤ (K N - M) + M := by omega
  have hBound := ABSORBED_ADD_BOUND N (K N - M) M
  rw [ABSORBED_MASS_SATURATES N _ hCover] at hBound
  linarith

/-- Canonical actual profile. There is no structural or mass-binding parameter. -/
def actualProfile : RestartMassProfile where
  bad := CollatzHypothesisDischarge.actualBadMass
  layerMax := layerMax
  reverseMass := fun N M => absorbedMass N (K N - M)
  layer_split := fun N M _ => ACTUAL_LAYER_SPLIT N M

theorem ACTUAL_BAD_MASS_BINDING :
    CollatzHypothesisDischarge.ActualBadMassBinding actualProfile := by
  intro N
  rfl

theorem ACTUAL_PROFILE_LAYERMAX (N : ℕ) :
    actualProfile.layerMax N = layerMax N := rfl

theorem ACTUAL_PROFILE_REVERSE_MASS (N M : ℕ) :
    actualProfile.reverseMass N M = absorbedMass N (K N - M) := rfl

/-- The local failure-layer difference identity concerns actual restart masses. -/
theorem ACTUAL_LAYER_AS_DIFFERENCE (N k : ℕ) :
    layerMass N k = absorbedMass N (k + 1) - absorbedMass N k := by
  rw [ABSORBED_MASS_STEP]
  ring

/-- The finite Abel formula specializes to the actual arithmetic layer profile. -/
theorem ACTUAL_DISCRETE_PARTIAL_INTEGRATION (N : ℕ) (z : ℝ) :
    (∑ k ∈ Finset.range (K N), z ^ k * layerMass N k) =
      z ^ K N * CollatzHypothesisDischarge.actualBadMass N +
        (1 - z) * (∑ k ∈ Finset.range (K N), z ^ k * absorbedMass N (k + 1)) := by
  have h := DISCRETE_PARTIAL_INTEGRATION (absorbedMass N) z (K N)
  simp only [← ACTUAL_LAYER_AS_DIFFERENCE,
    ABSORBED_MASS_SATURATES N (K N) (le_refl _), ABSORBED_MASS_ZERO,
    sub_zero] at h
  exact h

/-! ## Final closure signatures without arbitrary p or hActual -/

def ActualFrontier : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ,
    ∃ N : ℕ, N₀ ≤ N ∧ layerMax N < ε

def ActualFiniteTail (C₀ ρ B : ℝ) : Prop :=
  ∀ M N : ℕ, 3 ≤ M → 1 ≤ N →
    absorbedMass N (K N - M) ≤ C₀ * ρ ^ M + B / DaggerMazur.H (N + 1)

theorem ACTUAL_PREDECESSOR_TO_GAP
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity) :
    MazurBadMassGap actualProfile :=
  CollatzHypothesisDischarge.MAZUR_GAP_FROM_ACTUAL_PREDECESSORS
    actualProfile ACTUAL_BAD_MASS_BINDING hPred

theorem ACTUAL_FINITE_TAIL_FRONTIER_PREDECESSOR_CLOSURE
    (C₀ ρ B : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hFinite : ActualFiniteTail C₀ ρ B)
    (hFrontier : ActualFrontier)
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity) :
    Collatz := by
  exact CollatzHypothesisDischarge.FINITE_TAIL_FRONTIER_PREDECESSOR_CLOSURE
    actualProfile C₀ ρ B hρ0 hρ1 ACTUAL_BAD_MASS_BINDING hFinite hFrontier hPred

theorem ACTUAL_ASYMPTOTIC_FRONTIER_PREDECESSOR_CLOSURE
    (C₀ ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hEnv : ∀ M : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        absorbedMass N (K N - M) ≤ C₀ * ρ ^ M + ε)
    (hFrontier : ActualFrontier)
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity) :
    Collatz := by
  exact CollatzHypothesisDischarge.ASYMPTOTIC_CLOSURE_WITH_SELECTOR_AND_GAP_DERIVED
    actualProfile C₀ ρ hρ0 hρ1 ACTUAL_BAD_MASS_BINDING hEnv hFrontier hPred

/-- The zero-profile converse is supplied without a density or tail input. -/
theorem ACTUAL_FRONTIER_OF_COLLATZ (hC : Collatz) : ActualFrontier := by
  have hBadZero : ∀ N : ℕ, CollatzHypothesisDischarge.actualBadMass N = 0 := by
    intro N
    calc
      CollatzHypothesisDischarge.actualBadMass N =
          DaggerMazur.density (fun _ => False) (N + 1) := by
        apply density_congr_on_prefix
        intro n hn
        apply iff_false_intro
        intro hBad
        exact hBad.2 (hC n hBad.1)
      _ = 0 := DaggerMazur.density_false _
  intro ε hε N₀
  refine ⟨N₀, le_refl _, ?_⟩
  have hBound := LAYER_MAX_LE_BAD N₀
  rw [hBadZero N₀] at hBound
  exact lt_of_le_of_lt hBound hε

/-- Conditional equivalence; it is not a proof of either side. -/
theorem ACTUAL_FRONTIER_IFF_COLLATZ
    (C₀ ρ B : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hFinite : ActualFiniteTail C₀ ρ B)
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity) :
    ActualFrontier ↔ Collatz := by
  constructor
  · intro hFrontier
    exact ACTUAL_FINITE_TAIL_FRONTIER_PREDECESSOR_CLOSURE
      C₀ ρ B hρ0 hρ1 hFinite hFrontier hPred
  · exact ACTUAL_FRONTIER_OF_COLLATZ

end CollatzActualProfile

end

end Source_ActualRestartProfile_lean

/-! SOURCE BLOCK: DirectBasinClosure.lean -/
section Source_DirectBasinClosure_lean

set_option autoImplicit false

/-!
# Direct actual predecessor-basin pathway

The global terminal-tail assumption is bypassed, not asserted as proved.
For a fixed target c, every predecessor has orbit minimum at most c.
This supplies an elementary tail bound on that particular predecessor basin.
The final implication retains exactly ActualFrontier and
ActualPredecessorDensity. All original-source weights are preserved.

This new source has not been compiled in the preparation workspace.
-/

noncomputable section
open Filter
open scoped BigOperators Topology

namespace CollatzDirectBasin

open CollatzBrutalChain CollatzHypothesisDischarge CollatzActualProfile

/-! ## Finite harmonic facts: inclusive source cutoff N -/

theorem H_MONOTONE {X Y : ℕ} (hXY : X ≤ Y) :
    DaggerMazur.H X ≤ DaggerMazur.H Y := by
  unfold DaggerMazur.H
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hXY)
  intro n _hnY _hnX
  exact inv_nonneg.mpr (Nat.cast_nonneg n)

theorem H_UPPER_LOG (X : ℕ) :
    DaggerMazur.H X ≤ 1 + Real.log (X : ℝ) := by
  have h := harmonic_le_one_add_log X
  have hi : 0 ≤ (X : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg X)
  rw [DaggerMazur.H_eq_harmonic_sub_inv]
  linarith

/-- No counting estimate on a truncated orbit is substituted for support. -/
theorem MASS_LE_H_OF_SUPPORT (F : ℕ → Prop) (X L : ℕ)
    (hSupport : ∀ n, F n → n < L) :
    DaggerMazur.mass F X ≤ DaggerMazur.H L := by
  by_cases hXL : X ≤ L
  · exact (DaggerMazur.mass_le_H F X).trans (H_MONOTONE hXL)
  · have hLX : L ≤ X := by omega
    have heq : DaggerMazur.mass F L = DaggerMazur.mass F X := by
      apply DaggerMazur.mass_gap_eq hLX
      intro n hnL _hnX hnF
      have := hSupport n hnF
      omega
    rw [← heq]
    exact DaggerMazur.mass_le_H F L

private theorem nat_pow_mono_base {a b : ℕ} (hab : a ≤ b) (j : ℕ) :
    a ^ j ≤ b ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
      simpa only [pow_succ] using Nat.mul_le_mul ih hab

def basinMass (c N : ℕ) : ℝ :=
  DaggerMazur.density (Predecessor c) (N + 1)

def basinEarly (c N k : ℕ) : ℝ :=
  DaggerMazur.density (fun n => Predecessor c n ∧ absorbed k n) (N + 1)

def basinCoefficient (c : ℕ) : ℝ :=
  2 * Real.log (2 * (c : ℝ)) / Real.log 2

theorem BASIN_MASS_NONNEG (c N : ℕ) : 0 ≤ basinMass c N :=
  DaggerMazur.density_nonneg _ _

theorem BASIN_EARLY_NONNEG (c N k : ℕ) : 0 ≤ basinEarly c N k :=
  DaggerMazur.density_nonneg _ _

theorem BASIN_COEFFICIENT_NONNEG {c : ℕ} (hc : 0 < c) :
    0 ≤ basinCoefficient c := by
  have hcR : 1 ≤ (c : ℝ) := by exact_mod_cast (show 1 ≤ c by omega)
  have hLog : 0 ≤ Real.log (2 * (c : ℝ)) := Real.log_nonneg (by linarith)
  have hTwo : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  exact div_nonneg (mul_nonneg (by norm_num) hLog) (le_of_lt hTwo)

/-! ## Actual arithmetic localization -/

theorem PREDECESSOR_MINIMUM_LE {c n : ℕ} (hn : Predecessor c n) :
    CollatzDagger.orbitMin n ≤ c := by
  rcases hn with ⟨_hnpos, t, ht⟩
  have h := ACTUAL_MINIMUM_LE_ITERATE n t
  rw [ht] at h
  exact h

theorem BASIN_EARLY_SIZE_BOUND {c k n : ℕ}
    (hn : Predecessor c n) (hEarly : absorbed k n) :
    n < (2 * c) ^ (2 ^ k) := by
  have hMin : 2 * CollatzDagger.orbitMin n ≤ 2 * c :=
    Nat.mul_le_mul_left 2 (PREDECESSOR_MINIMUM_LE hn)
  exact lt_of_lt_of_le (EARLY_FAILURE_MINIMUM_BOUND hEarly)
    (nat_pow_mono_base hMin (2 ^ k))

/-- A fixed predecessor target restricts terminal roots to a finite set.
It does not bound ordinary first-passage clocks. -/
theorem PREDECESSOR_FINITE_ROOT_LOCALIZATION {c n : ℕ}
    (hc : Bad c) (hn : Predecessor c n) :
    ∃ r : ℕ, CollatzDagger.isFailure r ∧ r < c ^ 2 ∧
      CollatzDagger.basin r n := by
  have hHit : ∃ t, JointCollatz.iter t n = c := by
    rcases hn.2 with ⟨t, ht⟩
    exact ⟨t, (ITER_EQ t n).trans ht⟩
  exact CollatzDagger.predecessor_localization
    ((BAD_IFF_DAGGER_BAD c).1 hc) hn.1 hHit

theorem BASIN_EARLY_PREFIX_BOUND (c N k : ℕ) :
    basinEarly c N k ≤
      DaggerMazur.H ((2 * c) ^ (2 ^ k)) / DaggerMazur.H (N + 1) := by
  change DaggerMazur.mass (fun n => Predecessor c n ∧ absorbed k n) (N + 1) /
      DaggerMazur.H (N + 1) ≤
      DaggerMazur.H ((2 * c) ^ (2 ^ k)) / DaggerMazur.H (N + 1)
  apply div_le_div_of_nonneg_right _ (DaggerMazur.H_nonneg (N + 1))
  apply MASS_LE_H_OF_SUPPORT
  intro n hn
  exact BASIN_EARLY_SIZE_BOUND hn.1 hn.2

theorem BASIN_EARLY_LOG_BOUND (c N k : ℕ) :
    basinEarly c N k ≤
      (1 + (2 : ℝ) ^ k * Real.log (2 * (c : ℝ))) /
        DaggerMazur.H (N + 1) := by
  have hBase : ((2 * c : ℕ) : ℝ) = 2 * (c : ℝ) := by
    calc
      ((2 * c : ℕ) : ℝ) = ((2 : ℕ) : ℝ) * (c : ℝ) := Nat.cast_mul 2 c
      _ = 2 * (c : ℝ) := by norm_num
  have hExponent : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by
    calc
      ((2 ^ k : ℕ) : ℝ) = ((2 : ℕ) : ℝ) ^ k := Nat.cast_pow 2 k
      _ = (2 : ℝ) ^ k := by norm_num
  have hLog : Real.log (((2 * c) ^ (2 ^ k) : ℕ) : ℝ) =
      (2 : ℝ) ^ k * Real.log (2 * (c : ℝ)) := by
    calc
      Real.log (((2 * c) ^ (2 ^ k) : ℕ) : ℝ) =
          Real.log (((2 * c : ℕ) : ℝ) ^ (2 ^ k)) :=
        congrArg Real.log (Nat.cast_pow (2 * c) (2 ^ k))
      _ = ((2 ^ k : ℕ) : ℝ) * Real.log ((2 * c : ℕ) : ℝ) :=
        Real.log_pow ((2 * c : ℕ) : ℝ) (2 ^ k)
      _ = (2 : ℝ) ^ k * Real.log (2 * (c : ℝ)) := by
        rw [hBase, hExponent]
  have hu : DaggerMazur.H ((2 * c) ^ (2 ^ k)) ≤
      1 + (2 : ℝ) ^ k * Real.log (2 * (c : ℝ)) := by
    calc
      DaggerMazur.H ((2 * c) ^ (2 ^ k)) ≤
          1 + Real.log (((2 * c) ^ (2 ^ k) : ℕ) : ℝ) :=
        H_UPPER_LOG ((2 * c) ^ (2 ^ k))
      _ = 1 + (2 : ℝ) ^ k * Real.log (2 * (c : ℝ)) :=
        congrArg (fun x : ℝ => 1 + x) hLog
  exact (BASIN_EARLY_PREFIX_BOUND c N k).trans
    (div_le_div_of_nonneg_right hu (DaggerMazur.H_nonneg (N + 1)))

private theorem absorbed_mono {i j n : ℕ} (hij : i ≤ j)
    (hi : absorbed i n) : absorbed j n := by
  rcases hi with ⟨k, hk, hLayer⟩
  exact ⟨k, lt_of_lt_of_le hk hij, hLayer⟩

/-- Intersect only the early part with the fixed basin. This avoids replacing
its tail by the larger global early-failure mass. -/
theorem BASIN_COVER_MASS {c : ℕ} (hc : Bad c) (N k M : ℕ)
    (hCover : K N ≤ k + M) :
    basinMass c N + absorbedMass N k ≤
      basinEarly c N k + absorbedMass N (k + M) := by
  classical
  have hm : DaggerMazur.mass (Predecessor c) (N + 1) +
      DaggerMazur.mass (absorbed k) (N + 1) ≤
      DaggerMazur.mass (fun n => Predecessor c n ∧ absorbed k n) (N + 1) +
      DaggerMazur.mass (absorbed (k + M)) (N + 1) := by
    unfold DaggerMazur.mass
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro n hn
    have hnN : n ≤ N := by have := Finset.mem_range.mp hn; omega
    by_cases hp : Predecessor c n
    · have hEnd : absorbed (k + M) n :=
        (BAD_IFF_ABSORBED_CUTOFF hCover hnN).1
          (PREDECESSORS_OF_BAD_ARE_BAD hc hp)
      by_cases he : absorbed k n
      · simp [hp, he, hEnd]
      · simp [hp, he, hEnd]
    · by_cases he : absorbed k n
      · have hEnd : absorbed (k + M) n := absorbed_mono (by omega) he
        simp [hp, he, hEnd]
      · simp only [hp, he, false_and, if_false, zero_add]
        by_cases hEnd : absorbed (k + M) n
        · simpa only [if_pos hEnd] using
            (inv_nonneg.mpr (Nat.cast_nonneg n) : 0 ≤ (n : ℝ)⁻¹)
        · simpa only [if_neg hEnd] using (le_refl (0 : ℝ))
  have hd := div_le_div_of_nonneg_right hm (DaggerMazur.H_nonneg (N + 1))
  simpa only [basinMass, basinEarly, absorbedMass, DaggerMazur.density, add_div]
    using hd

theorem BASIN_WINDOW_SPLIT {c : ℕ} (hc : Bad c) (N M : ℕ) :
    basinMass c N ≤ (M : ℝ) * layerMax N + basinEarly c N (K N - M) := by
  have hCover : K N ≤ (K N - M) + M := by omega
  have hb := BASIN_COVER_MASS hc N (K N - M) M hCover
  have ha := ABSORBED_ADD_BOUND N (K N - M) M
  linarith

/-! ## Depth cutoff versus harmonic normalization -/

theorem K_POS {N : ℕ} (hN : 2 ≤ N) : 0 < K N := by
  by_contra hk
  have hz : K N = 0 := by omega
  have hs := K_SPEC N
  rw [hz] at hs
  norm_num [tower] at hs
  omega

/-- The factor 2 is from minimality of K, not an asymptotic approximation. -/
theorem K_POWER_HARMONIC_BOUND {N : ℕ} (hK : 0 < K N) :
    (2 : ℝ) ^ K N * Real.log 2 ≤ 2 * DaggerMazur.H (N + 1) := by
  have hBand : tower (K N - 1) ≤ N := K_MINIMAL (by omega)
  have hPos : 0 < ((tower (K N - 1) : ℕ) : ℝ) := by
    unfold tower
    positivity
  have hCast : ((tower (K N - 1) : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show tower (K N - 1) ≤ N + 1 by omega)
  have hLog := Real.log_le_log hPos hCast
  have hBase : (2 : ℝ) ^ (K N - 1) * Real.log 2 ≤ DaggerMazur.H (N + 1) := by
    have hh := hLog.trans (DaggerMazur.log_le_H (N + 1))
    simpa only [tower, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] using hh
  have hPow : (2 : ℝ) ^ K N = 2 * (2 : ℝ) ^ (K N - 1) := by
    calc
      (2 : ℝ) ^ K N = 2 ^ ((K N - 1) + 1) := by congr 1; omega
      _ = 2 * (2 : ℝ) ^ (K N - 1) := by rw [pow_succ]; ring
  rw [hPow]
  nlinarith

theorem K_WINDOW_POWER_RATIO {N M : ℕ}
    (hN : 1 ≤ N) (hM : 1 ≤ M) (hMK : M ≤ K N) :
    (2 : ℝ) ^ (K N - M) / DaggerMazur.H (N + 1) ≤
      (2 * (1 / 2 : ℝ) ^ M) / Real.log 2 := by
  have hH : 0 < DaggerMazur.H (N + 1) := DaggerMazur.H_pos (by omega)
  have hLog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hK : 0 < K N := by omega
  have hBase := K_POWER_HARMONIC_BOUND hK
  have hInv : (2 : ℝ) ^ M * (1 / 2 : ℝ) ^ M = 1 := by
    rw [← mul_pow]
    norm_num
  have hSplit : (2 : ℝ) ^ K N = 2 ^ (K N - M) * 2 ^ M := by
    rw [← pow_add]
    congr 1
    omega
  have hCancel : (2 : ℝ) ^ K N * (1 / 2 : ℝ) ^ M = 2 ^ (K N - M) := by
    rw [hSplit, mul_assoc, hInv, mul_one]
  have hScaled : (2 : ℝ) ^ (K N - M) * Real.log 2 ≤
      (2 * DaggerMazur.H (N + 1)) * (1 / 2 : ℝ) ^ M := by
    calc
      (2 : ℝ) ^ (K N - M) * Real.log 2 =
          ((2 : ℝ) ^ K N * Real.log 2) * (1 / 2 : ℝ) ^ M := by
            rw [mul_right_comm, hCancel]
      _ ≤ (2 * DaggerMazur.H (N + 1)) * (1 / 2 : ℝ) ^ M :=
        mul_le_mul_of_nonneg_right hBase (pow_nonneg (by norm_num) _)
  apply (div_le_div_iff₀ hH hLog).2
  nlinarith

/-- Exact finite basin estimate; no global Tao tail enters. -/
theorem BASIN_EARLY_WINDOW_BOUND {c : ℕ} (hc : 0 < c)
    (N M : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M) :
    basinEarly c N (K N - M) ≤
      basinCoefficient c * (1 / 2 : ℝ) ^ M + 1 / DaggerMazur.H (N + 1) := by
  by_cases hMK : M ≤ K N
  · have hRatio := K_WINDOW_POWER_RATIO hN hM hMK
    have hcR : 1 ≤ (c : ℝ) := by exact_mod_cast (show 1 ≤ c by omega)
    have hLog : 0 ≤ Real.log (2 * (c : ℝ)) := Real.log_nonneg (by linarith)
    have hMul := mul_le_mul_of_nonneg_right hRatio hLog
    calc
      basinEarly c N (K N - M) ≤
          (1 + (2 : ℝ) ^ (K N - M) * Real.log (2 * (c : ℝ))) /
            DaggerMazur.H (N + 1) := BASIN_EARLY_LOG_BOUND c N (K N - M)
      _ = ((2 : ℝ) ^ (K N - M) / DaggerMazur.H (N + 1)) *
            Real.log (2 * (c : ℝ)) + 1 / DaggerMazur.H (N + 1) := by ring
      _ ≤ ((2 * (1 / 2 : ℝ) ^ M) / Real.log 2) *
            Real.log (2 * (c : ℝ)) + 1 / DaggerMazur.H (N + 1) :=
        _root_.add_le_add hMul (le_refl (1 / DaggerMazur.H (N + 1)))
      _ = basinCoefficient c * (1 / 2 : ℝ) ^ M + 1 / DaggerMazur.H (N + 1) := by
        unfold basinCoefficient
        ring
  · have hZero : K N - M = 0 := by omega
    have hEarly : basinEarly c N (K N - M) = 0 := by
      classical
      simp [hZero, basinEarly, absorbed, DaggerMazur.density, DaggerMazur.mass]
    rw [hEarly]
    exact add_nonneg
      (mul_nonneg (BASIN_COEFFICIENT_NONNEG hc) (pow_nonneg (by norm_num) _))
      (div_nonneg (by norm_num) (DaggerMazur.H_nonneg _))

theorem DIRECT_BASIN_TERMINAL_BOUND {c : ℕ} (hc : Bad c)
    (N M : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M) :
    basinMass c N ≤ (M : ℝ) * layerMax N +
      basinCoefficient c * (1 / 2 : ℝ) ^ M + 1 / DaggerMazur.H (N + 1) := by
  have hs := BASIN_WINDOW_SPLIT hc N M
  have he := BASIN_EARLY_WINDOW_BOUND hc.1 N M hN hM
  linarith

/-! ## Preserve the fixed-target density rather than only total bad mass -/

theorem BASIN_POSITIVE_HARMONIC_GAP {c : ℕ}
    (hDensity : DaggerMazur.PosLowerDensity (Predecessor c)) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N : ℕ,
      N₀ ≤ N → η ≤ basinMass c N := by
  rcases DaggerMazur.positive_harmonic_lower hDensity with ⟨η, hη, hEvent⟩
  rcases eventually_atTop.1 hEvent with ⟨N₀, hN₀⟩
  refine ⟨η, hη, N₀, ?_⟩
  intro N hN
  exact hN₀ (N + 1) (by omega)

/-- The fixed basin forces a positive maximal-layer floor without a Tao input. -/
theorem BAD_BASIN_FORCES_HEAVY_WINDOW {c : ℕ} (hc : Bad c)
    (hDensity : DaggerMazur.PosLowerDensity (Predecessor c)) :
    ∃ η : ℝ, 0 < η ∧ ∃ M : ℕ, 1 ≤ M ∧ ∃ N₀ : ℕ,
      1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → η / 2 < (M : ℝ) * layerMax N := by
  rcases BASIN_POSITIVE_HARMONIC_GAP hDensity with ⟨η, hη, NGap, hGap⟩
  have hQuarter : 0 < η / 4 := by linarith
  rcases GEOMETRIC_SELECTOR_AFTER (basinCoefficient c) (1 / 2)
      (by norm_num) (by norm_num) (η / 4) hQuarter 1 with ⟨M, hM, hGeo⟩
  rcases HARMONIC_ERROR_EVENTUALLY_SMALL 1 (η / 4) hQuarter with ⟨NErr, hErr⟩
  refine ⟨η, hη, M, by omega, max 1 (max NGap NErr), le_max_left _ _, ?_⟩
  intro N hN
  have hN1 : 1 ≤ N := by omega
  have hNGap : NGap ≤ N := by omega
  have hNErr : NErr ≤ N := by omega
  have hg := hGap N hNGap
  have he := hErr N hNErr
  have hs := DIRECT_BASIN_TERMINAL_BOUND hc N M hN1 (by omega)
  linarith

theorem BAD_BASIN_FORCES_LAYER_FLOOR {c : ℕ} (hc : Bad c)
    (hDensity : DaggerMazur.PosLowerDensity (Predecessor c)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → δ < layerMax N := by
  rcases BAD_BASIN_FORCES_HEAVY_WINDOW hc hDensity with
    ⟨η, hη, M, hM, N₀, _hN₀, hHeavy⟩
  have hMR : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  refine ⟨η / (2 * (M : ℝ)), by positivity, N₀, ?_⟩
  intro N hN
  apply (div_lt_iff₀ (by positivity : 0 < 2 * (M : ℝ))).2
  have hh := hHeavy N hN
  nlinarith

theorem BAD_BASIN_CONTRADICTS_FRONTIER {c : ℕ} (hc : Bad c)
    (hDensity : DaggerMazur.PosLowerDensity (Predecessor c))
    (hFrontier : ActualFrontier) : False := by
  rcases BAD_BASIN_FORCES_LAYER_FLOOR hc hDensity with ⟨δ, hδ, N₀, hFloor⟩
  rcases hFrontier δ hδ N₀ with ⟨N, hN, hSmall⟩
  exact (not_lt_of_ge (le_of_lt (hFloor N hN))) hSmall

/-- Main reorganized closure: no tail, no profile, and no numerical parameter. -/
theorem ACTUAL_FRONTIER_PREDECESSOR_CLOSURE
    (hFrontier : ActualFrontier) (hPred : ActualPredecessorDensity) : Collatz := by
  classical
  by_contra hNot
  rcases NOT_COLLATZ_HAS_BAD hNot with ⟨n, hn⟩
  rcases BAD_HAS_ELIGIBLE_TARGET n hn with ⟨c, hc, hc3⟩
  exact BAD_BASIN_CONTRADICTS_FRONTIER hc (hPred c hc.1 hc3) hFrontier

theorem ACTUAL_FRONTIER_IFF_COLLATZ_NO_TAO
    (hPred : ActualPredecessorDensity) : ActualFrontier ↔ Collatz := by
  constructor
  · intro hFrontier
    exact ACTUAL_FRONTIER_PREDECESSOR_CLOSURE hFrontier hPred
  · exact ACTUAL_FRONTIER_OF_COLLATZ

/-- Failure with predecessor density gives a uniform-in-N positive layer floor. -/
theorem COUNTEREXAMPLE_FORCES_EVENTUAL_LAYER_FLOOR
    (hPred : ActualPredecessorDensity) (hNot : ¬ Collatz) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → δ < layerMax N := by
  rcases NOT_COLLATZ_HAS_BAD hNot with ⟨n, hn⟩
  rcases BAD_HAS_ELIGIBLE_TARGET n hn with ⟨c, hc, hc3⟩
  exact BAD_BASIN_FORCES_LAYER_FLOOR hc (hPred c hc.1 hc3)

end CollatzDirectBasin

end

end Source_DirectBasinClosure_lean

/-! SOURCE BLOCK: FrontierTarget.lean -/
section Source_FrontierTarget_lean

set_option autoImplicit false

/-!
# Hard-first target after the direct basin reorganization

These interfaces retain one common source cutoff for every layer at a
requested accuracy. They do not assert a proof of actual Frontier smallness.
The finite layer goal uses true failure events and is noncomputable.
-/

noncomputable section
open scoped BigOperators

namespace CollatzHardFrontier

open CollatzBrutalChain CollatzHypothesisDischarge CollatzActualProfile
open CollatzDirectBasin

/-- One fixed cutoff and a finite collection of true arithmetic layer inequalities. -/
def DyadicLayerGoal (q N : ℕ) : Prop :=
  ∀ k : ℕ, k < K N → layerMass N k ≤ (1 / 2 : ℝ) ^ q

/-- Countable dyadic precision, with all layers sharing the same favorable cutoff. -/
def HardFrontier : Prop :=
  ∀ q N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ DyadicLayerGoal q N

/-- Exact negation of cofinal smallness, not a new stronger obstruction. -/
def EventualPositiveLayerFloor : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → δ ≤ layerMax N

theorem DYADIC_GOAL_IFF_MAX_BOUND (q N : ℕ) :
    DyadicLayerGoal q N ↔ layerMax N ≤ (1 / 2 : ℝ) ^ q := by
  constructor
  · intro h
    exact (LAYER_MAX_LE_IFF N _).2 ⟨pow_nonneg (by norm_num) _, h⟩
  · intro h k _hk
    exact (LAYER_LE_MAX N k).trans h

theorem ACTUAL_FRONTIER_IFF_DYADIC_TARGET : ActualFrontier ↔ HardFrontier := by
  constructor
  · intro hFrontier q N₀
    have hPos : 0 < (1 / 2 : ℝ) ^ q := pow_pos (by norm_num) _
    rcases hFrontier ((1 / 2 : ℝ) ^ q) hPos N₀ with ⟨N, hN, hSmall⟩
    exact ⟨N, hN, (DYADIC_GOAL_IFF_MAX_BOUND q N).2 (le_of_lt hSmall)⟩
  · intro hTarget ε hε N₀
    rcases GEOMETRIC_SELECTOR_AFTER 1 (1 / 2) (by norm_num) (by norm_num)
        ε hε 0 with ⟨q, _hq, hqSmall⟩
    have hPow : (1 / 2 : ℝ) ^ q < ε := by simpa only [one_mul] using hqSmall
    rcases hTarget q N₀ with ⟨N, hN, hGoal⟩
    exact ⟨N, hN, lt_of_le_of_lt ((DYADIC_GOAL_IFF_MAX_BOUND q N).1 hGoal) hPow⟩

theorem ACTUAL_FRONTIER_IFF_NO_POSITIVE_FLOOR :
    ActualFrontier ↔ ¬ EventualPositiveLayerFloor := by
  classical
  constructor
  · intro hFrontier hFloor
    rcases hFloor with ⟨δ, hδ, N₀, hN₀⟩
    rcases hFrontier δ hδ N₀ with ⟨N, hN, hSmall⟩
    exact (not_lt_of_ge (hN₀ N hN)) hSmall
  · intro hNoFloor ε hε N₀
    by_contra hNone
    apply hNoFloor
    refine ⟨ε, hε, N₀, ?_⟩
    intro N hN
    apply le_of_not_gt
    intro hSmall
    exact hNone ⟨N, hN, hSmall⟩

theorem HARD_FRONTIER_PREDECESSOR_CLOSURE
    (hTarget : HardFrontier) (hPred : ActualPredecessorDensity) : Collatz :=
  ACTUAL_FRONTIER_PREDECESSOR_CLOSURE
    (ACTUAL_FRONTIER_IFF_DYADIC_TARGET.2 hTarget) hPred

theorem HARD_FRONTIER_IFF_COLLATZ
    (hPred : ActualPredecessorDensity) : HardFrontier ↔ Collatz := by
  constructor
  · intro hTarget
    exact HARD_FRONTIER_PREDECESSOR_CLOSURE hTarget hPred
  · intro hCollatz
    exact ACTUAL_FRONTIER_IFF_DYADIC_TARGET.1 (ACTUAL_FRONTIER_OF_COLLATZ hCollatz)

/-- A proposed computable bound must dominate every actual layer; its name alone
cannot supply this arithmetic proof. -/
def ActualLayerMajorant (U : ℕ → ℕ → ℝ) : Prop :=
  ∀ N k : ℕ, k < K N → layerMass N k ≤ U N k

def CofinalDyadicMajorant (U : ℕ → ℕ → ℝ) : Prop :=
  ∀ q N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
    ∀ k : ℕ, k < K N → U N k ≤ (1 / 2 : ℝ) ^ q

theorem SOUND_MAJORANT_DISCHARGES_FRONTIER (U : ℕ → ℕ → ℝ)
    (hSound : ActualLayerMajorant U) (hSmall : CofinalDyadicMajorant U) :
    ActualFrontier := by
  apply ACTUAL_FRONTIER_IFF_DYADIC_TARGET.2
  intro q N₀
  rcases hSmall q N₀ with ⟨N, hN, hBound⟩
  refine ⟨N, hN, ?_⟩
  intro k hk
  exact (hSound N k hk).trans (hBound k hk)

/-! ## Test the quantifier relaxation before attempting an arithmetic proof -/

def leftSpike (N : ℕ) : ℝ := if N % 2 = 0 then 0 else 1

def rightSpike (N : ℕ) : ℝ := if N % 2 = 0 then 1 else 0

theorem LEFT_SPIKE_COFINALLY_ZERO (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ leftSpike N = 0 := by
  refine ⟨2 * N₀, by omega, ?_⟩
  have he : (2 * N₀) % 2 = 0 := by omega
  simp [leftSpike, he]

theorem RIGHT_SPIKE_COFINALLY_ZERO (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ rightSpike N = 0 := by
  refine ⟨2 * N₀ + 1, by omega, ?_⟩
  have he : (2 * N₀ + 1) % 2 ≠ 0 := by omega
  simp [rightSpike]

theorem ALTERNATING_MAX_ONE (N : ℕ) :
    max (leftSpike N) (rightSpike N) = 1 := by
  by_cases he : N % 2 = 0
  · norm_num [leftSpike, rightSpike, he]
  · norm_num [leftSpike, rightSpike, he]

/-- Separate favorable cutoffs for separate coordinates are insufficient.
This is an abstract two-coordinate example, not an arithmetic Collatz model. -/
theorem SEPARATE_COFINAL_ZERO_DOES_NOT_GIVE_COMMON_SMALLNESS :
    ¬ (∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ,
      ∃ N : ℕ, N₀ ≤ N ∧ max (leftSpike N) (rightSpike N) < ε) := by
  intro h
  rcases h (1 / 2) (by norm_num) 0 with ⟨N, _hN, hSmall⟩
  rw [ALTERNATING_MAX_ONE] at hSmall
  norm_num at hSmall

end CollatzHardFrontier

end

end Source_FrontierTarget_lean

/-! SOURCE BLOCK: ZeroDensityCore.lean -/
section Source_ZeroDensityCore_lean

set_option autoImplicit false

noncomputable section
open Filter

namespace CollatzZeroDensityCore

open CollatzBrutalChain
open CollatzHypothesisDischarge
open CollatzActualProfile
open CollatzDirectBasin
open CollatzHardFrontier

/-- Cofinal epsilon-form of zero lower normalized harmonic/logarithmic density
for the fixed predecessor basin of `c`. -/
def BasinLowerLogDensityZero (c : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ,
    ∃ N : ℕ, N₀ ≤ N ∧ basinMass c N < ε

/-- ActualFrontier forces every fixed bad predecessor basin to have zero lower
normalized harmonic/logarithmic density. -/
theorem ACTUAL_FRONTIER_BAD_BASIN_LOWER_LOG_DENSITY_ZERO
    {c : ℕ} (hc : Bad c) (hFrontier : ActualFrontier) :
    BasinLowerLogDensityZero c := by
  intro ε hε N₀
  have hThird : 0 < ε / 3 := by linarith
  rcases GEOMETRIC_SELECTOR_AFTER (basinCoefficient c) (1 / 2)
      (by norm_num) (by norm_num) (ε / 3) hThird 1 with
    ⟨M, hM, hGeo⟩
  have hM1 : 1 ≤ M := by omega
  have hMR : 0 < (M : ℝ) := by
    exact_mod_cast (show 0 < M by omega)
  rcases HARMONIC_ERROR_EVENTUALLY_SMALL 1 (ε / 3) hThird with
    ⟨NErr, hErr⟩
  have hFrontEps : 0 < (ε / 3) / (M : ℝ) := div_pos hThird hMR
  rcases hFrontier ((ε / 3) / (M : ℝ)) hFrontEps
      (max 1 (max N₀ NErr)) with ⟨N, hN, hSmall⟩
  have hN1 : 1 ≤ N := by omega
  have hNN₀ : N₀ ≤ N := by omega
  have hNErr : NErr ≤ N := by omega
  have hHarm : 1 / DaggerMazur.H (N + 1) < ε / 3 := hErr N hNErr
  have hMul := mul_lt_mul_of_pos_left hSmall hMR
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMR
  have hCancel : (M : ℝ) * ((ε / 3) / (M : ℝ)) = ε / 3 := by
    calc
      (M : ℝ) * ((ε / 3) / (M : ℝ)) = ((ε / 3) / (M : ℝ)) * (M : ℝ) := mul_comm _ _
      _ = ε / 3 := div_mul_cancel₀ (ε / 3) hMne
  have hLayer : (M : ℝ) * layerMax N < ε / 3 := by
    simpa only [hCancel] using hMul
  have hBound := DIRECT_BASIN_TERMINAL_BOUND hc N M hN1 hM1
  refine ⟨N, hNN₀, ?_⟩
  linarith

/-- Positive lower natural predecessor density gives an eventual strictly
positive normalized harmonic/logarithmic mass for the same fixed basin. -/
theorem MAZUR_BAD_BASIN_EVENTUALLY_POSITIVE_LOG_MASS
    {c : ℕ}
    (hDensity : DaggerMazur.PosLowerDensity (Predecessor c)) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → η ≤ basinMass c N := by
  exact BASIN_POSITIVE_HARMONIC_GAP hDensity

/-- Zero lower basin mass from ActualFrontier contradicts positive predecessor
lower density for one fixed bad target. -/
theorem BAD_BASIN_ZERO_VS_MAZUR_CONTRADICTION
    {c : ℕ} (hc : Bad c)
    (hFrontier : ActualFrontier)
    (hDensity : DaggerMazur.PosLowerDensity (Predecessor c)) : False := by
  have hZero := ACTUAL_FRONTIER_BAD_BASIN_LOWER_LOG_DENSITY_ZERO hc hFrontier
  rcases MAZUR_BAD_BASIN_EVENTUALLY_POSITIVE_LOG_MASS hDensity with
    ⟨η, hη, N₀, hPos⟩
  rcases hZero η hη N₀ with ⟨N, hN, hSmall⟩
  have hLarge := hPos N hN
  linarith

/-- Core zero-density closure before binding Mazur as literature. -/
theorem ACTUAL_FRONTIER_MAZUR_ZERO_DENSITY_CLOSURE
    (hFrontier : ActualFrontier)
    (hPred : ActualPredecessorDensity) : Collatz := by
  classical
  by_contra hNot
  rcases NOT_COLLATZ_HAS_BAD hNot with ⟨n, hn⟩
  rcases BAD_HAS_ELIGIBLE_TARGET n hn with ⟨c, hc, hc3⟩
  exact BAD_BASIN_ZERO_VS_MAZUR_CONTRADICTION
    hc hFrontier (hPred c hc.1 hc3)

end CollatzZeroDensityCore

end

end Source_ZeroDensityCore_lean

/-! Public names for our actual arithmetic and analytic endpoint. -/
noncomputable section
namespace OurMathematics

abbrev FrontierA : Prop := CollatzActualProfile.ActualFrontier
abbrev MazurPredecessorDensity : Prop :=
  CollatzHypothesisDischarge.ActualPredecessorDensity
abbrev layerMass := CollatzActualProfile.layerMass
abbrev layerMax := CollatzActualProfile.layerMax
abbrev basinMass := CollatzDirectBasin.basinMass

end OurMathematics
end
