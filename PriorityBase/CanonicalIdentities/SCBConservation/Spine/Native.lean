import SCBConservation.Spine.Standard
import SCBGoal01.main

/-!
Physical interpretation of §2–3 of SCB_Construction_and_CH.md.
The native implication is imported only here. No dynamics or analysis
is used by the pure logical transfer.
-/
set_option autoImplicit false
noncomputable section
namespace SCBConservation
namespace Native
open MethbokeAddon.EhrenfestObstruction
open SingularClosure

/-- Rational real and imaginary parts on the retained Fourier modes.
The support condition uses the physical cutoff n+1. -/
def RationalPolynomial (a : SmoothDatum) (n : ℕ) : Prop :=
  a.val = finiteSynthesis (n+1) (datumFourierCoeff a.val) ∧
  ∀ k ∈ cutoffModes (n+1), ∀ j : Fin 3,
    ∃ r s : ℚ, (datumFourierCoeff a.val k j).re = (r : ℝ) ∧
      (datumFourierCoeff a.val k j).im = (s : ℝ)

/-- The three strict tests at unit viscosity and unit reciprocal scale.
The common interval is compact, and the canonical drift is continuous.
Thus the pointwise strict inequality on the whole interval gives the
strict maximum condition of the research note. -/
def Trial (b K n : ℕ) (a : SmoothDatum) (q : ℚ) : Prop :=
  K ≤ n+1 ∧ RationalPolynomial a n ∧ 0 < q ∧
  canonicalEnstrophy 1 zero_lt_one a n 0 < (b : ℝ) ∧
  (K : ℝ) < canonicalEnstrophy 1 zero_lt_one a n (q : ℝ) ∧
  ∀ t : ℝ, 0 ≤ t → t ≤ (q : ℝ) →
    canonicalDrift 1 zero_lt_one a 1 n t < -(1 / (b : ℝ))

def Pass (b K : ℕ) : Prop :=
  ∃ (n : ℕ) (a : SmoothDatum) (q : ℚ), Trial b K n a q

def Bounded : Prop := ∃ b : ℕ, 0 < b ∧ ∀ K : ℕ, 0 < K → Pass b K

theorem pass_lower {b K J : ℕ} (h : Pass b K) (hj : J ≤ K) : Pass b J := by
  obtain ⟨n, a, q, hn, hr, hq, h₀, hk, hd⟩ := h
  have he : (J : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hj
  exact ⟨n, a, q, hj.trans hn, hr, hq, h₀, he.trans_lt hk, hd⟩

/-- Unbounded target levels with one budget suffice. -/
theorem cofinal_iff : Bounded ↔
    ∃ b : ℕ, 0 < b ∧ ∀ J : ℕ, ∃ K : ℕ, J ≤ K ∧ Pass b K := by
  constructor
  · rintro ⟨b, hb, h⟩
    exact ⟨b, hb, fun J => ⟨J+1, Nat.le_succ J, h _ (Nat.succ_pos J)⟩⟩
  · rintro ⟨b, hb, h⟩
    refine ⟨b, hb, ?_⟩
    intro J _
    obtain ⟨K, hJ, hK⟩ := h J
    exact pass_lower hK hJ

/-- These are the two analytic implications still to implement. They
are distinct from the logic of CH and the soundness of a checker. -/
structure Analysis : Prop where
  approximate : SCBGoal01.SCB → Bounded
  compactRestart : Bounded → SCBGoal01.SCB

/-- A concrete certificate relation must represent strict experimental
success at *each* pair b,K. Existential success at some level is too weak. -/
def ExactChecker (D : Test) : Prop :=
  ∀ b k : ℕ, (∃ c : ℕ, Standard.verifies D b k c) ↔ Pass (b+1) (k+1)

theorem checker_iff {D : Test} (e : ExactChecker D) : Standard.Uniform D ↔ Bounded := by
  constructor
  · rintro ⟨b, h⟩
    refine ⟨b+1, Nat.succ_pos b, ?_⟩
    intro K hk
    cases K with
    | zero => exact (Nat.lt_irrefl 0 hk).elim
    | succ k => exact (e b k).mp (h k)
  · rintro ⟨B, hb, h⟩
    cases B with
    | zero => exact (Nat.lt_irrefl 0 hb).elim
    | succ b => exact ⟨b, fun k => (e b k).mpr (h (k+1) (Nat.succ_pos k))⟩

theorem realizes {D : Test} (e : ExactChecker D)
    (a : Analysis) : Holds Standard.hf D.body ↔ SCBGoal01.SCB :=
  (Standard.budget_iff D).trans
    ((checker_iff e).trans ⟨a.compactRestart, a.approximate⟩)

/-- An actual uniform standard witness, as opposed to a derivability
claim, activates the physical obstruction. -/
theorem obstruction {D : Test} (e : ExactChecker D)
    (a : Analysis) (h : Holds Standard.hf D.body) : ¬ SCBGoal01.NSE_global :=
  SCBGoal01.main ((realizes e a).mp h)

end Native
end SCBConservation
end
