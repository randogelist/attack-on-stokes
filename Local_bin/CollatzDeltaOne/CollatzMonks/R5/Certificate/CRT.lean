import CollatzMonks.R5.Certificate.OrbitCertificates
import CollatzMonks.R5.Certificate.RationalGap

/-!
CRT is the witnessed prime asymptotic for the R5 miss fractions.
A given precision uses one cutoff and one shell. The comparison on the
other phases is purely about the prime sum, independent of Collatz.
-/
noncomputable section
namespace CollatzMonks.R5.Certificate
open AnnihilatorPNT Filter Topology
open CollatzDeltaOne.PrimeTransfer
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- BX-38 on actual prime roots. The denominator is X. -/
def rootMean (X : ℕ) (u : ℝ) : ℝ :=
  W .roots (fun _ => u) (X : ℝ) / (X : ℝ)

theorem continuous_rootMean (X : ℕ) : Continuous (rootMean X) := by
  unfold rootMean W stair
  apply Continuous.div_const
  apply continuous_finsetSum
  intro r _
  exact continuous_const.mul (bernoulli_continuous.comp (continuous_const.mul continuous_id))

/-- The analytic test for a single cutoff. It mentions no orbit or shell. -/
def CRTSeparates (k X : ℕ) : Prop :=
  ∀ u : ℝ, 1 / (2 * (k : ℝ)) ≤ u → u ≤ 1/2 → rootMean X u < 1/25

/-- A witness stores neither a small-miss assumption nor a limit.
The lower bound uses exactly the fraction and deadline of CX_0. -/
structure CRTWitness (k X m : ℕ) : Prop where
  cutoff : max 2 k ≤ X
  shell : X ≤ m
  separates : CRTSeparates k X
  hit : (1 : ℝ) / 25 ≤ rootMean X (misses m / 2)

/-- CRT requires prime witnesses at every positive integer precision. -/
def CRT : Prop :=
  ∀ k : ℕ, 0 < k → ∃ X m : ℕ, CRTWitness k X m

theorem CRTWitness.small {k X m : ℕ} (w : CRTWitness k X m) :
    misses m < 1 / (k : ℝ) := by
  by_contra! h
  have hlo : 1 / (2 * (k : ℝ)) ≤ misses m / 2 := by
    rw [mul_comm (2 : ℝ), ← div_div]
    exact div_le_div_of_nonneg_right h (by norm_num)
  have hhi : misses m / 2 ≤ 1/2 := by linarith only [(misses_mem m).2]
  exact (w.separates _ hlo hhi).not_ge w.hit

/-- Extract the original integer test on this very shell. -/
theorem CRTWitness.integer {k X m : ℕ} (w : CRTWitness k X m) (hk : 0 < k) :
    k ≤ m ∧ k * J m (clock m) < 3 * q m :=
  ⟨((le_max_right 2 k).trans w.cutoff).trans w.shell, (scale_iff m k hk).mp w.small⟩

namespace CRT

theorem smallShells (h : CRT) : SmallShells := by
  intro k hk
  obtain ⟨X, m, w⟩ := h k hk
  exact ⟨m, w.integer hk⟩

theorem to_liminf (h : CRT) : liminf misses atTop = 0 :=
  smallShells_iff.mp h.smallShells

theorem close (h : CRT) : CollatzDensity.OrdinaryCollatz ∧ CofinalCertificates :=
  of_integer_shells h.smallShells

theorem certificates (h : CRT) :
    ∀ k : ℕ, 1 ≤ k → ∃ X Q y T, Agreement.certify k X Q y T = true :=
  at_each_precision h.to_liminf

/-- The Collatz-specific lower bound from the single-cutoff PNT.
The same shell serves all prime roots in the sum. -/
def LowerBound : Prop :=
  ∀ L : ℕ, ∃ X ≥ L, ∃ m ≥ X, (1 : ℝ) / 25 ≤ rootMean X (misses m / 2)

/-- Uniformity in the phase is essential for a moving cutoff. -/
def UniformGap : Prop :=
  ∀ k : ℕ, 0 < k → ∀ᶠ X in atTop, CRTSeparates k X

theorem lowerBound (h : CRT) : LowerBound := by
  intro L
  obtain ⟨X, m, w⟩ := h (L+1) (by omega)
  exact ⟨X, (Nat.le_succ L).trans ((le_max_right 2 (L+1)).trans w.cutoff), m, w.shell, w.hit⟩

theorem of_lowerBound (gap : UniformGap) (h : LowerBound) : CRT := by
  intro k hk
  obtain ⟨N, hN⟩ := eventually_atTop.mp (gap k hk)
  obtain ⟨X, hX, m, hm, hit⟩ := h (max N (max 2 k))
  obtain ⟨hNX, hkX⟩ := max_le_iff.mp hX
  exact ⟨X, m, ⟨hkX, hm, hN X hNX, hit⟩⟩

theorem iff_lowerBound (gap : UniformGap) : CRT ↔ LowerBound :=
  ⟨lowerBound, of_lowerBound gap⟩

/-- Only cofinal zero-phase mass is needed in this direction.
First choose X and only then use continuity to select a shell. -/
def ZeroMass : Prop :=
  ∀ L : ℕ, ∃ X ≥ L, (1 : ℝ) / 25 < rootMean X 0

theorem lowerBound_of_liminf (hz : ZeroMass) (h : liminf misses atTop = 0) :
    LowerBound := by
  intro L
  obtain ⟨X, hX, h0⟩ := hz L
  have hnear := (tendsto_order.mp ((continuous_rootMean X).tendsto 0)).1 _ h0
  obtain ⟨δ, hδ, hδX⟩ := Metric.eventually_nhds_iff.mp hnear
  obtain ⟨m, hm, hsmall⟩ := liminf_iff.mp h δ hδ X
  have hdist : dist (misses m / 2) 0 < δ := by
    have hnn := (misses_mem m).1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith : 0 ≤ misses m / 2)]
    linarith
  exact ⟨X, hX, m, hm, (hδX hdist).le⟩

theorem iff_liminf (gap : UniformGap) (hz : ZeroMass) :
    CRT ↔ liminf misses atTop = 0 :=
  ⟨to_liminf, fun h => of_lowerBound gap (lowerBound_of_liminf hz h)⟩

theorem of_CX_0 (gap : UniformGap) (hz : ZeroMass) (h : CX_0) : CRT :=
  (iff_liminf gap hz).mpr (liminf_of_CX_0 h)

end CRT
end CollatzMonks.R5.Certificate
end
