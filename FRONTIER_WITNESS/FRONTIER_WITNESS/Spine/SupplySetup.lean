import FRONTIER_WITNESS.Spine.Basic
import PrimeRootSieveReduction
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Finset.SDiff
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Floor.Semiring

/-! The two analytic interfaces use only ordinary progressions of primes.
Neither includes a root test, a least factor test, or a Fourier matrix. -/

noncomputable section
open Filter Finset PrimeSeedAdmissibility
open scoped BigOperators Classical

namespace FrontierWitness

def CellSupply : Prop :=
  ∀ (M : ℕ), 0 < M → 4 ∣ M → ∀ A B : ℝ, 0 ≤ A → 0 < B →
    ∀ᶠ X : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → ((M^k : ℕ) : ℝ) ≤ (Real.log X)^A →
      ∀ t : ℝ, 0 ≤ t → t + 1 / (Real.log X)^B ≤ 1 →
        ∃ r : ℕ, good (M^k) r ∧ t < coord X r ∧ coord X r ≤ t + 1 / (Real.log X)^B

namespace Cell

/-- A physical interval of length H fits inside every prescribed log cell. -/
def width (X B : ℝ) : ℝ := X * (1 / (Real.log X)^B * Real.log 2)

/-- One of three disjoint accounting allowances. Overlap between exclusions is harmless. -/
def budget (X B : ℝ) (q : ℕ) : ℝ :=
  width X B / (8 * (q : ℝ) * Real.log (2 * X))

def primesTo (q : ℕ) (u : ℝ) : Finset ℕ :=
  (Icc 3 ⌊u⌋₊).filter (fun r => r.Prime ∧ r ≡ 1 [MOD q])

def theta (q : ℕ) (u : ℝ) : ℝ :=
  ∑ r ∈ primesTo q u, Real.log (r : ℝ)

def band (q : ℕ) (y z : ℝ) : Finset ℕ := primesTo q z \ primesTo q y

def nextPair (S : Finset ℕ) (a : ℕ) : Finset ℕ :=
  S.filter (fun r => (a * r + 1).Prime)

/-- For r in the dyadic interval, the two primes are s and q*m*s+1 = r.
The predecessor need not be a selected predecessor. -/
def prevPair (S : Finset ℕ) (q m : ℕ) : Finset ℕ :=
  S.filter (fun r => ∃ s : ℕ, s.Prime ∧ q * m * s + 1 = r)

def forwardLimit (X : ℝ) : ℕ := ⌊Real.sqrt (Real.log (2 * X))⌋₊

def backwardLimit (X : ℝ) (q : ℕ) (N : ℝ) : ℕ := ⌊2 * X / ((q : ℝ) * N)⌋₊

/-- Per-multiplier bounds on prime pairs only. G grows like sqrt(log X).
When N = budget X B q, K has size O((log X)^(B+1)). -/
def PairBounds (S : Finset ℕ) (X : ℝ) (q : ℕ) (N : ℝ) : Prop :=
  let G := forwardLimit X
  let K := backwardLimit X q N
  (∀ a ∈ Icc 1 G, ((nextPair S a).card : ℝ) ≤ N / ((G : ℝ) + 1)) ∧
  (∀ m ∈ Icc 1 K, ((prevPair S q m).card : ℝ) ≤
    N / (1 + Real.log (K : ℝ)) * (m : ℝ)⁻¹)

theorem mem_primesTo {r q : ℕ} {u : ℝ} (hu : 0 ≤ u) :
    r ∈ primesTo q u ↔ 3 ≤ r ∧ (r : ℝ) ≤ u ∧ r.Prime ∧ r ≡ 1 [MOD q] := by
  simp only [primesTo, mem_filter, mem_Icc, Nat.le_floor_iff hu, and_assoc]

theorem mem_band {r q : ℕ} {y z : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z) :
    r ∈ band q y z ↔
      3 ≤ r ∧ y < (r : ℝ) ∧ (r : ℝ) ≤ z ∧ r.Prime ∧ r ≡ 1 [MOD q] := by
  rw [band, Finset.mem_sdiff, mem_primesTo (hy.trans hyz), mem_primesTo hy]
  constructor
  · rintro ⟨⟨h3, hrz, hp, hm⟩, hn⟩
    exact ⟨h3, lt_of_not_ge (fun h => hn ⟨h3, h, hp, hm⟩), hrz, hp, hm⟩
  · rintro ⟨h3, hyr, hrz, hp, hm⟩
    exact ⟨⟨h3, hrz, hp, hm⟩, fun h => (not_le_of_gt hyr) h.2.1⟩

theorem width_pos {X : ℝ} (h : 1 < X) (B : ℝ) : 0 < width X B := by
  have hx : 0 < X := by linarith
  have hL := Real.log_pos h
  have h2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  unfold width
  positivity

theorem budget_pos {X : ℝ} (h : 1 < X) {q : ℕ} (hq : 0 < q) (B : ℝ) :
    0 < budget X B q := by
  have hw := width_pos h B
  have hl := Real.log_pos (show 1 < 2 * X by linarith)
  unfold budget
  positivity

/-- Convert two endpoint theta estimates into a lower bound for the
number of available primes. The factor 8 leaves room for three charges. -/
theorem band_lower {X B y : ℝ} {q : ℕ} (hx : 1 < X) (hq : 0 < q)
    (hy : X ≤ y) (hz : y + width X B ≤ 2 * X)
    (hs : ∀ u : ℝ, X ≤ u → u ≤ 2 * X →
      |(q.totient : ℝ) * theta q u - u| ≤ width X B / 4) :
    3 * budget X B q < ((band q y (y + width X B)).card : ℝ) := by
  let z := y + width X B
  have hw := width_pos hx B
  have hy0 : 0 ≤ y := by linarith
  have hyz : y ≤ z := le_add_of_nonneg_right hw.le
  have h1 := (abs_le.mp (hs y hy (hyz.trans hz))).2
  have h2 := (abs_le.mp (hs z (hy.trans hyz) hz)).1
  have hsub : primesTo q y ⊆ primesTo q z := by
    intro r hr
    obtain ⟨ha, hb, hc, hd⟩ := (mem_primesTo hy0).mp hr
    exact (mem_primesTo (hy0.trans hyz)).mpr ⟨ha, hb.trans hyz, hc, hd⟩
  let S := band q y z
  have hsum : (∑ r ∈ S, Real.log (r : ℝ)) + theta q y = theta q z := by
    exact Finset.sum_sdiff (f := fun r : ℕ => Real.log (r : ℝ)) hsub
  have hlower : width X B / 2 ≤ (q.totient : ℝ) * ∑ r ∈ S, Real.log (r : ℝ) := by
    rw [← hsum, mul_add] at h2
    have hz' : z = y + width X B := rfl
    linarith only [h1, h2, hz']
  have hl := Real.log_pos (show 1 < 2 * X by linarith)
  have hupper : (∑ r ∈ S, Real.log (r : ℝ)) ≤ (S.card : ℝ) * Real.log (2 * X) := by
    calc
      _ ≤ ∑ _r ∈ S, Real.log (2 * X) := by
        apply Finset.sum_le_sum
        intro r hr
        obtain ⟨_, hyr, hrz, _, _⟩ := (mem_band hy0 hyz).mp hr
        exact Real.log_le_log (hy0.trans_lt hyr) (hrz.trans hz)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hbound : width X B / 2 ≤ q * ((S.card : ℝ) * Real.log (2 * X)) :=
    hlower.trans ((mul_le_mul_of_nonneg_left hupper (Nat.cast_nonneg q.totient)).trans
      (mul_le_mul_of_nonneg_right
        (show (q.totient : ℝ) ≤ q by exact_mod_cast Nat.totient_le q)
        (mul_nonneg (Nat.cast_nonneg _) hl.le)))
  change 3 * (width X B / (8 * (q : ℝ) * Real.log (2 * X))) < (S.card : ℝ)
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  calc
    _ < 8 * (width X B / 2) := by linarith only [hw]
    _ ≤ 8 * ((q : ℝ) * ((S.card : ℝ) * Real.log (2 * X))) :=
      mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ = _ := by ring

end Cell

/-- A dyadic specialization of Siegel–Walfisz for theta, with a fixed
power saving chosen before X. No primality statement about F is present. -/
def CellSiegelWalfisz : Prop :=
  ∀ (M : ℕ), 0 < M → 4 ∣ M → ∀ A B : ℝ, 0 ≤ A → 0 < B →
    ∀ᶠ X : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → ((M^k : ℕ) : ℝ) ≤ (Real.log X)^A →
      ∀ u : ℝ, X ≤ u → u ≤ 2 * X →
        |((M^k).totient : ℝ) * Cell.theta (M^k) u - u| ≤ Cell.width X B / 4

/-- Upper bounds for two affine prime forms in intervals translated away
from the origin. No least-factor or order conditions are used here. -/
def CellPairSieve : Prop :=
  ∀ (M : ℕ), 0 < M → 4 ∣ M → ∀ A B : ℝ, 0 ≤ A → 0 < B →
    ∀ᶠ X : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → ((M^k : ℕ) : ℝ) ≤ (Real.log X)^A →
      ∀ y : ℝ, X ≤ y → y + Cell.width X B ≤ 2 * X →
        Cell.PairBounds (Cell.band (M^k) y (y + Cell.width X B)) X
          (M^k) (Cell.budget X B (M^k))

end FrontierWitness
end
