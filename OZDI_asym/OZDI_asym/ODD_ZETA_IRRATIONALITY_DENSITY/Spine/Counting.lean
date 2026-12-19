import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.Spine.Integer
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.Spine.Division
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.Spine.Factors
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.Spine.Log
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

/-! Apply the height bound to the rational sites where the given polynomial vanishes. -/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.OddDensity

open scoped Classical

def vanishes (P : Polynomial ℤ) (j : ℕ) : Prop :=
  P.eval₂ (Int.castRingHom ℝ) (centered j) = 0

/-- All indices are positive, so j = 1 denotes ζ(5) − 1. -/
theorem height_lower (P : Polynomial ℤ) (hp : P ≠ 0) (J : Finset ℕ)
    (hj : ∀ j ∈ J, 1 ≤ j) (hr : ∀ j ∈ J, vanishes P j) :
    (2 : ℝ) ^ (J.card ^ 2 + 4 * J.card) / 2 < height P := by
  obtain ⟨Q, hcoeff, hconst, hroot⟩ := normalize_poly P hp
  refine (product_lower centered J hj (fun j h => centered_factor j (hj j h))).trans_le ?_
  refine roots_bound Q (height P) hcoeff hconst centered J (centered_inj J hj)
    (fun j h => centered_bounds j (hj j h)) ?_
  intro j h
  exact hroot _ (centered_bounds j (hj j h)).1.ne' (hr j h)

def irrCount (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun j => Irrational (centered j))).card

def rationalSites (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun j => ¬ Irrational (centered j))

/-- The number of rational sites missed by the polynomial, with no bound on denominators. -/
def missed (P : Polynomial ℤ) (N : ℕ) : ℕ :=
  ((rationalSites N).filter (fun j => ¬ vanishes P j)).card

def logHeight (P : Polynomial ℤ) : ℝ := Real.log (height P) / Real.log 2

theorem partition_count (N : ℕ) : irrCount N + (rationalSites N).card = N := by
  unfold irrCount rationalSites
  rw [Finset.card_filter_add_card_filter_not, Nat.card_Icc]
  omega

theorem irrCount_le (N : ℕ) : irrCount N ≤ N := by
  have h := partition_count N
  omega

theorem finite_count (P : Polynomial ℤ) (hp : P ≠ 0) (N : ℕ) :
    (N : ℝ) + 2 < (irrCount N : ℝ) + (missed P N : ℝ) + Real.sqrt (logHeight P + 5) := by
  let J := (rationalSites N).filter (vanishes P)
  have hj : ∀ j ∈ J, 1 ≤ j := by
    intro j h
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).1
  have hr : ∀ j ∈ J, vanishes P j := fun _ h => (Finset.mem_filter.mp h).2
  have hc : J.card + missed P N = (rationalSites N).card :=
    Finset.card_filter_add_card_filter_not (s := rationalSites N) (vanishes P)
  have he : irrCount N + (J.card + missed P N) = N := by rw [hc, partition_count]
  have he' : (irrCount N : ℝ) + ((J.card : ℝ) + (missed P N : ℝ)) = N := by
    exact_mod_cast he
  have hh : (J.card : ℝ) + 2 < Real.sqrt (logHeight P + 5) :=
    count_sqrt (height_lower P hp J hj hr)
  linarith only [he', hh]

theorem prefix_bound (P : ℕ → Polynomial ℤ) (hp : ∀ n, P n ≠ 0) (n : ℕ) :
    (n : ℝ) ≤ (irrCount n : ℝ) + (missed (P n) n : ℝ) + Real.sqrt (logHeight (P n) + 5) := by
  linarith only [finite_count (P n) (hp n) n]

end Secondgen.Admission.OZDIAsym.OddDensity

end
