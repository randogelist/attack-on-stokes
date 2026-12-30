import CollatzDeltaOne.ShortCut.Stopping
import CollatzDeltaOne.ShortCut.Bounds

/-!
A finite approximation to the rank-j barrier mass. The tail bits are
independent digits of an integer in [0,2^(8192*j)). After the last odd
inverse bit they need not be legal. Only their pair counts enter.
-/
namespace CollatzDeltaOne.ShortCut
open Filter Finset CollatzAP
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

def rank : ℕ := 2^38
def slots : ℕ := 2^28
def cutDepth : ℕ := 2 * (slots * L)
def modulus : ℕ := 3^rank

def sites (t y : ℕ) : Finset ℕ :=
  (Icc 1 (y * 2 ^ t)).filter fun n => orbit t n = y

def bits (u r : ℕ) : ℕ :=
  ∑ k ∈ range r, u / 2^k % 2

def prefixOdds (n t u r : ℕ) : ℕ :=
  Inverse.odds (min r t) (orbit (t-r) n) + bits u (r-t)

def pass (j n t u : ℕ) : Prop :=
  ∀ i ∈ Icc 1 (4096*j), 20 * prefixOdds n t u (2*i) ≤ 21*i

open scoped Classical in
def accepted (j n t : ℕ) : Finset ℕ :=
  (range (2^(8192*j))).filter (pass j n t)

def fraction (j n t : ℕ) : ℝ :=
  ((accepted j n t).card : ℝ) / ((2 : ℝ)^(8192*j))

def contribution (j t n : ℕ) : ℝ :=
  if Inverse.odds t n = j ∧ n % 2 = 1 ∧ 0 < t then
    Inverse.factor t n * fraction j n t
  else 0

def arrivals (y j t : ℕ) : ℝ :=
  ∑ n ∈ sites t y, contribution j t n

def score (j y : ℕ) : ℝ :=
  ∑ t ∈ range (8*j+1), arrivals y j t

private theorem frac_le (j n t : ℕ) : fraction j n t ≤ 1 := by
  have hc : (accepted j n t).card ≤ 2^(8192*j) := by
    classical
    unfold accepted
    exact (card_filter_le _ _).trans (card_range _).le
  unfold fraction
  rw [div_le_iff₀ (by positivity : 0 < (2:ℝ)^(8192*j)), one_mul]
  exact_mod_cast hc

theorem arrivals_nonneg (y j t : ℕ) : 0 ≤ arrivals y j t := by
  apply sum_nonneg
  intro n _
  unfold contribution
  split
  · exact mul_nonneg (Inverse.factor_nonneg _ _) (by unfold fraction; positivity)
  · exact le_rfl

private theorem charge (n t K : ℕ) :
    (∑ j ∈ range (K+1), contribution j t n) ≤ Inverse.factor t n := by
  have hz (j : ℕ) (hj : j ≠ Inverse.odds t n) : contribution j t n = 0 := by
    unfold contribution
    exact if_neg (fun p => hj p.1.symm)
  by_cases hm : Inverse.odds t n ∈ range (K+1)
  · rw [sum_eq_single_of_mem _ hm (fun j _ hj => hz j hj)]
    unfold contribution
    split
    · exact mul_le_of_le_one_right (Inverse.factor_nonneg _ _) (frac_le _ _ _)
    · exact Inverse.factor_nonneg _ _
  · rw [sum_eq_zero (fun j hj => hz j (by
        intro he
        exact hm (he ▸ hj)))]
    exact Inverse.factor_nonneg _ _

theorem arrivals_le (y K t : ℕ) :
    (∑ j ∈ range (K+1), arrivals y j t) ≤ Inverse.atNode t y := by
  unfold arrivals
  rw [sum_comm]
  change (∑ n ∈ sites t y, ∑ j ∈ range (K+1), contribution j t n) ≤
    ∑ n ∈ sites t y, Inverse.factor t n
  exact sum_le_sum fun n _ => charge n t K

theorem continuation {y : ℕ} (h : ∀ᶠ j : ℕ in atTop, 1/25 ≤ score j y) :
    ∃ᶠ t : ℕ in atTop, (1:ℝ)/1000 ≤ Inverse.atNode t y :=
  stopping y (arrivals y) (arrivals_nonneg y) (arrivals_le y) h

/-- The nested explicit right side of the three one-sided comparisons.
All arithmetic scores in the test are finite. -/
def high (v : ℝ) : ℝ := v + Reserve.coarse (x - 22/50) + 1/10^30
def middle (v : ℝ) : ℝ := v + Reserve.fine (x - 11/50) * Real.sqrt (high v) + 1/10^30
def envelope (v : ℝ) : ℝ := v + Reserve.fine x * Real.sqrt (middle v) + 1/10^30

def ComparisonAt (y : ℕ) : Prop :=
  ∀ᶠ j : ℕ in atTop, score rank y - 1/1000 ≤ envelope (score j y + 1/1000)

theorem score_transfer {y : ℕ} (hg : 131/1000 ≤ score rank y)
    (hc : ComparisonAt y) : ∀ᶠ j : ℕ in atTop, 1/25 ≤ score j y := by
  filter_upwards [hc] with j hj
  let v : ℝ := score j y + 1/1000
  have h₁ : 13/100 ≤ score rank y - 1/1000 := by linarith only [hg]
  have h₂ : score rank y - 1/1000 - v ≤
      Reserve.fine x * Real.sqrt (middle v) + 1/10^30 := by
    change score rank y - 1/1000 ≤ envelope v at hj
    unfold envelope at hj
    linarith only [hj]
  have h₃ : middle v - v ≤ Reserve.fine (x - 11/50) * Real.sqrt (high v) + 1/10^30 := by
    unfold middle
    linarith
  have h₄ : high v - v ≤ Reserve.coarse (x - 22/50) + 1/10^30 := by
    unfold high
    linarith
  have h := good_rank h₁ h₂ h₃ h₄
  unfold v at h
  linarith only [h]

end
end CollatzDeltaOne.ShortCut
