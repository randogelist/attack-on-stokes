import CollatzDeltaOne.StrongestBound.Spine.Arithmetic

/-!
The paper uses one admissible header per recovered label. Each label
has its own set of failures. The same charge bounds all of them.
-/
namespace CollatzDeltaOne.StrongestBound
noncomputable section
open Schedule
open Filter
open scoped Topology
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

def step (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3*n+1

def reachesOne (n : ℕ) : Prop := ∃ k : ℕ, (step^[k]) n = 1

open scoped Classical in
def count (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter reachesOne).card

def HasDensity (δ : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (count n : ℝ) / n) atTop (𝓝 δ)

def byClock (N n : ℕ) : Prop :=
  ∃ k : ℕ, (k : ℝ) ≤ 3 / Real.log (4 / 3) * Real.log (N : ℝ) ∧ (step^[k]) n = 1

def inside (N n : ℕ) : Prop :=
  Odd n ∧ 4 * (2^terminalPower - 1) * N ≤ 9 * 2^terminalPower * n ∧
    9*n < 8*N

open scoped Classical in
def shell (fast : Bool) (N : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun n =>
    inside N n ∧ (if fast then byClock N n else reachesOne n)), 1 / (n : ℝ)

/-- The smoothed averages arise from the route, pool and crossing estimates.
The ticket cap transfers from the normalized weights by ticketRowLower. -/
structure Label where
  weight : ℝ
  weight_nn : 0 ≤ weight
  s : ℝ
  s_pos : 0 < s
  scale : s^33 = kappa.val^165 * inverseCharges.val
  mu : ℝ
  rows : FiveRowData routePrice.val (b₁.val / kappa.val) (b₂.val / kappa.val)
    (b₃.val / kappa.val) (b₄.val / kappa.val) (b₅.val / kappa.val)
  cap : ticket.val * max 0 (1 - mu / s) ≤ rows.m₅
  /-- Sum of indexed terminal reciprocals divided by 2^120. -/
  mass : ℝ
  source : sourcePrice.val * mu^33 * weight ≤ mass

theorem labelLower (a : Label) :
    sourcePrice.val * meanBound.val * a.weight ≤ a.mass := by
  have hk : 0 < kappa.val := Quote.positive kappa (by decide +kernel) (by decide +kernel)
  have ht : 0 < ticket.val := Quote.positive ticket (by decide +kernel) (by decide +kernel)
  have hp : 0 < sourcePrice.val := Quote.positive sourcePrice (by decide +kernel) (by decide +kernel)
  have h : meanBound.val ≤ a.mu^33 := by
    rw [meanBound, Quote.times_val, Quote.times_val, Quote.power_val,
      Quote.power_val, gap_eq]
    exact adaptiveRows a.rows hk ht a.s_pos rho_le rowOK a.cap a.scale
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h hp.le) a.weight_nn).trans a.source

/-- Label count, weight and the physical visit estimate. The visit
inequality is the eventual form of the liminf lower bound. -/
structure Construction where
  labels : Fin 3167591 → Label
  total : ∑ i, (labels i).weight = weightTotal.val
  visit : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    room.val * (∑ i, (labels i).mass) - ε ≤ shell true N

theorem combined (a : Construction) :
    shellLower.val ≤ room.val * (∑ i, (a.labels i).mass) := by
  have hp : 0 < room.val := Quote.positive room (by decide +kernel) (by decide +kernel)
  rw [shellLower, Quote.times_val]
  apply mul_le_mul_of_nonneg_left _ hp.le
  rw [Quote.times_val, Quote.times_val, ← a.total, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => labelLower (a.labels i)

theorem fast_le_ordinary (N : ℕ) : shell true N ≤ shell false N := by
  classical
  unfold shell
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    change n ∈ Finset.Icc 1 N ∧ inside N n ∧ byClock N n at hn
    change n ∈ Finset.Icc 1 N ∧ inside N n ∧ reachesOne n
    obtain ⟨hn, hi, k, _, hk⟩ := hn
    exact ⟨hn, hi, k, hk⟩
  · intro n _ _
    positivity

/-- The arithmetic does not assert either asymptotic law. The ceiling
for the logarithmic shell width is built into this upper estimate. -/
def ShellUpper (fast : Bool) (δ : ℝ) : Prop :=
  ∃ m : ℝ, Tendsto (shell fast) atTop (𝓝 m) ∧
    m ≤ δ * (logCeil.val / (if fast then 4 else 2))

theorem shellTransfer (a : Construction) {fast : Bool} {δ : ℝ}
    (hu : ShellUpper fast δ) :
    shellLower.val ≤ δ * (logCeil.val / (if fast then 4 else 2)) := by
  obtain ⟨m, hm, hu⟩ := hu
  refine le_trans ?_ hu
  by_contra! h
  let ε := (shellLower.val - m) / 2
  have he : 0 < ε := by dsimp [ε]; linarith
  have hnear : ∀ᶠ N : ℕ in atTop, shell fast N < m + ε :=
    hm.eventually (gt_mem_nhds (show m < m + ε by linarith))
  obtain ⟨N, hl, hr⟩ := ((a.visit ε he).and hnear).exists
  have hs : shell true N ≤ shell fast N := by
    cases fast
    · exact fast_le_ordinary N
    · exact le_rfl
  dsimp [ε] at hl hr
  linarith only [h, combined a, hl, hs, hr]

end
end CollatzDeltaOne.StrongestBound
