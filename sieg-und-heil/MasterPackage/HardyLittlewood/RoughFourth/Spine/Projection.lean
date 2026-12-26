import MasterPackage.HardyLittlewood.RoughFourth.Spine.Disjoint
import MasterPackage.HardyLittlewood.RoughFourth.Spine.Inputs

/-!
# Centering at the observed total

For any 0 < c < 1 an exact identity removes the scale of the benchmarks.
The surviving signed combination contains no pure prime-pair row.
-/
set_option autoImplicit false
noncomputable section
open Filter
namespace MasterPackage.HardyLittlewood.RoughFourth

/-- Totalize the proportion outside the eventual positivity range. -/
def share (S : ℝ) (j X : ℕ) : ℝ :=
  if 0 < benchA S j X ∧ 0 < benchB S j X then
    benchA S j X / (benchA S j X + benchB S j X)
  else 1/2

theorem share_range (S : ℝ) (j X : ℕ) :
    0 < share S j X ∧ share S j X < 1 := by
  unfold share
  split
  · rename_i h
    have hp := add_pos h.1 h.2
    exact ⟨div_pos h.1 hp, (div_lt_iff₀ hp).mpr (by linarith only [h.2])⟩
  · norm_num

def keptTotal (h j X : ℕ) : ℝ := mean2 X (A0 h j X) + mean2 X (B0 h j X)

def contrast (h j X : ℕ) (c : ℝ) : ℝ :=
  mean2 X (A0 h j X) - c * keptTotal h j X

def projectedRow (h j X : ℕ) (S c : ℝ) : ℝ :=
  corr h X (RU j X) (RU j X) - corr h X primeInd (RU j X) -
    corr h X (RU j X) primeInd + S - c * mean2 X (total h j X)

/-- The only two estimates for the observed-total criterion. -/
def ProjectedInputs (h : ℕ) (S : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
    |projectedRow h j X S (share S j X)| ≤ C / (j:ℝ) ∧ lost h j X ≤ C / (j:ℝ)

def adjusted (h j X : ℕ) (c : ℝ) : ℝ :=
  separateMoment h j X c (1-c) - c * (1-c) * (keptTotal h j X)^2

/-- One upper estimate on a cofinal set of accuracies. -/
def AdjustedUpper (h : ℕ) (S : ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧
    ∀ᶠ X : ℕ in atTop, adjusted h j X (share S j X) ≤ (D / (j:ℝ))^2

theorem adjusted_identity (h j X : ℕ) (c : ℝ) :
    adjusted h j X c + collisionMass h j X c (1-c) = (contrast h j X c)^2 := by
  unfold adjusted contrast keptTotal
  have he := separate_partition h j X c (1-c)
  rw [doubleEnergy_eq, energy, show c + (1-c) = 1 by ring, div_one] at he
  have swap : ∀ x y z : ℝ, x - y + z = x + z - y := by
    intro x y z
    ring
  rw [swap, he]
  ring

theorem projection_identity (h j X : ℕ) (S c : ℝ) :
    contrast h j X c - (countMean h X - S) =
      projectedRow h j X S c + c * lost h j X -
        (mean2 X (Araw h j X) - mean2 X (A0 h j X)) := by
  unfold contrast keptTotal lost projectedRow
  rw [Araw_mean]
  ring

theorem projection_error {h j X : ℕ} {S c δ : ℝ} (hj : 1 ≤ j) (hX : 4 ≤ X)
    (hh : h ≤ X) (hc : 0 < c ∧ c < 1)
    (hr : |projectedRow h j X S c| ≤ δ) (hl : lost h j X ≤ δ) :
    |contrast h j X c - (countMean h X - S)| ≤ 2 * δ := by
  have ha := loss_parts hj hX hh
  have hsum : (mean2 X (Araw h j X) - mean2 X (A0 h j X)) +
      (mean2 X (Braw h j X) - mean2 X (B0 h j X)) = lost h j X := by
    rw [Braw_mean, lost]
    ring
  have h0 : 0 ≤ lost h j X := by
    rw [← hsum]
    exact add_nonneg ha.1 ha.2
  have h1 := mul_nonneg hc.1.le h0
  have h2 := mul_le_mul_of_nonneg_right hc.2.le h0
  obtain ⟨hn, hp⟩ := abs_le.mp hr
  rw [projection_identity, abs_le]
  constructor <;> linarith only [hn, hp, hl, hsum, ha.1, ha.2, h1, h2]

theorem RowBounds.projected {h j X : ℕ} {S M δ : ℝ} (r : RowBounds h j X S M δ) :
    |projectedRow h j X S (share S j X)| ≤ 4 * δ := by
  let c := share S j X
  have hc : 0 < c ∧ c < 1 := share_range S j X
  have hca : c * (benchA S j X + benchB S j X) = benchA S j X := by
    unfold c share
    rw [if_pos (And.intro r.a_pos r.b_pos), div_mul_cancel₀ _ (add_pos r.a_pos r.b_pos).ne']
  have ht := r.kk
  rw [← bench_total] at ht
  have hcT : |c * (mean2 X (total h j X) - (benchA S j X + benchB S j X))| ≤ δ := by
    rw [abs_mul, abs_of_pos hc.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc.2.le).trans ht
  have he : projectedRow h j X S c =
      (mean2 X (Araw h j X) - (benchA S j X + (countMean h X - S))) -
      c * (mean2 X (total h j X) - (benchA S j X + benchB S j X)) := by
    unfold projectedRow
    rw [Araw_mean, mul_sub c, hca]
    ring
  change |projectedRow h j X S c| ≤ 4 * δ
  rw [he]
  obtain ⟨hl, hu⟩ := abs_le.mp r.raw.1
  obtain ⟨hl', hu'⟩ := abs_le.mp hcT
  rw [abs_le]
  constructor <;> linarith only [hl, hu, hl', hu']

/-- The upper constant M may now depend on both indices. -/
theorem projected_of_local_rows {h : ℕ} {S C : ℝ} (hC : 0 < C)
    (H : ∀ᶠ j : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
      ∃ M : ℝ, RowBounds h j X S M (C / (j:ℝ))) : ProjectedInputs h S := by
  refine ⟨4*C, by positivity, ?_⟩
  filter_upwards [H] with j hj
  filter_upwards [hj] with X hx
  obtain ⟨M, r⟩ := hx
  rw [mul_div_assoc]
  have hδ : 0 ≤ C / (j:ℝ) := by positivity
  exact ⟨r.projected, r.cut.trans (by linarith only [hδ])⟩

theorem AnalyticInputs.projected {h : ℕ} {S : ℝ} (H : AnalyticInputs h S) :
    ProjectedInputs h S := by
  obtain ⟨M, C, _, hc, hr⟩ := H
  exact projected_of_local_rows hc
    (hr.mono fun _ hj => hj.mono fun _ hx => ⟨M, hx⟩)

/-- The single model bound disappears in the adjusted test. -/
theorem projected_of_sieve {h : ℕ} (hh : 0 < h) (he : 2 ∣ h)
    (P : ∀ᶠ X : ℕ in atTop, PrimeWindows X)
    (H : SieveEstimates h (pairSeries h)) : ProjectedInputs h (pairSeries h) := by
  obtain ⟨C, hc, hr⟩ := H
  have hs := pairSeries_pos hh he
  apply projected_of_local_rows (C := 2*C) (by positivity)
  filter_upwards [hr, eventually_ge_atTop (6 : ℕ)] with j rows hj
  have hj₁ : 1 ≤ j := by omega
  have hj₀ : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  filter_upwards [rows, P, eventually_ge_atTop (4 : ℕ), eventually_ge_atTop h,
    sqLoss_small h j hj₁ (div_pos hc hj₀)] with X r p hX hhX hsq
  rw [mul_div_assoc]
  exact ⟨_, r.toRows hs hj hX hhX p (le_refl (modelTotal j X)) hsq⟩

end MasterPackage.HardyLittlewood.RoughFourth
