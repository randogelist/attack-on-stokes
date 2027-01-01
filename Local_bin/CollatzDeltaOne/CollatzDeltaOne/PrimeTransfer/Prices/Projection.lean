import CollatzDeltaOne.PrimeTransfer.Prices.Endpoint

/-!
Comparison of the delayed mass recursion with a rounded ledger.
The transport estimates, ledger entries, and the analytic renewal
estimate are inputs. The comparison and numerical conversion are proved
here, uniformly in the initial mass.
-/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Prices
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000

/-- The four initial dates give the sum of the four geometric bounds
for reciprocal dates. -/
def renewalFactor : ℝ :=
  5 * (1/(211308591-4) + 1/(223107532-4) + 1/(237567146-4) + 1/(249848476-4))

def renewalWidth : ℝ := 1/64 + 1/211308591

def renewalSquare (C : ℝ) : ℝ :=
  0.38 * 25000000 * renewalWidth * (1.2 * C + 0.057)

def renewalTail : ℝ :=
  renewalWidth * (0.19 * 112500 + 0.38 * 32 / 211308591)

/-- The renewal loss bound J A(C) for normalized mass C at date 144. -/
def renewal (C : ℝ) : ℝ :=
  renewalFactor * (Real.sqrt (renewalSquare C) + renewalTail)

/-- The two prices are in units of 10⁻¹². The rounded ledger need only
round its next entry downward. The first three delayed bounds use the
same opening family as the initial total. -/
structure Projection where
  M : ℕ → ℝ
  B : ℕ → ℝ
  Y : ℕ → ℝ
  e : ℕ → ℝ
  f : ℕ → ℝ
  gamma : ℝ
  loss : ℝ
  positive : ∀ j, 25 ≤ j → j ≤ 246 → 0 < Y j
  initial : Y 25 ≤ M 25
  opening : ∀ j, 25 ≤ j → j < 28 →
    Y 25 ≤ Y (j-3) ∧ B j - M 25 ≤ Y (j-3) - Y 25
  delay : ∀ j, 28 ≤ j → j < 246 → B j ≤ M (j-3)
  prices : ∀ j, 25 ≤ j → j < 246 → 0 ≤ e j ∧ 0 ≤ f j
  transport : ∀ j, 25 ≤ j → j < 246 →
    M j - (e j * Real.sqrt (B j) + f j) / 10^12 ≤ M (j+1)
  rounded : ∀ j, 25 ≤ j → j < 246 →
    Y (j+1) ≤ Y j - (e j * Real.sqrt (Y (j-3)) + f j) / 10^12
  y144 : Y 144 = 0.054880532082
  y246 : Y 246 = 0.054788659334
  gamma_pos : 0 < gamma
  gamma_upper : gamma ≤ 0.415037499278844
  debit : loss ≤ renewal (M 144)

namespace Projection

def ratio (a : Projection) (j : ℕ) : ℝ := a.M j / a.Y j

private theorem scale_sqrt {c b y : ℝ} (hc : 1 ≤ c) (hb : b ≤ c*y) :
    Real.sqrt b ≤ c * Real.sqrt y := by
  have hc' : 0 ≤ c := zero_le_one.trans hc
  have hs : Real.sqrt c ≤ c :=
    Real.sqrt_le_iff.mpr ⟨hc', by rw [sq]; exact le_mul_of_one_le_left hc' hc⟩
  calc
    _ ≤ Real.sqrt (c*y) := Real.sqrt_le_sqrt hb
    _ = Real.sqrt c * Real.sqrt y := Real.sqrt_mul hc' _
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)

private theorem next_ratio (a : Projection) (j : ℕ)
    (hj : 25 ≤ j) (hu : j < 246) (hc : 1 ≤ a.ratio j)
    (hb : a.B j ≤ a.ratio j * a.Y (j-3)) :
    a.ratio j ≤ a.ratio (j+1) := by
  have hc' : 0 ≤ a.ratio j := zero_le_one.trans hc
  obtain ⟨he,hf⟩ := a.prices j hj hu
  have hp : a.e j * Real.sqrt (a.B j) + a.f j ≤
      a.ratio j * (a.e j * Real.sqrt (a.Y (j-3)) + a.f j) := by
    rw [mul_add, mul_left_comm (a.ratio j) (a.e j)]
    exact add_le_add (mul_le_mul_of_nonneg_left (scale_sqrt hc hb) he)
      (le_mul_of_one_le_left hf hc)
  have hm : a.ratio j * a.Y j = a.M j :=
    div_mul_cancel₀ _ (a.positive j hj hu.le).ne'
  change a.ratio j ≤ a.M (j+1) / a.Y (j+1)
  rw [le_div_iff₀ (a.positive (j+1) (by omega) hu)]
  calc
    _ ≤ a.ratio j * (a.Y j - (a.e j * Real.sqrt (a.Y (j-3)) + a.f j) / 10^12) :=
      mul_le_mul_of_nonneg_left (a.rounded j hj hu) hc'
    _ ≤ a.M j - (a.e j * Real.sqrt (a.B j) + a.f j) / 10^12 := by
      rw [mul_sub, hm, ← mul_div_assoc]
      exact sub_le_sub_left (div_le_div_of_nonneg_right hp (by positivity)) _
    _ ≤ _ := a.transport j hj hu

/-- At each date the ratio dominates 1 and every earlier ratio from
date 25 onward. The induction retains all earlier dates for the delay. -/
theorem control (a : Projection) (j : ℕ) (hj : 25 ≤ j) (hu : j ≤ 246) :
    1 ≤ a.ratio j ∧ ∀ i, 25 ≤ i → i ≤ j → a.ratio i ≤ a.ratio j := by
  induction j, hj using Nat.le_induction with
  | base =>
    constructor
    · rw [ratio, le_div_iff₀ (a.positive 25 le_rfl hu), one_mul]
      exact a.initial
    · intro i hi h
      exact le_of_eq (congrArg a.ratio (le_antisymm h hi))
  | succ j hj ih =>
    obtain ⟨hc,hprev⟩ := ih (by omega)
    have earlier (i : ℕ) (hi : 25 ≤ i) (hij : i ≤ j) :
        a.M i ≤ a.ratio j * a.Y i :=
      (div_le_iff₀ (a.positive i hi (by omega))).mp (hprev i hi hij)
    have hb : a.B j ≤ a.ratio j * a.Y (j-3) := by
      by_cases h : j < 28
      · obtain ⟨hy,hb⟩ := a.opening j hj h
        have hscale := le_mul_of_one_le_left (sub_nonneg.mpr hy) hc
        rw [mul_sub] at hscale
        linarith only [hb,hscale,earlier 25 le_rfl hj]
      · exact (a.delay j (by omega) hu).trans (earlier (j-3) (by omega) (by omega))
    have step := next_ratio a j hj hu hc hb
    refine ⟨hc.trans step, ?_⟩
    intro i hi hij
    by_cases h : i = j+1
    · exact le_of_eq (congrArg a.ratio h)
    · exact (hprev i hi (by omega)).trans step

/-- A rational upper endpoint for the square root gives the stated
debit at date 144, with linear scaling for every larger initial mass. -/
theorem renewal_bound {c : ℝ} (hc : 1 ≤ c) :
    renewal (c * 0.054880532082) ≤ c * 0.000040867093563 := by
  have hc' : 0 ≤ c := zero_le_one.trans hc
  have hrad : renewalSquare (c * 0.054880532082) ≤ c * renewalSquare 0.054880532082 := by
    unfold renewalSquare renewalWidth
    ring_nf
    linarith only [hc]
  have hs : Real.sqrt (renewalSquare 0.054880532082) ≤ 135.042725834 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num [renewalSquare, renewalWidth]⟩
  have hroot := (scale_sqrt hc hrad).trans (mul_le_mul_of_nonneg_left hs hc')
  have ht : 0 ≤ renewalTail := by norm_num [renewalTail, renewalWidth]
  have hn : 0 ≤ renewalFactor := by norm_num [renewalFactor]
  have hnum : renewalFactor * (135.042725834 + renewalTail) ≤ 0.000040867093563 := by
    norm_num [renewalFactor, renewalTail, renewalWidth]
  calc
    _ ≤ renewalFactor * (c * 135.042725834 + c * renewalTail) :=
      mul_le_mul_of_nonneg_left (add_le_add hroot (le_mul_of_one_le_left ht hc)) hn
    _ = c * (renewalFactor * (135.042725834 + renewalTail)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hnum hc'

theorem bound (a : Projection) : 0.13196807048 < a.M 246 / a.gamma - a.loss := by
  have hc := (a.control 144 (by decide) (by decide)).1
  have hc' : 0 < a.ratio 144 := zero_lt_one.trans_le hc
  have hm : a.ratio 144 * 0.054880532082 = a.M 144 := by
    rw [← a.y144]
    exact div_mul_cancel₀ _ (a.positive 144 (by decide) (by decide)).ne'
  have hl : a.loss ≤ a.ratio 144 * 0.000040867093563 := by
    have hr := renewal_bound hc
    rw [hm] at hr
    exact a.debit.trans hr
  have hp : a.ratio 144 * 0.054788659334 ≤ a.M 246 := by
    rw [← a.y246]
    exact (le_div_iff₀ (a.positive 246 (by decide) le_rfl)).mp
      ((a.control 246 (by decide) le_rfl).2 144 (by decide) (by decide))
  have hd : a.ratio 144 * 0.054788659334 / 0.415037499278844 ≤ a.M 246 / a.gamma := by
    apply (div_le_div_iff₀ (by norm_num) a.gamma_pos).mpr
    exact (mul_le_mul_of_nonneg_left a.gamma_upper
      (show 0 ≤ a.ratio 144 * 0.054788659334 by positivity)).trans
      (mul_le_mul_of_nonneg_right hp (by norm_num))
  calc
    _ ≤ a.ratio 144 * 0.13196807048 := le_mul_of_one_le_left (by norm_num) hc
    _ < a.ratio 144 * (0.054788659334 / 0.415037499278844 - 0.000040867093563) :=
      mul_lt_mul_of_pos_left (by norm_num) hc'
    _ ≤ _ := by
      rw [mul_sub, ← mul_div_assoc]
      exact sub_le_sub hd hl

#print axioms bound

end Projection
end CollatzDeltaOne.PrimeTransfer.Prices
end
