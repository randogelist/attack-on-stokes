import Tail

/-! Reduction from global scalar coverage to the compact interval in the checker. -/

noncomputable section
namespace Peng.Cert
open Real

/-- The five nonnegative margins of verify.py. The expression uses the
right-hand value at r = 1 for the forward term. -/
def Margins (r : ℝ) : Prop :=
  interp r ≤ m r ∧ interp (r+1) ≤ m (r+1) ∧ 0 ≤ m (1/r) ∧
  interp (1+1/r) ≤ m (1+1/r) ∧
  demand r ≤ Real.sqrt (interp r * (m (r+1) - interp (r+1))) +
    Real.sqrt (m (1/r) * (m (1+1/r) - interp (1+1/r))) / (r * Real.sqrt r) +
    W r / scale r

def CompactMargins : Prop :=
  ∀ r : ℝ, 1 ≤ r → r ≤ 640 → Margins r

lemma restricted_split (box : CompactMargins) (endpt : 2*plateau ≤ m 640) :
    ValidSplit m h := by
  intro r hr
  by_cases small : r ≤ 1
  · rw [h_lower small]
    refine ⟨?_, le_rfl, fun _ => rfl⟩
    have hu : 1 ≤ 1/r := (one_le_div hr).mpr small
    have hlo : 0 ≤ m (1/(1/r)) := by
      rcases le_total (1/r) 640 with hl|hl
      · exact (box _ hu hl).2.2.1
      · exact (box 640 (by norm_num) le_rfl).2.2.1.trans (budget_tail hl).2
    simpa only [one_div, inv_inv] using hlo
  · have eq : h r = interp r := if_neg small
    refine ⟨eq.symm ▸ interp_nn r, ?_, fun hle => False.elim (small hle)⟩
    rcases le_total r 640 with hr'|hr'
    · exact eq.trans_le (box r (le_of_not_ge small) hr').1
    · rw [h_tail hr']
      exact le_trans (by linarith [plateau_pos] : plateau ≤ 2*plateau)
        (endpt.trans (budget_tail hr').1)

lemma compact_coverage {r : ℝ} (hr : 1 ≤ r) (bounds : Margins r) :
    demand r ≤ edge m h r + (Real.sqrt (1/r) / r) * edge m h (1/r) + W r / scale r := by
  have hp : 0 < r := by linarith
  have invpos : 0 < 1/r := by positivity
  have a : h (1+r) = interp (r+1) := by
    rw [add_comm 1 r]
    exact if_neg (by linarith)
  have b : h (1+1/r) = interp (1+1/r) := if_neg (by linarith)
  have c : h (1/r) = m (1/r) := h_lower ((div_le_one hp).mpr hr)
  have d : interp r ≤ h r := by
    unfold h
    split
    · exact bounds.1
    · exact le_rfl
  have hscale : Real.sqrt (1/r) / r = 1/(r * Real.sqrt r) := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    ring
  refine bounds.2.2.2.2.trans ?_
  unfold edge
  rw [a,b,c,hscale,add_comm 1 r,one_div_mul_eq_div]
  exact add_le_add_left (add_le_add_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right d (sub_nonneg.mpr bounds.2.1))) _) _

lemma unbounded_coverage {r : ℝ} (hr : 640 ≤ r) (endpt : 2*plateau ≤ m 640) :
    demand r ≤ edge m h r + (Real.sqrt (1/r) / r) * edge m h (1/r) + W r / scale r := by
  have hp : 0 < r := by linarith
  have hr' : 640 ≤ 1+r := by linarith
  have he : plateau ≤ edge m h r := by
    unfold edge
    rw [h_tail hr, h_tail hr']
    have hv : plateau ≤ m (1+r) - plateau := by linarith [(budget_tail hr').1]
    have hz := plateau_pos.le
    have hu := mul_le_mul_of_nonneg_left hv hz
    rw [← pow_two] at hu
    exact (Real.le_sqrt hz ((sq_nonneg _).trans hu)).mpr hu
  have he1 : 0 ≤ (Real.sqrt (1/r) / r) * edge m h (1/r) :=
    mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hp.le) (Real.sqrt_nonneg _)
  have he2 := div_nonneg (W_nn r) (scale_pos hp).le
  linarith only [demand_tail hr,he,he1,he2]

theorem coverage (box : CompactMargins) (endpt : 2*plateau ≤ m 640) :
    Coverage m h W := by
  intro r hr
  rcases le_total r 640 with hle|hge
  · exact compact_coverage hr (box r hr hle)
  · exact unbounded_coverage hge endpt

end Peng.Cert
