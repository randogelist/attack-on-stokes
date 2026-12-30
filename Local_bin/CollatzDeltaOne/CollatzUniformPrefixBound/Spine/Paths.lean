import CollatzUniformPrefixBound.Spine.Pair
import CollatzUniformPrefixBound.Spine.Walk

/-!
Expose one reversed pair at a time. Its phase depends only on the
previous pairs, so a charge for a small character norm can be decided
before the next pair is revealed.
-/
noncomputable section
namespace CollatzUniformPrefixBound
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def phaseAt (h : ℕ) (z : Res h) (t j : ℕ) {N : ℕ} (w : Word N) (k : ℕ) : Res h :=
  z * 3^(j + ones w (2*k)) * 2^(t-(2*k+2))

def damp {h : ℕ} (b : Res h) (c : ℕ) : ℝ :=
  if c = 1 then ‖(1 : ℂ) + ZMod.stdAddChar b‖ / 2 else 1

def prodDamp (h : ℕ) (z : Res h) (t j : ℕ) {n : ℕ} (w : Word (2*n)) : ℝ :=
  ∏ k ∈ range n, damp (phaseAt h z t j w k) (pc w k)

theorem damp_nonneg {h : ℕ} (b : Res h) (c : ℕ) : 0 ≤ damp b c := by
  unfold damp
  split <;> positivity

theorem damp_le_one {h : ℕ} (b : Res h) (c : ℕ) : damp b c ≤ 1 := by
  have hn := norm_add_le (1 : ℂ) (ZMod.stdAddChar b)
  rw [norm_one, ZMod.stdAddChar_apply, Circle.norm_coe] at hn
  unfold damp
  split
  · rw [ZMod.stdAddChar_apply]
    linarith only [hn]
  · exact le_rfl

theorem prodDamp_nonneg (h : ℕ) (z : Res h) (t j : ℕ) {n : ℕ} (w : Word (2*n)) :
    0 ≤ prodDamp h z t j w := by
  unfold prodDamp
  exact prod_nonneg (fun k _ => damp_nonneg (phaseAt h z t j w k) (pc w k))

theorem prodDamp_le_one (h : ℕ) (z : Res h) (t j : ℕ) {n : ℕ} (w : Word (2*n)) :
    prodDamp h z t j w ≤ 1 := by
  unfold prodDamp
  exact prod_le_one (fun k _ => damp_nonneg (phaseAt h z t j w k) (pc w k))
    (fun k _ => damp_le_one (phaseAt h z t j w k) (pc w k))

theorem phaseAt_zero (h : ℕ) (z : Res h) (t j : ℕ) {N : ℕ} (w : Word N) :
    phaseAt h z t j w 0 = z * 3^j * 2^(t-2) := by
  simp [phaseAt]

theorem phaseAt_succ (h : ℕ) (z : Res h) (t j : ℕ) {N : ℕ}
    (a b : Bool) (w : Word N) (k : ℕ) :
    phaseAt h z t j (pairCons a b w) (k+1) =
      phaseAt h z (t-2) (j+(a.toNat+b.toNat)) w k := by
  unfold phaseAt
  rw [Nat.mul_succ, ones_pairCons,
    show t-(2*k+2+2) = t-2-(2*k+2) by omega,
    Nat.add_assoc j (a.toNat+b.toNat) (ones w (2*k))]

/-- One general weighted path sum handles the original and the charged products. -/
private def pathSum {h : ℕ} (z : Res h) (t j n : ℕ)
    (A : Res h → ℕ → ℝ) (F : ℕ → ℝ) : ℝ :=
  ∑ w : Word (2*n), (∏ k ∈ range n, A (phaseAt h z t j w k) (pc w k)) * F (wt w)

private theorem pathSum_zero {h : ℕ} (z : Res h) (t j : ℕ)
    (A : Res h → ℕ → ℝ) (F : ℕ → ℝ) :
    pathSum z t j 0 A F = F 0 := by
  simp [pathSum, wt, Word, Fintype.card_fun]

private theorem pathSum_step {h : ℕ} (z : Res h) (t j n : ℕ)
    (A : Res h → ℕ → ℝ) (F : ℕ → ℝ) :
    let b := z * 3^j * 2^(t-2)
    pathSum z t j (n+1) A F =
      A b 0 * pathSum z (t-2) j n A F +
      2 * A b 1 * pathSum z (t-2) (j+1) n A (fun r => F (1+r)) +
      A b 2 * pathSum z (t-2) (j+2) n A (fun r => F (2+r)) := by
  dsimp only
  unfold pathSum
  -- Match the dependent word length in sum_pairs and give its summand explicitly.
  rw [Nat.mul_succ 2 n]
  refine (sum_pairs (2*n) (fun w : Word (2*n+2) =>
    (∏ k ∈ range (n+1), A (phaseAt h z t j w k) (pc w k)) * F (wt w))).trans ?_
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro w _
  simp only [prod_range_succ', phaseAt_zero, pc_head, phaseAt_succ, pc_tail, wt_pairCons,
    Bool.toNat_false, Bool.toNat_true, Nat.zero_add, Nat.add_zero, show (1:ℕ)+1=2 by rfl]
  ring

private theorem coeff_no_guards (h : ℕ) (z : Res h) (t i j : ℕ) :
    let b := z * 3^j * 2^t
    coeff h z (t+2) i j * 4 ≤
      coeff h z t i j +
      2 * damp b 1 * coeff h z t (i-1) (j+1) +
      coeff h z t (i-2) (j+2) := by
  dsimp only
  have hc := coeff_pair h z t i j
  dsimp only at hc
  refine ((le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mp hc).trans ?_
  refine add_le_add (add_le_add le_rfl ?_) ?_
  · rw [damp, if_pos rfl]
    split
    · exact le_of_eq (by ring)
    · exact mul_nonneg (by positivity) (coeff_nonneg _ _ _ _ _)
  · split
    · exact le_rfl
    · exact coeff_nonneg _ _ _ _ _

private theorem coeff_pathSum (h : ℕ) (z : Res h) (t i j n : ℕ) :
    coeff h z (t+2*n) i j * 4^n ≤
      pathSum z (t+2*n) j n damp (fun s => coeff h z t (i-s) (j+s)) := by
  induction n generalizing i j with
  | zero => simp [pathSum_zero]
  | succ n ih =>
    let b := z * 3^j * 2^(t+2*n)
    have h₀ := ih i j
    have h₁ := mul_le_mul_of_nonneg_left (ih (i-1) (j+1))
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (damp_nonneg b 1))
    have h₂ := ih (i-2) (j+2)
    have hs := mul_le_mul_of_nonneg_right (coeff_no_guards h z (t+2*n) i j)
      (by positivity : (0 : ℝ) ≤ 4^n)
    rw [show t + 2*(n+1) = t+2*n+2 by omega, pow_succ' (4:ℝ), ← mul_assoc,
      pathSum_step, Nat.add_sub_cancel]
    have hd₀ (x : Res h) : damp x 0 = 1 := by simp [damp]
    have hd₂ (x : Res h) : damp x 2 = 1 := by simp [damp]
    simp only [hd₀, hd₂, one_mul]
    refine hs.trans ?_
    have he := add_le_add (add_le_add h₀ h₁) h₂
    simpa only [add_mul, mul_assoc, Nat.sub_sub, Nat.add_assoc, b] using he

/-- All pairs are ordered from the terminal end. Invalid negative
weight branches are harmless because every summand is nonnegative. -/
theorem coeff_paths (h : ℕ) (z : Res h) (t i j n : ℕ) :
    coeff h z (t+2*n) i j * 4^n ≤
      ∑ w : Word (2*n), prodDamp h z (t+2*n) j w *
        coeff h z t (i - wt w) (j + wt w) :=
  coeff_pathSum h z t i j n

/-- Count the indices where the two mixed pairs jointly contract. -/
def lowCount (h : ℕ) (z : Res h) (t j : ℕ) (ρ : ℝ) {n : ℕ}
    (w : Word (2*n)) : ℕ :=
  ((range n).filter fun k =>
    ‖(1 : ℂ) + ZMod.stdAddChar (phaseAt h z t j w k)‖ ≤ 2 * ρ).card

private def charge {h : ℕ} (ρ : ℝ) (b : Res h) (c : ℕ) : ℝ :=
  damp b c * (if ‖(1 : ℂ) + ZMod.stdAddChar b‖ ≤ 2 * ρ
    then ((1 + ρ) / 2)⁻¹ else 1)

private theorem charge_nonneg {h : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (b : Res h) (c : ℕ) :
    0 ≤ charge ρ b c := by
  unfold charge
  refine mul_nonneg (damp_nonneg _ _) ?_
  split <;> positivity

private theorem charge_mean {h : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (b : Res h) :
    charge ρ b 0 + 2 * charge ρ b 1 + charge ρ b 2 ≤ 4 := by
  have h₀ : damp b 0 = 1 := by simp [damp]
  have h₁ : damp b 1 = ‖(1 : ℂ) + ZMod.stdAddChar b‖ / 2 := by simp [damp]
  have h₂ : damp b 2 = 1 := by simp [damp]
  unfold charge
  by_cases hb : ‖(1 : ℂ) + ZMod.stdAddChar b‖ ≤ 2 * ρ
  · simp only [if_pos hb, h₀, h₁, h₂]
    have hp : 0 < (1 + ρ) / 2 := by positivity
    calc
      _ = (2 + ‖(1 : ℂ) + ZMod.stdAddChar b‖) * ((1+ρ)/2)⁻¹ := by ring
      _ = (2 + ‖(1 : ℂ) + ZMod.stdAddChar b‖) / ((1+ρ)/2) := (div_eq_mul_inv _ _).symm
      _ ≤ 4 := (div_le_iff₀ hp).mpr (by linarith only [hb])
  · simp only [if_neg hb, mul_one]
    linarith only [damp_le_one b 0, damp_le_one b 1, damp_le_one b 2]

private theorem charge_total (h : ℕ) (z : Res h) (t j n : ℕ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    pathSum z t j n (charge ρ) (fun _ => 1) ≤ 4^n := by
  induction n generalizing t j with
  | zero => simp [pathSum_zero]
  | succ n ih =>
    let b := z * 3^j * 2^(t-2)
    rw [pathSum_step, pow_succ' (4 : ℝ) n]
    refine le_trans (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (ih (t-2) j) (charge_nonneg hρ b 0))
      (mul_le_mul_of_nonneg_left (ih (t-2) (j+1))
        (mul_nonneg (by norm_num) (charge_nonneg hρ b 1))))
      (mul_le_mul_of_nonneg_left (ih (t-2) (j+2)) (charge_nonneg hρ b 2))) ?_
    rw [← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (charge_mean hρ b) (by positivity)

private theorem charge_product (h : ℕ) (z : Res h) (t j : ℕ) (ρ : ℝ)
    {n : ℕ} (w : Word (2*n)) :
    (∏ k ∈ range n, charge ρ (phaseAt h z t j w k) (pc w k)) =
      prodDamp h z t j w * (((1+ρ)/2)⁻¹)^lowCount h z t j ρ w := by
  unfold charge prodDamp lowCount
  rw [prod_mul_distrib, ← prod_filter, prod_const]

theorem sum_prodDamp_charged (h : ℕ) (z : Res h) (t j n : ℕ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∑ w : Word (2*n), prodDamp h z t j w *
      (((1+ρ)/2)⁻¹)^lowCount h z t j ρ w) ≤ 4^n := by
  have he := charge_total h z t j n hρ
  unfold pathSum at he
  simpa only [mul_one, charge_product] using he

/-- A predictable charge of 2/(1+ρ) at every low phase has conditional
mean at most one. On paths with at least M such phases it pays for
the factor ((1+ρ)/2)^M. No independence of the phases is required. -/
theorem sum_prodDamp_many (h : ℕ) (z : Res h) (t j n M : ℕ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (S : Finset (Word (2*n)))
    (hs : ∀ w ∈ S, M ≤ lowCount h z t j ρ w) :
    (∑ w ∈ S, prodDamp h z t j w) ≤ 4^n * ((1+ρ)/2)^M := by
  let q := (1+ρ)/2
  have hq : 0 < q := by unfold q; positivity
  have hi : 1 ≤ q⁻¹ := (one_le_inv₀ hq).mpr (by unfold q; linarith)
  change (∑ w ∈ S, prodDamp h z t j w) ≤ 4^n * q^M
  rw [← div_le_iff₀ (pow_pos hq M), div_eq_mul_inv, ← inv_pow, sum_mul]
  refine le_trans ?_ (sum_prodDamp_charged h z t j n hρ)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun w _ _ => mul_nonneg (prodDamp_nonneg h z t j w)
      (pow_nonneg (inv_nonneg.mpr hq.le) (lowCount h z t j ρ w))))
  exact sum_le_sum (fun w hw => mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hi (hs w hw)) (prodDamp_nonneg h z t j w))

theorem sum_prodDamp_filter (h : ℕ) (z : Res h) (t j n M : ℕ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    (∑ w ∈ (univ : Finset (Word (2*n))).filter
      (fun w => M ≤ lowCount h z t j ρ w), prodDamp h z t j w)
      ≤ 4^n * ((1+ρ)/2)^M :=
  sum_prodDamp_many h z t j n M hρ hρ₁ _ (fun _ hw => (mem_filter.mp hw).2)

/-- It suffices to bound the number of paths with fewer than M low phases. -/
theorem coeff_le_few (h : ℕ) (z : Res h) (t i j n M : ℕ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    coeff h z (t+2*n) i j * 4^n ≤
      (((univ : Finset (Word (2*n))).filter
        (fun w => lowCount h z (t+2*n) j ρ w < M)).card : ℝ) +
      4^n * ((1+ρ)/2)^M := by
  let bad (w : Word (2*n)) := lowCount h z (t+2*n) j ρ w < M
  let F (w : Word (2*n)) := prodDamp h z (t+2*n) j w
  refine (coeff_paths h z t i j n).trans ?_
  calc
    _ ≤ ∑ w : Word (2*n), F w := by
      refine sum_le_sum ?_
      intro w _
      exact mul_le_of_le_one_right (prodDamp_nonneg h z (t+2*n) j w)
        (coeff_le_one h z t (i - wt w) (j + wt w))
    _ = (∑ w ∈ univ.filter bad, F w) + ∑ w ∈ univ.filter (fun w => ¬bad w), F w :=
      (sum_filter_add_sum_filter_not univ bad F).symm
    _ ≤ _ := by
      refine add_le_add ?_ (sum_prodDamp_many h z (t+2*n) j n M hρ hρ₁
        (univ.filter (fun w => ¬bad w)) (fun _ hw => le_of_not_gt (mem_filter.mp hw).2))
      calc
        _ ≤ ∑ _w ∈ univ.filter bad, (1 : ℝ) :=
          sum_le_sum (fun w _ => prodDamp_le_one h z (t+2*n) j w)
        _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one] <;> rfl

end CollatzUniformPrefixBound
end
