import Ramanujanse.T3Liouville.Converse.Spine.Discounted
import Ramanujanse.T3Liouville.Converse.Spine.Chain

/-! A static polynomial pays for every discounted physical-time prefix.
The estimate is on the same initial datum at the same cutoff. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Set Filter SingularClosure MethbokeAddon.EhrenfestObstruction
open MethbokeAddon.WeakFouriermanB AttackOnStokes.XRegular

namespace T3Liouville.Converse
variable (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) (n : ℕ)

def height (t : ℝ) : ℝ := level n (state ν hν a n t)

def charge (c p δ t : ℝ) : ℝ :=
  height ν hν a n t ^ c *
    (height ν hν a n t ^ p * slowGate δ (production ν n (state ν hν a n t)))

def clockRate (t : ℝ) : ℝ := weight52 (height ν hν a n t)

private theorem gauge_lower {R c : ℝ} (hc : 0 ≤ c) (P : Poly Axis)
    (hx : (native ν).ball0 n R (state ν hν a n 0)) :
    ∃ L : ℝ, ∀ t : ℝ, 0 ≤ t → L ≤ gauged ν hν a n c P t := by
  let k := (2 * Real.pi) ^ 2 * ((n+1 : ℕ) : ℝ) ^ 2
  let H := 1 + k * R ^ 2 / 2
  obtain ⟨J, _, hj⟩ := test_bounded ν hν a n P
  refine ⟨-(H ^ c * J), ?_⟩
  intro t ht
  let x := state ν hν a n t
  have he : coefficientEnergy (n+1) x ≤ R ^ 2 := (stay_in_ball ν hν a n hx t ht).2
  have hk : 0 ≤ k := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hd := (dissipation_le_cutoff_energy (n+1) x).trans
    (mul_le_mul_of_nonneg_left he hk)
  have hl : level n x ≤ H :=
    add_le_add (le_refl (1 : ℝ)) (div_le_div_of_nonneg_right hd (by norm_num : (0 : ℝ) ≤ 2))
  have hg := zero_le_one.trans (one_le_level n x)
  refine (abs_le.mp (show |gauged ν hν a n c P t| ≤ H ^ c * J from ?_)).1
  change |level n x ^ c * P.eval (readAxis x)| ≤ _
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hg c)]
  exact mul_le_mul (Real.rpow_le_rpow hg hl hc) (hj t ht) (abs_nonneg _)
    (Real.rpow_nonneg (hg.trans hl) _)

theorem certificate_prefix {R δ c p : ℝ} {P : Poly Axis} (hc : 0 ≤ c)
    (hx : (native ν).ball0 n R (state ν hν a n 0))
    (hP : Certificate ν c p δ R n P) (t : ℝ) (ht : 0 ≤ t) :
    discountedCost (discount n) (clockRate ν hν a n) (charge ν hν a n c p δ) t ≤
      gauged ν hν a n c P 0 := by
  let g := height ν hν a n
  let F := fun s => production ν n (state ν hν a n s)
  have hg : ∀ s : ℝ, 1 ≤ g s := fun s => one_le_level n (state ν hν a n s)
  have hpos : ∀ s : ℝ, 0 < g s := fun s => zero_lt_one.trans_le (hg s)
  have hgc : ContinuousOn g (Ici 0) :=
    fun s hs => (level_right ν hν a n s hs).continuousWithinAt
  have hFc : ContinuousOn F (Ici 0) :=
    ((canonicalFamily ν hν a n).coefficientEnstrophyRate_continuousOn.div_const 2).div
      (hgc.pow 2) (fun s _ => (pow_pos (hpos s) 2).ne')
  obtain ⟨L, hL⟩ := gauge_lower ν hν a n hc P hx
  refine discounted_le (discount_pos n) ?_ ?_ ?_ ?_ hL ?_ t ht
  · exact (hgc.pow 2).mul hgc.sqrt
  · exact (hgc.rpow_const (p := c) (fun s _ => Or.inl (hpos s).ne')).mul
      ((hgc.rpow_const (p := p) (fun s _ => Or.inl (hpos s).ne')).mul
        ((slowGate_continuous δ).comp_continuousOn hFc))
  · intro s _
    have hs : 1 ≤ Real.sqrt (g s) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hg s)
    have hsq : 1 ≤ g s ^ 2 := by
      rw [sq]
      exact (hg s).trans (le_mul_of_one_le_right (hpos s).le (hg s))
    exact hsq.trans (le_mul_of_one_le_right (sq_nonneg _) hs)
  · intro s _
    exact mul_nonneg (Real.rpow_nonneg (hpos s).le c)
      (mul_nonneg (Real.rpow_nonneg (hpos s).le p) (slowGate_nonneg δ (F s)))
  · intro s hs
    obtain ⟨d, hd, heq⟩ := gauge_right ν hν a n c P s hs
    refine ⟨d, hd, ?_⟩
    rw [le_sub_comm]
    change g s ^ c * (g s ^ p * slowGate δ (F s)) ≤
      discount n * weight52 (g s) * gauged ν hν a n c P s - d
    exact (mul_le_mul_of_nonneg_left (hP _ (stay_in_ball ν hν a n hx s hs)).le
      (Real.rpow_nonneg (hpos s).le c)).trans_eq heq.symm

theorem certificate_prefix_lt {R δ c p : ℝ} {P : Poly Axis} (hc : 0 ≤ c)
    (hx : (native ν).ball0 n R (state ν hν a n 0))
    (hP : Certificate ν c p δ R n P) (h0 : P.eval (readAxis (state ν hν a n 0)) < 1)
    (t : ℝ) (ht : 0 ≤ t) :
    discountedCost (discount n) (clockRate ν hν a n) (charge ν hν a n c p δ) t <
      height ν hν a n 0 ^ c := by
  refine (certificate_prefix ν hν a n hc hx hP t ht).trans_lt ?_
  have hpos := Real.rpow_pos_of_pos (zero_lt_one.trans_le (one_le_level n (state ν hν a n 0))) c
  exact (mul_lt_mul_of_pos_left h0 hpos).trans_eq (mul_one _)

end T3Liouville.Converse
end
