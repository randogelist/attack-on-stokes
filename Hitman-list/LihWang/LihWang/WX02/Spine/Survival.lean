import LihWang.Unconditional
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite algebra for §§43 and 45 of LIH_WANG_B-TIER.

The inputs to these results are real weights. A matching application must
supply the factorial moment identity, the two-injection path formula and
the single-stage logarithmic identity. Ordered pairs are used throughout,
so the two orientations of a non-diagonal term are both included.
-/

noncomputable section


namespace LihWang.WX02

def gainCoeff (r : ℕ) : ℝ := 1/2 + 1/(3*(r:ℝ)) + 1/(4*(r:ℝ)^2)

def energy (s : Finset ℕ) (L : ℝ) (w : ℕ → ℝ) : ℝ :=
  L + ∑ r ∈ s, gainCoeff r * w r

theorem gainCoeff_half (r : ℕ) : (1:ℝ)/2 ≤ gainCoeff r := by
  have h₁ : (0:ℝ) ≤ 1/(3*(r:ℝ)) := by positivity
  have h₂ : (0:ℝ) ≤ 1/(4*(r:ℝ)^2) := by positivity
  unfold gainCoeff
  linarith only [h₁, h₂]

theorem gainCoeff_nonneg (r : ℕ) : 0 ≤ gainCoeff r :=
  le_trans (by norm_num : (0:ℝ) ≤ 1/2) (gainCoeff_half r)

/-- (89), (94). Aggregate the gains after logarithmic telescoping. -/
theorem energy_lower {s : Finset ℕ} {L p : ℝ} {w G : ℕ → ℝ}
    (hp : 0 < p) (htel : Real.log p = L + ∑ r ∈ s, G r)
    (hg : ∀ r ∈ s, gainCoeff r * w r ≤ G r) :
    Real.exp (energy s L w) ≤ p := by
  have h : energy s L w ≤ Real.log p := by
    rw [htel]
    exact add_le_add le_rfl (Finset.sum_le_sum hg)
  calc
    _ ≤ Real.exp (Real.log p) := Real.exp_le_exp.mpr h
    _ = p := Real.exp_log hp

/-- Any stagewise lower estimates can be used, including path truncations. -/
theorem energy_lower_of_le {s : Finset ℕ} {L p : ℝ} {w W G : ℕ → ℝ}
    (hp : 0 < p) (htel : Real.log p = L + ∑ r ∈ s, G r)
    (hg : ∀ r ∈ s, gainCoeff r * W r ≤ G r) (hw : ∀ r ∈ s, w r ≤ W r) :
    Real.exp (energy s L w) ≤ p := by
  apply energy_lower hp htel
  intro r hr
  exact (mul_le_mul_of_nonneg_left (hw r hr) (gainCoeff_nonneg r)).trans (hg r hr)

/-- (100) yields the proposed lower energy threshold of §45.2. -/
theorem energy_floor {s : Finset ℕ} {L V : ℝ} {w : ℕ → ℝ}
    (hw : ∀ r ∈ s, 0 ≤ w r) (h : 68/100*V ≤ 2*L + ∑ r ∈ s, w r) :
    34/100*V ≤ energy s L w := by
  have hs : (∑ r ∈ s, (1:ℝ)/2 * w r) ≤ ∑ r ∈ s, gainCoeff r * w r := by
    apply Finset.sum_le_sum
    intro r hr
    exact mul_le_mul_of_nonneg_right (gainCoeff_half r) (hw r hr)
  rw [← Finset.mul_sum] at hs
  unfold energy
  linarith only [hs, h]

section Rows

variable {ι : Type*}

/-- The linear term in the tangent expansion sums to zero. -/
theorem survival_deviation_sum {s : Finset ι} {r : ℕ} {x : ι → ℝ}
    (hr : 0 < r) (hc : s.card = r) (hx : ∑ i ∈ s, x i = 1) :
    ∑ i ∈ s, (x i - 1 / (r:ℝ)) = 0 := by
  have hr' : (r:ℝ) ≠ 0 := by positivity
  rw [Finset.sum_sub_distrib, hx, Finset.sum_const, hc, nsmul_eq_mul]
  field_simp <;> ring

/-- §43.1. Sum the scalar tangent bounds with a nonnegative entropy remainder. -/
theorem stage_gain_of_tangents {s : Finset ι} {r : ℕ} {x : ι → ℝ}
    {φ : ℝ → ℝ} {slope kl G : ℝ}
    (hr : 0 < r) (hc : s.card = r) (hx : ∑ i ∈ s, x i = 1)
    (hkl : 0 ≤ kl)
    (hid : G = (∑ i ∈ s, (φ (x i) - φ (1 / (r:ℝ)))) + kl)
    (ht : ∀ i ∈ s, gainCoeff r * (x i - 1 / (r:ℝ)) ^ 2 +
        slope * (x i - 1 / (r:ℝ)) ≤ φ (x i) - φ (1 / (r:ℝ))) :
    gainCoeff r * (∑ i ∈ s, (x i - 1 / (r:ℝ)) ^ 2) ≤ G := by
  have h := Finset.sum_le_sum ht
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    survival_deviation_sum hr hc hx, mul_zero, add_zero] at h
  rw [hid]
  exact h.trans (le_add_of_nonneg_right hkl)

/-- Finite quadratic form with ordered pairs of row indices. -/
def survivalQuad (s : Finset ι) (K : ι → ι → ℝ) (a : ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, K i j * (a i * a j)

/-- Joint survival probabilities are extended by zero to the diagonal. -/
def survivalKernel (p : ι → ℝ) (joint : ι → ι → ℝ) (i j : ι) : ℝ :=
  p i * p j - joint i j

theorem survivalKernel_rows {s : Finset ι} {p : ι → ℝ} {joint : ι → ι → ℝ}
    {r : ℝ} (hp : ∑ i ∈ s, p i = r)
    (hj : ∀ i ∈ s, ∑ j ∈ s, joint i j = (r - 1) * p i) :
    ∀ i ∈ s, ∑ j ∈ s, survivalKernel p joint i j = p i := by
  intro i hi
  simp only [survivalKernel, Finset.sum_sub_distrib, ← Finset.mul_sum, hp, hj i hi]
  ring

private theorem survival_outer {s : Finset ι} (p a : ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, (p i * p j) * (a i * a j)) =
      (∑ i ∈ s, p i * a i) ^ 2 := by
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- First equality of (90), after comparing the two factorial moments. -/
theorem survival_of_factorial_moment {s : Finset ι} {p a : ι → ℝ}
    {joint : ι → ι → ℝ} {r : ℕ} {x : ℕ → ℝ}
    (hr : 0 < r) (hx : ∑ h ∈ Finset.range r, x h = 1)
    (ha : ∑ i ∈ s, p i * a i = 1)
    (hm : survivalQuad s joint a = 1 - ∑ h ∈ Finset.range r, (x h) ^ 2) :
    survivalQuad s (survivalKernel p joint) a - 1 / (r:ℝ) =
      ∑ h ∈ Finset.range r, (x h - 1 / (r:ℝ)) ^ 2 := by
  have hq : survivalQuad s (survivalKernel p joint) a =
      (∑ i ∈ s, p i * a i) ^ 2 - survivalQuad s joint a := by
    rw [← survival_outer (s := s) p a]
    simp only [survivalQuad, survivalKernel, sub_mul, Finset.sum_sub_distrib]
  have hr' : (r:ℝ) ≠ 0 := by positivity
  have he : (∑ h ∈ Finset.range r, (x h - 1 / (r:ℝ)) ^ 2) =
      ∑ h ∈ Finset.range r,
        ((x h) ^ 2 - (2 / (r:ℝ)) * x h + (1 / (r:ℝ)) ^ 2) := by
    apply Finset.sum_congr rfl
    intro h _
    ring
  rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hx,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, hq, ha, hm]
  field_simp <;> ring

/-- Second equality of (90). No positivity of the entries is needed here. -/
theorem survival_center {s : Finset ι} {K : ι → ι → ℝ} {p a : ι → ℝ}
    {r : ℝ} (hr : 0 < r)
    (hs : ∀ i ∈ s, ∀ j ∈ s, K i j = K j i)
    (hk : ∀ i ∈ s, ∑ j ∈ s, K i j = p i)
    (hp : ∑ i ∈ s, p i = r) (ha : ∑ i ∈ s, p i * a i = 1) :
    survivalQuad s K (fun i => a i - 1/r) = survivalQuad s K a - 1/r := by
  have h₀ : (∑ i ∈ s, ∑ j ∈ s, K i j) = r :=
    (Finset.sum_congr rfl hk).trans hp
  have h₁ : (∑ i ∈ s, ∑ j ∈ s, K i j * a i) = 1 := by
    refine Eq.trans ?_ ha
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_mul, hk i hi]
  have h₂ : (∑ i ∈ s, ∑ j ∈ s, K i j * a j) = 1 := by
    rw [Finset.sum_comm]
    refine Eq.trans ?_ h₁
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hs j hj i hi]
  calc
    _ = survivalQuad s K a - (∑ i ∈ s, ∑ j ∈ s, K i j * a i) * (1/r)
          - (∑ i ∈ s, ∑ j ∈ s, K i j * a j) * (1/r)
          + (∑ i ∈ s, ∑ j ∈ s, K i j) * (1/r)^2 := by
      simp only [survivalQuad, Finset.sum_mul, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [h₀, h₁, h₂]
      field_simp <;> ring

theorem survival_z_sum {s : Finset ι} {p a : ι → ℝ} {r : ℝ}
    (hr : 0 < r) (hp : ∑ i ∈ s, p i = r) (ha : ∑ i ∈ s, p i * a i = 1) :
    ∑ i ∈ s, p i * (a i - 1/r) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, ha]
  field_simp <;> ring

/-- The order on kernels gives an order on uncentered forms when a ≥ 0. -/
theorem survivalQuad_mono {s : Finset ι} {K J : ι → ι → ℝ} {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (h : ∀ i ∈ s, ∀ j ∈ s, K i j ≤ J i j) :
    survivalQuad s K a ≤ survivalQuad s J a := by
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_right (h i hi j hj) (mul_nonneg (ha i hi) (ha j hj))

section Paths

variable {π : Type*} [DecidableEq ι]

/-- (91) as a finite path sum. The diagonal is included separately. -/
def pathKernel (paths : ι → ι → Finset π) (w z : ι → ι → π → ℝ)
    (Z : ℝ) (p : ι → ℝ) (i j : ι) : ℝ :=
  if i = j then p i ^ 2
  else ∑ b ∈ paths i j, w i j b * (z i j b / Z) ^ 2

/-- (92), in ordered-pair notation. -/
def pathBound (s : Finset ι) (paths : ι → ι → Finset π) (w z : ι → ι → π → ℝ)
    (Z : ℝ) (p a : ι → ℝ) (r : ℝ) : ℝ :=
  max 0 (survivalQuad s (pathKernel paths w z Z p) a - 1/r)

theorem pathKernel_mono {s : Finset ι} {P Q : ι → ι → Finset π}
    {w : ι → ι → π → ℝ} (z : ι → ι → π → ℝ) (Z : ℝ) (p : ι → ℝ)
    (hsub : ∀ i ∈ s, ∀ j ∈ s, P i j ⊆ Q i j)
    (hw : ∀ i ∈ s, ∀ j ∈ s, ∀ b ∈ Q i j, 0 ≤ w i j b) :
    ∀ i ∈ s, ∀ j ∈ s, pathKernel P w z Z p i j ≤ pathKernel Q w z Z p i j := by
  intro i hi j hj
  by_cases hij : i = j
  · simp [pathKernel, hij]
  · simp only [pathKernel, if_neg hij]
    apply Finset.sum_le_sum_of_subset_of_nonneg (hsub i hi j hj)
    intro b hb _
    exact mul_nonneg (hw i hi j hj b hb) (sq_nonneg _)

/-- Increasing path sets increase the lower test. No sign hypothesis on z is needed. -/
theorem pathBound_mono {s : Finset ι} {P Q : ι → ι → Finset π}
    {w : ι → ι → π → ℝ} (z : ι → ι → π → ℝ) (Z : ℝ) (p : ι → ℝ)
    {a : ι → ℝ} (r : ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hsub : ∀ i ∈ s, ∀ j ∈ s, P i j ⊆ Q i j)
    (hw : ∀ i ∈ s, ∀ j ∈ s, ∀ b ∈ Q i j, 0 ≤ w i j b) :
    pathBound s P w z Z p a r ≤ pathBound s Q w z Z p a r := by
  exact max_le_max le_rfl (sub_le_sub
    (survivalQuad_mono ha (pathKernel_mono z Z p hsub hw)) le_rfl)

/-- Given (91) for the full family, any subfamily is admissible in (94). -/
theorem pathBound_le {s : Finset ι} {P Q : ι → ι → Finset π}
    {w z : ι → ι → π → ℝ} {Z : ℝ} {p a : ι → ℝ} {r : ℝ}
    {K : ι → ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i)
    (hsub : ∀ i ∈ s, ∀ j ∈ s, P i j ⊆ Q i j)
    (hw : ∀ i ∈ s, ∀ j ∈ s, ∀ b ∈ Q i j, 0 ≤ w i j b)
    (hfull : pathKernel Q w z Z p = K)
    (hn : 0 ≤ survivalQuad s K a - 1/r) :
    pathBound s P w z Z p a r ≤ survivalQuad s K a - 1/r := by
  refine (pathBound_mono z Z p r ha hsub hw).trans ?_
  unfold pathBound
  rw [hfull, max_eq_right hn]

end Paths

section Normalized

variable [DecidableEq ι]

/-- Off-diagonal part of the normalized kernel after subtracting θ. -/
def survivalOff (H : ι → ι → ℝ) (θ : ℝ) (i j : ι) : ℝ :=
  if i = j then 0 else H i j - θ

/-- Subtracting a constant kernel has no effect on a zero-sum vector. -/
private theorem survival_shift {s : Finset ι} (H : ι → ι → ℝ) (θ : ℝ)
    {z : ι → ℝ} (hz : ∑ i ∈ s, z i = 0) :
    survivalQuad s H z = survivalQuad s (fun i j => H i j - θ) z := by
  have hc : (∑ i ∈ s, ∑ j ∈ s, θ * (z i * z j)) = 0 := by
    calc
      _ = θ * ((∑ i ∈ s, z i) * (∑ j ∈ s, z j)) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum, Finset.mul_sum]
      _ = 0 := by rw [hz, mul_zero, mul_zero]
  simp only [survivalQuad, sub_mul, Finset.sum_sub_distrib, hc, sub_zero]

/-- (93), exact identity before estimating off-diagonal terms. -/
theorem survival_normalized_split {s : Finset ι} {H : ι → ι → ℝ} {z : ι → ℝ}
    (θ : ℝ) (hz : ∑ i ∈ s, z i = 0) (hd : ∀ i ∈ s, H i i = 1) :
    survivalQuad s H z =
      (∑ i ∈ s, (1 - θ) * z i ^ 2) + survivalQuad s (survivalOff H θ) z := by
  rw [survival_shift H θ hz]
  have hi : ∀ i ∈ s, ∑ j ∈ s, (H i j - θ) * (z i * z j) =
      (1 - θ) * z i ^ 2 + ∑ j ∈ s, survivalOff H θ i j * (z i * z j) := by
    intro i hi
    calc
      _ = ∑ j ∈ s, ((if j = i then (1 - θ) * z i ^ 2 else 0) +
              survivalOff H θ i j * (z i * z j)) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases he : j = i
        · subst j
          simp [survivalOff, hd i hi, pow_two]
        · simp [survivalOff, he, Ne.symm he]
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp [hi]
  unfold survivalQuad
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl hi

private theorem survival_cross (a x y : ℝ) :
    -(|a| * x^2) - |a| * y^2 ≤ 2 * (a * (x * y)) := by
  rw [← sub_nonneg]
  rcases le_total 0 a with ha | ha
  · have he : 2 * (a * (x * y)) - (-(a * x^2) - a * y^2) =
        a * (x + y)^2 := by ring
    rw [abs_of_nonneg ha, he]
    exact mul_nonneg ha (sq_nonneg _)
  · have he : 2 * (a * (x * y)) - (-((-a) * x^2) - (-a) * y^2) =
        (-a) * (x - y)^2 := by ring
    rw [abs_of_nonpos ha, he]
    exact mul_nonneg (neg_nonneg.mpr ha) (sq_nonneg _)

private theorem survival_quad_floor {s : Finset ι} {B : ι → ι → ℝ}
    (z : ι → ℝ) (hs : ∀ i ∈ s, ∀ j ∈ s, B i j = B j i) :
    -(∑ i ∈ s, (∑ j ∈ s, |B i j|) * z i ^ 2) ≤ survivalQuad s B z := by
  have h : (∑ i ∈ s, ∑ j ∈ s,
      (-(|B i j| * z i ^ 2) - |B i j| * z j ^ 2)) ≤
      ∑ i ∈ s, ∑ j ∈ s, 2 * (B i j * (z i * z j)) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    exact survival_cross _ _ _
  have he : (∑ i ∈ s, ∑ j ∈ s, |B i j| * z j ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, |B i j| * z i ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hs j hj i hi]
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum] at h
  rw [he] at h
  simp only [Finset.sum_mul, survivalQuad]
  linarith only [h]

/-- (93) using an ordered sum and a zero diagonal in survivalOff. -/
theorem survival_normalized_lower {s : Finset ι} {H : ι → ι → ℝ} {z : ι → ℝ}
    (θ : ℝ) (hz : ∑ i ∈ s, z i = 0) (hd : ∀ i ∈ s, H i i = 1)
    (hs : ∀ i ∈ s, ∀ j ∈ s, H i j = H j i) :
    (∑ i ∈ s, (1 - θ - ∑ j ∈ s, |survivalOff H θ i j|) * z i ^ 2) ≤
      survivalQuad s H z := by
  have hsym : ∀ i ∈ s, ∀ j ∈ s, survivalOff H θ i j = survivalOff H θ j i := by
    intro i hi j hj
    by_cases h : i = j
    · subst j
      rfl
    · simp [survivalOff, h, Ne.symm h, hs i hi j hj]
  have h := survival_quad_floor z hsym
  rw [survival_normalized_split θ hz hd]
  have he : (∑ i ∈ s, (1 - θ - ∑ j ∈ s, |survivalOff H θ i j|) * z i ^ 2) =
      (∑ i ∈ s, (1 - θ) * z i ^ 2) -
      ∑ i ∈ s, (∑ j ∈ s, |survivalOff H θ i j|) * z i ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact sub_mul _ _ _
  rw [he, sub_eq_add_neg]
  exact add_le_add le_rfl h

/-- Transfer (93) to the uncentered W from (90). Multiplicative
normalization avoids division by a zero survival probability. -/
theorem survival_row_bound {s : Finset ι} {K H : ι → ι → ℝ} {p a : ι → ℝ} {r : ℝ}
    (θ : ℝ) (hr : 0 < r)
    (hs : ∀ i ∈ s, ∀ j ∈ s, K i j = K j i)
    (hk : ∀ i ∈ s, ∑ j ∈ s, K i j = p i)
    (hp : ∑ i ∈ s, p i = r) (ha : ∑ i ∈ s, p i * a i = 1)
    (hd : ∀ i ∈ s, H i i = 1)
    (hh : ∀ i ∈ s, ∀ j ∈ s, H i j = H j i)
    (hnorm : ∀ i ∈ s, ∀ j ∈ s, K i j = p i * p j * H i j) :
    (∑ i ∈ s, (1 - θ - ∑ j ∈ s, |survivalOff H θ i j|) * (p i * (a i - 1/r)) ^ 2)
      ≤ survivalQuad s K a - 1/r := by
  rw [← survival_center hr hs hk hp ha]
  refine le_trans (survival_normalized_lower θ (survival_z_sum hr hp ha) hd hh) ?_
  apply le_of_eq
  unfold survivalQuad
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [hnorm i hi j hj]
  ring

/-- §45.2. A rowwise test giving the coefficient .85 on a retained stage. -/
theorem survival_flat_lower {s : Finset ι} {H : ι → ι → ℝ} {z : ι → ℝ}
    {θ : ℝ} (hz : ∑ i ∈ s, z i = 0) (hd : ∀ i ∈ s, H i i = 1)
    (hs : ∀ i ∈ s, ∀ j ∈ s, H i j = H j i)
    (hrow : ∀ i ∈ s, θ + (∑ j ∈ s, |survivalOff H θ i j|) ≤ 15/100) :
    85/100 * (∑ i ∈ s, z i ^ 2) ≤ survivalQuad s H z := by
  refine le_trans ?_ (survival_normalized_lower θ hz hd hs)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_right (by linarith only [hrow i hi]) (sq_nonneg _)

end Normalized
end Rows

/-- §45.2. The retained set may omit any number of stages. The .8V
mass hypothesis is a sufficient condition and is left explicit. -/
theorem energy_floor_of_mass {s keep : Finset ℕ} {L V : ℝ} {w T : ℕ → ℝ}
    (hL : 0 ≤ L) (hw : ∀ r ∈ s, 0 ≤ w r) (hsub : keep ⊆ s)
    (hret : ∀ r ∈ keep, 85/100 * T r ≤ w r)
    (hmass : 8/10 * V ≤ ∑ r ∈ keep, T r) :
    34/100 * V ≤ energy s L w := by
  have h := Finset.sum_le_sum hret
  rw [← Finset.mul_sum] at h
  have hw' : ∑ r ∈ keep, w r ≤ ∑ r ∈ s, w r :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r hr _ => hw r hr)
  apply energy_floor hw
  linarith only [hL, hmass, h, hw']

end LihWang.WX02
end
