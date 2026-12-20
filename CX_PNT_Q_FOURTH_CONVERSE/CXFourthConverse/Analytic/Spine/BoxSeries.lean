import CXFourthConverse.Sharp.Spine.Formula

/-! Unconditional convergence of the primitive zero sum in increasing boxes. -/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp

open Filter RHRed.Box
open scoped Topology

def boxValue (n k : ℕ) : ℝ :=
  ∑ z ∈ (zeros_finite (show (2 : ℝ) ≤ (k : ℝ) + 2 by
    linarith [Nat.cast_nonneg (α := ℝ) k])).toFinset, primitiveTerm n z

private theorem box_height (k : ℕ) : (2 : ℝ) ≤ (k : ℝ) + 2 := by
  linarith [Nat.cast_nonneg (α := ℝ) k]

private def boxSum (f : ℂ → ℝ) (k : ℕ) : ℝ :=
  ∑ z ∈ (zeros_finite (box_height k)).toFinset, f z

/-- Write the signed sum as the difference of two increasing sums. -/
def zeroValue (n : ℕ) : ℝ :=
  (⨆ k : ℕ, boxSum (fun z => primitiveTerm n z + |primitiveTerm n z|) k) -
  (⨆ k : ℕ, boxSum (fun z => |primitiveTerm n z|) k)

private theorem primitive_abs_le_weight {n : ℕ} (hn : 1 ≤ n)
    {T : ℝ} {z : ℂ} (hz : z ∈ zeros T) :
    |primitiveTerm n z| ≤ (n : ℝ)^2 * weight z := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : ‖(n : ℂ) ^ (z + 1)‖ ≤ (n : ℝ)^2 := by
    rw [Complex.norm_natCast_cpow_of_pos hn, Complex.add_re, Complex.one_re,
      ← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by linarith only [hz.2.1])
  have hw : 0 ≤ weight z :=
    div_nonneg (div_nonneg (mult_nonneg z) (norm_nonneg z)) (norm_nonneg _)
  unfold primitiveTerm
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_of_nonneg (mult_nonneg z), norm_div, norm_div]
  calc
    _ = ‖(n : ℂ) ^ (z + 1)‖ * weight z := by
      simp only [weight, div_eq_mul_inv]
      ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right hp hw

private theorem boxSum_mono (f : ℂ → ℝ) (hf : ∀ z, 0 ≤ f z) :
    Monotone (boxSum f) := by
  classical
  intro i j hij
  have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  unfold boxSum
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => hf z)
  intro z hz
  obtain ⟨ha, hb, hi, hc⟩ := (zeros_finite (box_height i)).mem_toFinset.mp hz
  exact (zeros_finite (box_height j)).mem_toFinset.mpr
    ⟨ha, hb, hi.trans_le (by linarith only [hij']), hc⟩

private theorem boxSum_bdd {n : ℕ} (hn : 1 ≤ n) (f : ℂ → ℝ)
    (hf : ∀ z, f z ≤ 2 * |primitiveTerm n z|) :
    BddAbove (Set.range (boxSum f)) := by
  obtain ⟨M, _, hM⟩ := bounded_mass
  refine ⟨2 * (n : ℝ)^2 * M, ?_⟩
  rintro _ ⟨k, rfl⟩
  let Z := (zeros_finite (box_height k)).toFinset
  calc
    boxSum f k ≤ ∑ z ∈ Z, (2 * (n : ℝ)^2) * weight z := by
      unfold boxSum
      refine Finset.sum_le_sum fun z hz => ?_
      have hb := primitive_abs_le_weight hn ((zeros_finite (box_height k)).mem_toFinset.mp hz)
      rw [mul_assoc]
      exact (hf z).trans (mul_le_mul_of_nonneg_left hb (by norm_num))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hM _ (box_height k)) (by positivity)

/-- A contour height can avoid zeros. It need not be an integer or monotone. -/
structure Heights where
  val : ℕ → ℝ
  lower : ∀ k : ℕ, (k:ℝ)+2 ≤ val k

def integerHeights : Heights := ⟨fun k => (k:ℝ)+2, fun _ => le_rfl⟩

private def chosenSum (H : Heights) (f : ℂ → ℝ) (k : ℕ) : ℝ :=
  ∑ z ∈ (zeros_finite ((box_height k).trans (H.lower k))).toFinset, f z

def chosenBox (H : Heights) (n k : ℕ) : ℝ := chosenSum H (primitiveTerm n) k

private theorem compare_boxes (f : ℂ → ℝ) (hf : ∀ z, 0 ≤ f z)
    {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a ≤ b) :
    (∑ z ∈ (zeros_finite ha).toFinset, f z) ≤ ∑ z ∈ (zeros_finite hb).toFinset, f z := by
  classical
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => hf z)
  intro z hz
  obtain ⟨h0,h1,hi,hzero⟩ := (zeros_finite ha).mem_toFinset.mp hz
  exact (zeros_finite hb).mem_toFinset.mpr ⟨h0,h1,hi.trans_le hab,hzero⟩

private theorem chosenSum_limit (H : Heights) (f : ℂ → ℝ) (hf : ∀ z, 0 ≤ f z)
    (hb : BddAbove (Set.range (boxSum f))) :
    Tendsto (chosenSum H f) atTop (𝓝 (⨆ k, boxSum f k)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_atTop_ciSup (boxSum_mono f hf) hb) tendsto_const_nhds ?_ ?_
  · intro k
    exact compare_boxes f hf (box_height k) ((box_height k).trans (H.lower k)) (H.lower k)
  · intro k
    obtain ⟨N,hN⟩ := exists_nat_gt (H.val k)
    exact (compare_boxes f hf ((box_height k).trans (H.lower k)) (box_height N)
      (by linarith only [hN])).trans (le_ciSup hb N)

theorem chosenBox_tendsto (H : Heights) (n : ℕ) (hn : 1 ≤ n) :
    Tendsto (chosenBox H n) atTop (𝓝 (zeroValue n)) := by
  let f : ℂ → ℝ := fun z => primitiveTerm n z + |primitiveTerm n z|
  let g : ℂ → ℝ := fun z => |primitiveTerm n z|
  have hf : ∀ z, 0 ≤ f z := by
    intro z
    dsimp [f]
    linarith only [neg_le_abs (primitiveTerm n z)]
  have hf' : ∀ z, f z ≤ 2 * |primitiveTerm n z| := by
    intro z
    dsimp [f]
    linarith only [le_abs_self (primitiveTerm n z)]
  have hg : ∀ z, 0 ≤ g z := fun z => abs_nonneg (primitiveTerm n z)
  have hg' : ∀ z, g z ≤ 2 * |primitiveTerm n z| := by
    intro z
    dsimp [g]
    linarith only [abs_nonneg (primitiveTerm n z)]
  have h₁ := chosenSum_limit H f hf (boxSum_bdd hn f hf')
  have h₂ := chosenSum_limit H g hg (boxSum_bdd hn g hg')
  have heq : chosenBox H n = fun k => chosenSum H f k - chosenSum H g k := by
    funext k
    unfold chosenBox chosenSum
    simp only [f, g, Finset.sum_add_distrib, add_sub_cancel_right]
  rw [heq]
  exact h₁.sub h₂

theorem box_tendsto (n : ℕ) (hn : 1 ≤ n) :
    Tendsto (boxValue n) atTop (𝓝 (zeroValue n)) :=
  chosenBox_tendsto integerHeights n hn

end Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp

end
