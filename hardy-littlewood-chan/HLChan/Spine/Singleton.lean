import MasterPackage.Challengers
import KTheta6N.Spine.PNTA_Wiener

set_option autoImplicit false
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open scoped BigOperators Topology

namespace MasterPackage.HardyLittlewood

private theorem singleton_local_root (H : ShiftPattern) (h : ℕ)
    (hs : H.shifts = {h}) (p : ℕ) (hp : p.Prime) :
    H.toAffineSystem.localRootCount p = 1 := by
  classical
  have hf : H.toAffineSystem.forms = {(⟨1, h⟩ : AffineForm)} := by
    simp [ShiftPattern.toAffineSystem, hs]
  let r := (p - h % p) % p
  have hr : r < p := Nat.mod_lt _ hp.pos
  have hz : (r + h) % p = 0 := by
    dsimp [r]
    rw [Nat.mod_add_mod, ← Nat.add_mod_mod (p - h % p) h p,
      Nat.sub_add_cancel (Nat.mod_lt h hp.pos).le, Nat.mod_self]
  unfold FiniteAffineSystem.localRootCount
  refine Finset.card_eq_one.mpr ⟨r, ?_⟩
  ext i
  rw [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  simp only [hf, Finset.mem_singleton, exists_eq_left, AffineForm.eval, one_mul]
  constructor
  · rintro ⟨hi, hi'⟩
    have hm : Nat.ModEq p (i + h) (r + h) := hi'.trans hz.symm
    exact (Nat.ModEq.add_right_cancel' h hm).eq_of_lt_of_lt hi hr
  · rintro rfl
    exact ⟨hr, hz⟩

private theorem singleton_factors (H : ShiftPattern) (h : ℕ) (hs : H.shifts = {h}) :
    H.toAffineSystem.singularFactor = fun _ => 1 := by
  funext p
  have hc : H.toAffineSystem.forms.card = 1 := by
    simp [ShiftPattern.toAffineSystem, hs]
  unfold FiniteAffineSystem.singularFactor
  by_cases hp : p.Prime
  · rw [if_pos hp, singleton_local_root H h hs p hp, hc, Nat.cast_one, pow_one]
    have h1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hlt : 1 / (p : ℝ) < 1 := (div_lt_one (zero_lt_one.trans h1)).mpr h1
    exact div_self (sub_pos.mpr hlt).ne'
  · rw [if_neg hp]

/-- An inclusive shifted Mangoldt sum is the difference of two exclusive prefixes. -/
theorem singleton_weighted_limit (H : ShiftPattern) (h : ℕ) (hs : H.shifts = {h}) :
    Tendsto (fun X : ℕ => H.weightedCorrelation X / (X : ℝ)) atTop (𝓝 1) := by
  let S (N : ℕ) : ℝ := ∑ n ∈ Finset.range N, ArithmeticFunction.vonMangoldt n
  have hS : Tendsto (fun N : ℕ => S N / (N : ℝ)) atTop (𝓝 1) := _root_.WeakPNT
  have hsum (X : ℕ) :
      H.weightedCorrelation X = S (X + (h + 1)) - S (h + 1) := by
    have hI : Finset.Icc 1 X = Finset.Ico 1 (X + 1) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    simp only [ShiftPattern.weightedCorrelation, FiniteAffineSystem.weightedCorrelation,
      FiniteAffineSystem.mangoldtProduct, ShiftPattern.toAffineSystem, hs,
      Finset.image_singleton, Finset.prod_singleton, AffineForm.eval, one_mul, hI]
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, Nat.add_comm X (h + 1)]
    dsimp only [S]
    rw [Finset.sum_range_add, add_sub_cancel_left]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [show 1 + i + h = h + 1 + i by omega]
  have hmain : Tendsto (fun X : ℕ => S (X + (h + 1)) / ((X + (h + 1) : ℕ) : ℝ))
      atTop (𝓝 1) := hS.comp (tendsto_add_atTop_nat (h + 1))
  have hratio : Tendsto (fun X : ℕ => ((X + (h + 1) : ℕ) : ℝ) / (X : ℝ))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hh := h1.add (tendsto_const_div_atTop_nhds_zero_nat ((h + 1 : ℕ) : ℝ))
    rw [add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hX
    have hx : (X : ℝ) ≠ 0 := by exact_mod_cast hX.ne'
    change 1 + ((h + 1 : ℕ) : ℝ) / (X : ℝ) =
      ((X + (h + 1) : ℕ) : ℝ) / (X : ℝ)
    simp only [Nat.cast_add, add_div, div_self hx]
  have hlim := (hmain.mul hratio).sub (tendsto_const_div_atTop_nhds_zero_nat (S (h + 1)))
  rw [one_mul, sub_zero] at hlim
  refine hlim.congr' (Eventually.of_forall ?_)
  intro X
  have hn : ((X + (h + 1) : ℕ) : ℝ) ≠ 0 := by positivity
  change S (X + (h + 1)) / ((X + (h + 1) : ℕ) : ℝ) *
      (((X + (h + 1) : ℕ) : ℝ) / (X : ℝ)) - S (h + 1) / (X : ℝ) =
    H.weightedCorrelation X / (X : ℝ)
  rw [hsum X, sub_div, div_mul_div_cancel₀ hn]

/-- Discharges the full singleton branch, using the existing native weak PNT. -/
theorem singleton_fixed_shift (H : ShiftPattern) (hc : H.shifts.card = 1) :
    H.SingularSeriesConverges ∧
      Tendsto (fun X : ℕ => H.weightedCorrelation X / (X : ℝ))
        atTop (𝓝 H.singularSeries) := by
  obtain ⟨h, hs⟩ := Finset.card_eq_one.mp hc
  have hf := singleton_factors H h hs
  constructor
  · unfold ShiftPattern.SingularSeriesConverges FiniteAffineSystem.SingularSeriesConverges
    rw [hf]
    exact multipliable_one
  · unfold ShiftPattern.singularSeries FiniteAffineSystem.singularSeries
    rw [hf, tprod_one]
    exact singleton_weighted_limit H h hs

end MasterPackage.HardyLittlewood
