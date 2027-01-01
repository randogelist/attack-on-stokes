/- Adapted from Level.Descent.Density.Variation by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Adjacent
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Errors bounded by an arbitrary positive slope and a fixed intercept. -/

@[expose] public section
namespace CollatzLocal.Descent
open Finset Filter Topology

def Sublinear (f : ℕ → ℝ) := ∀ ε : ℝ, 0 < ε →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |f n| ≤ ε * n + C

namespace Sublinear
variable {f g : ℕ → ℝ}

theorem bounded {B : ℝ} (h : ∀ n : ℕ, |f n| ≤ B) : Sublinear f := by
  intro ε he
  exact ⟨B, (abs_nonneg _).trans (h 0), fun n => (h n).trans (le_add_of_nonneg_left
    (mul_nonneg he.le (Nat.cast_nonneg n)))⟩

theorem zero : Sublinear (fun _ => 0) := bounded (B := 0) (by simp)

theorem add (hf : Sublinear f) (hg : Sublinear g) : Sublinear fun n => f n + g n := by
  intro ε he
  obtain ⟨a,ha,hfa⟩ := hf (ε/2) (by positivity)
  obtain ⟨b,hb,hgb⟩ := hg (ε/2) (by positivity)
  refine ⟨a + b, by positivity, fun n => ?_⟩
  exact (abs_add_le ..).trans (by linarith only [hfa n,hgb n])

theorem const_mul (hf : Sublinear f) (a : ℝ) : Sublinear fun n => a * f n := by
  rcases eq_or_ne a 0 with h|h
  · simpa only [h,zero_mul] using zero
  intro ε he
  obtain ⟨b,hb,hfb⟩ := hf (ε / |a|) (by positivity)
  refine ⟨|a| * b,by positivity, fun n => ?_⟩
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (hfb n) (abs_nonneg _)).trans_eq ?_
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ (abs_ne_zero.mpr h)]

theorem sub (hf : Sublinear f) (hg : Sublinear g) : Sublinear fun n => f n - g n := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.const_mul (-1))

theorem congr (hf : Sublinear f) (h : ∀ n, f n = g n) : Sublinear g := (funext h) ▸ hf

theorem of_le (hf : Sublinear f) (h : ∀ n, |g n| ≤ f n) : Sublinear g := by
  intro ε he
  obtain ⟨a,ha,hfa⟩ := hf ε he
  exact ⟨a,ha,fun n => (h n).trans ((le_abs_self _).trans (hfa n))⟩

theorem reindex (hf : Sublinear f) (k : ℕ) : Sublinear fun n => f (k*n) := by
  intro ε he
  obtain ⟨a,ha,hfa⟩ := hf (ε / (k+1)) (by positivity)
  refine ⟨a,ha,fun n => (hfa _).trans ?_⟩
  rw [Nat.cast_mul, ← mul_assoc]
  refine add_le_add_left (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) _
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

theorem ratio (hf : Sublinear f) : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨a,_,hfa⟩ := hf (ε / 2) (by positivity)
  have ha : Tendsto (fun n : ℕ => a / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [ha.eventually (gt_mem_nhds (show (0:ℝ) < ε/2 by positivity)),
      eventually_gt_atTop (0:ℕ)] with n hn hp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hp
  rw [Real.dist_eq,sub_zero, abs_div, abs_of_pos hn', div_lt_iff₀ hn']
  change a / (n : ℝ) < ε/2 at hn
  linarith only [hfa n, (div_lt_iff₀ hn').mp hn]

end Sublinear

open Fuse Fuse.Couple
theorem changes_sublinear {F : ℕ → Prop} (hf : Stable F) : Sublinear (changes F) := by
  intro ε he
  let K := (2:ℝ)^5200 * (1 + ↑(gap (0,0) (0,1)) + size 0 (0,0) (0,1))
  obtain ⟨M,hm⟩ := exists_nat_gt (max 0 (K/ε))
  have hp : (0:ℝ) < M := (le_max_left _ _).trans_lt hm
  have hq : K / ε < M := (le_max_right _ _).trans_lt hm
  let k := M^2
  have hs : survive k (0,0) (0,1) ≤ ε := by
    have h := fair_tail (Nat.cast_pos.mp hp) (x := 0)
      (p := (0,0)) (q := (0,1)) (by simp [v]) (by simp [v])
    exact le_of_mul_le_mul_left (h.trans ((div_lt_iff₀ he).mp hq).le) hp
  refine ⟨(2:ℝ)^k * (2^640 + ε),by positivity,fun n => ?_⟩
  have ht : 0 ≤ changes F n := sum_nonneg fun _ _ => abs_nonneg _
  rw [abs_of_nonneg ht]
  let c := n / 2^k + 1
  have hb : n ≤ 2^k*c := (Nat.lt_mul_div_succ _ (by positivity : 0 < (2:ℕ)^k)).le
  have hu : (2:ℝ)^k*c ≤ n + (2:ℝ)^k := by
    have hx : 2 ^ k * c ≤ n + 2 ^ k := by
      unfold c
      rw [Nat.mul_succ]
      exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
    exact_mod_cast hx
  have hsub : changes F n ≤ changes F (2^k*c) :=
    sum_le_sum_of_subset_of_nonneg (range_mono hb) (fun _ _ _ => abs_nonneg _)
  apply hsub.trans
  apply (changes_many hf k c).trans
  have h1 := mul_le_mul_of_nonneg_left (min_le_right (c:ℝ) (2^640)) (by positivity : 0 ≤ (2:ℝ)^k)
  have h2 := mul_le_mul hu hs (survive_nonneg _ _ _) (by positivity)
  linarith only [h1,h2]

end CollatzLocal.Descent
end
