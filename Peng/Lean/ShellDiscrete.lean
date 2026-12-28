import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace Peng.Critical.Shell
open Finset
open Set (Ioo)
set_option maxHeartbeats 800000

/-- Concavity bounds the increment of a primitive over any closed subinterval. -/
theorem midpoint {f G : ℝ → ℝ} (hconc : ConcaveOn ℝ (Ioo 0 1) f)
    (hcont : ContinuousOn G (Set.Icc 0 1))
    (hder : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt G (f t) t)
    (m d : ℝ) (hd : 0 < d) (hl : 0 ≤ m - d) (hr : m + d ≤ 1) :
    G (m+d) - G (m-d) ≤ 2*d*f m := by
  let D (t : ℝ) := G (m+t) - G (m-t) - 2*t*f m
  let D' (t : ℝ) := f (m+t) + f (m-t) - 2*f m
  have hc : ContinuousOn D (Set.Icc 0 d) := by
    have hc1 : ContinuousOn (fun t => G (m+t)) (Set.Icc 0 d) :=
      hcont.comp (continuous_const.add continuous_id).continuousOn
        (by intro t ht; change 0 ≤ m+t ∧ m+t ≤ 1; constructor <;> linarith [ht.1,ht.2])
    have hc2 : ContinuousOn (fun t => G (m-t)) (Set.Icc 0 d) :=
      hcont.comp (continuous_const.sub continuous_id).continuousOn
        (by intro t ht; change 0 ≤ m-t ∧ m-t ≤ 1; constructor <;> linarith [ht.1,ht.2])
    exact (hc1.sub hc2).sub (((continuous_const.mul continuous_id).mul continuous_const).continuousOn)
  have hanti : AntitoneOn D (Set.Icc 0 d) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := D') (convex_Icc 0 d) hc
    · rw [interior_Icc]
      intro t ht
      have ha := (hder (m+t) (by constructor <;> linarith [ht.1,ht.2])).comp t
        ((hasDerivAt_id' t).const_add m)
      have hb := (hder (m-t) (by constructor <;> linarith [ht.1,ht.2])).comp t
        ((hasDerivAt_id' t).const_sub m)
      have hc3 := ((hasDerivAt_id' t).const_mul 2).mul_const (f m)
      apply HasDerivAt.hasDerivWithinAt
      convert (ha.sub hb).sub hc3 using 1
      all_goals first | rfl | (dsimp [D']; ring)
    · rw [interior_Icc]
      intro t ht
      have h := hconc.2 (show m+t ∈ Ioo (0:ℝ) 1 by constructor <;> linarith [ht.1,ht.2])
        (show m-t ∈ Ioo (0:ℝ) 1 by constructor <;> linarith [ht.1,ht.2])
        (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
      rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
          show 1/2 * (m+t) + 1/2 * (m-t) = m by ring] at h
      dsimp [D']
      linarith
  have hz := hanti (show (0:ℝ) ∈ Set.Icc 0 d from ⟨le_rfl,hd.le⟩)
    (show d ∈ Set.Icc 0 d from ⟨hd.le,le_rfl⟩) hd.le
  simp only [D,add_zero,sub_zero,sub_self,mul_zero,zero_mul] at hz
  linarith

theorem interior_average {f G : ℝ → ℝ} (hconc : ConcaveOn ℝ (Ioo 0 1) f)
    (hcont : ContinuousOn G (Set.Icc 0 1))
    (hder : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt G (f t) t)
    (hs : ∀ x, f (1-x) = f x)
    (hzero : G 1 = G 0) (c : ℕ) (hc : 2 ≤ c) :
    0 ≤ ∑ j ∈ Icc 1 (c-1), f ((j:ℝ) / c) := by
  let n := c-1
  have hn : 0 < n := by omega
  have hcn : c = n+1 := by omega
  have hnr : 0 < (n:ℝ) := by positivity
  have hcr : (c:ℝ) = n+1 := by exact_mod_cast hcn
  have h1 : (1:ℝ) < c := by linarith
  let F (i : ℕ) := G ((i:ℝ)/n)
  have step (i : ℕ) (hi : i ∈ range n) :
      F (i+1) - F i ≤ (1/(n:ℝ)) * f (((i+1:ℕ):ℝ)/c) := by
    have hni : (i:ℝ) + 1 ≤ n := by exact_mod_cast mem_range.mp hi
    let d : ℝ := 1/(2*n)
    let m : ℝ := (2*i+1)/(2*n)
    have hd : 0 < d := by unfold d; positivity
    have hm : 0 < m := by unfold m; positivity
    have hml : m - d = i / (n:ℝ) := by dsimp [m,d]; field_simp; ring
    have hmr : m + d = ((i+1:ℕ):ℝ) / n := by
      dsimp [m,d]; push_cast; field_simp; ring
    have hl : 0 ≤ m-d := by rw [hml]; positivity
    have hr : m+d ≤ 1 := by rw [hmr, div_le_one hnr]; exact_mod_cast mem_range.mp hi
    have hm1 : m ∈ Ioo (0:ℝ) 1 := ⟨hm,by linarith⟩
    have hmon := hconc.2 hm1 (show 1-m ∈ Ioo (0:ℝ) 1 by constructor <;> linarith)
      (show (0:ℝ) ≤ 1 - 1/(2*c) by
        apply sub_nonneg.mpr; rw [div_le_one (by positivity : (0:ℝ) < 2*c)]; linarith)
      (show (0:ℝ) ≤ 1/(2*c) by positivity) (by ring)
    simp only [smul_eq_mul,hs] at hmon
    have hmid : (1-1/(2*(c:ℝ)))*m+1/(2*(c:ℝ))*(1-m) = ((i+1:ℕ):ℝ)/c := by
      dsimp [m]; push_cast; rw [hcr]; field_simp; ring
    rw [hmid] at hmon
    have h : f m ≤ f (((i+1:ℕ):ℝ)/c) := by linarith
    have hm' := midpoint hconc hcont hder m d hd hl hr
    rw [hmr, hml, show 2*d = 1/(n:ℝ) by dsimp [d]; ring] at hm'
    exact hm'.trans (mul_le_mul_of_nonneg_left h (by positivity))
  have hh := sum_le_sum step
  rw [sum_range_sub,← mul_sum] at hh
  have he : F n = F 0 := by simp [F, div_self hnr.ne', hzero]
  rw [he,sub_self] at hh
  have hx : (∑ i ∈ range n, f (((i+1:ℕ):ℝ)/c)) =
      ∑ i ∈ Icc 1 (c-1), f ((i:ℝ)/c) := by
    refine sum_bij' (fun i _ => i+1) (fun i _ => i-1) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [mem_range] at hi; rw [mem_Icc]; omega
    · intro i hi; rw [mem_Icc] at hi; rw [mem_range]; omega
    · intro i _; omega
    · intro i hi; rw [mem_Icc] at hi; omega
    · intro i _; rfl
  rw [hx] at hh
  exact nonneg_of_mul_nonneg_right hh (by positivity)
end Peng.Critical.Shell
