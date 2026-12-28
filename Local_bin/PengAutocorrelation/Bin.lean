import Ramps
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FunProp

noncomputable section
namespace Peng.Ramps
open Finset
open scoped Interval

/-- The threshold at which the target difference on x+y=s equals n. -/
def cut (a b u v n s : ℝ) := (b*s+v-u-n)/(a+b)

/-- Length left in a rectangular slice by one target separation threshold. -/
def aboveSlice (a b u v n x₀ x₁ y₀ y₁ s : ℝ) :=
  ramp (min (min x₁ (s-y₀)) (cut a b u v n s) - max x₀ (s-y₁))

/-- The length of the portion with target separation between n and n+1. -/
def slice (a b u v n x₀ x₁ y₀ y₁ s : ℝ) :=
  ramp (min (min x₁ (s-y₀)) ((b*s+v-u-n)/(a+b)) -
    max (max x₀ (s-y₁)) ((b*s+v-u-(n+1))/(a+b)))

theorem slice_continuous (a b u v n x₀ x₁ y₀ y₁ : ℝ) :
    Continuous (slice a b u v n x₀ x₁ y₀ y₁) := by
  unfold slice ramp
  fun_prop

theorem slice_zero {a b u v n x₀ x₁ y₀ y₁ s : ℝ} (h : x₁+y₁ ≤ s) :
    slice a b u v n x₀ x₁ y₀ y₁ s = 0 := by
  unfold slice ramp
  apply max_eq_left
  apply sub_nonpos.mpr
  exact le_trans (min_le_of_left_le (min_le_left _ _))
    (le_trans (show x₁ ≤ s-y₁ by linarith) (le_max_of_le_left (le_max_right _ _)))

private theorem clip₁ {x y : ℝ} (h : x ≤ y) (t : ℝ) :
    ramp (t-x) - ramp (t-y) = ramp (min y t - x) := by
  unfold ramp
  rcases le_total y t with he|he
  · rw [min_eq_left he, max_eq_right (sub_nonneg.mpr (h.trans he)),
        max_eq_right (sub_nonneg.mpr he), max_eq_right (sub_nonneg.mpr h)]
    ring
  · rw [min_eq_right he, max_eq_left (sub_nonpos.mpr he), sub_zero]

private theorem clip₂ {d c : ℝ} (h : d ≤ c) (x L : ℝ) :
    ramp (min x c - L) - ramp (min x d - L) = ramp (min x c - max L d) := by
  unfold ramp
  rcases le_total d x with hd|hd
  · rw [min_eq_right hd]
    rcases le_total L d with hl|hl
    · have h₀ := le_min hd h
      rw [max_eq_right hl, max_eq_right (sub_nonneg.mpr (hl.trans h₀)),
        max_eq_right (sub_nonneg.mpr hl), max_eq_right (sub_nonneg.mpr h₀)]
      ring
    · rw [max_eq_left hl, max_eq_left (sub_nonpos.mpr hl), sub_zero]
  · rw [min_eq_left (hd.trans h), min_eq_left hd, sub_self,
      max_eq_left (sub_nonpos.mpr (hd.trans (le_max_right L d)))]

theorem slice_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (u v n x₀ x₁ y₀ y₁ s : ℝ) :
    slice a b u v n x₀ x₁ y₀ y₁ s =
      aboveSlice a b u v n x₀ x₁ y₀ y₁ s -
      aboveSlice a b u v (n+1) x₀ x₁ y₀ y₁ s := by
  have hc : cut a b u v (n+1) s ≤ cut a b u v n s :=
    div_le_div_of_nonneg_right (by linarith) (add_pos ha hb).le
  unfold aboveSlice
  rw [clip₂ hc]
  rfl

private theorem wedge_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u v n s x y : ℝ) :
    wedge a b (sep a b u v n x y) (s-x-y) =
      ramp (min (s-y) (cut a b u v n s) - x) := by
  unfold wedge ramp
  rw [← min_sub_sub_right, show s-x-y = s-y-x by ring]
  congr 2
  unfold sep affine cut
  field_simp
  ring

private theorem above_corners {a b x₀ x₁ y₀ y₁ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) (u v n s : ℝ) :
    corners (fun x y => wedge a b (sep a b u v n x y) (s-x-y)) x₀ x₁ y₀ y₁ =
      aboveSlice a b u v n x₀ x₁ y₀ y₁ s := by
  unfold corners
  simp only [wedge_eq ha hb]
  rw [sub_add, clip₁ hx, clip₁ hx]
  have h : s-y₁ ≤ s-y₀ := by linarith
  rw [min_comm (s-y₀), min_comm (s-y₁), ← min_assoc, ← min_assoc, clip₂ h]
  unfold aboveSlice
  rw [min_assoc, min_comm (cut _ _ _ _ _ _), ← min_assoc]

private theorem ramp_sq_deriv (x : ℝ) :
    HasDerivAt (fun t => ramp t ^ 2) (2 * ramp x) x := by
  have hp (z : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2) (2*z) z := by
    simpa using (hasDerivAt_id' z).fun_pow 2
  rcases lt_trichotomy x 0 with hn|hz|hp'
  · rw [show ramp x = 0 from max_eq_left hn.le, mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hn] with y hy
    simp [ramp, max_eq_left (le_of_lt hy)]
  · subst x
    have hl : HasDerivWithinAt (fun t => ramp t ^ 2) (0:ℝ) (Set.Iic 0) 0 := by
      refine (hasDerivAt_const 0 (0:ℝ)).hasDerivWithinAt.congr ?_ (by simp [ramp])
      intro y hy
      simp [ramp, max_eq_left (show y ≤ 0 from hy)]
    have hr : HasDerivWithinAt (fun t => ramp t ^ 2) (0:ℝ) (Set.Ici 0) 0 := by
      have hh := hp 0
      rw [mul_zero] at hh
      refine hh.hasDerivWithinAt.congr ?_ (by simp [ramp])
      intro y hy
      simp [ramp, max_eq_right (show 0 ≤ y from hy)]
    have h := hl.union hr
    rw [Set.Iic_union_Ici,hasDerivWithinAt_univ] at h
    simpa [ramp] using h
  · rw [show ramp x = x from max_eq_right hp'.le]
    apply (hp x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hp'] with y hy
    simp [ramp, max_eq_right (le_of_lt hy)]

private theorem wedge_deriv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (δ q : ℝ) :
    HasDerivAt (wedgeArea a b δ) (wedge a b δ q) q := by
  by_cases hd : 0 ≤ δ
  · have h₀ := (ramp_sq_deriv q).div_const 2
    have hg : HasDerivAt (fun t : ℝ => a*t-δ) a q := by
      simpa using ((hasDerivAt_id' q).const_mul a).sub_const δ
    have h₁ := ((ramp_sq_deriv (a*q-δ)).comp q hg).div_const (2*a*(a+b))
    rw [wedge_pos ha hb hd]
    have h := h₀.fun_sub h₁
    rw [show 2*ramp q / 2 - 2*ramp (a*q-δ)*a / (2*a*(a+b)) =
        ramp q - ramp (a*q-δ) / (a+b) by field_simp] at h
    unfold wedgeArea
    simpa only [ if_pos hd, Function.comp_def] using h
  · have hg : HasDerivAt (fun t : ℝ => b*t+δ) b q := by
      simpa using ((hasDerivAt_id' q).const_mul b).add_const δ
    have h := ((ramp_sq_deriv (b*q+δ)).comp q hg).div_const (2*b*(a+b))
    rw [wedge_neg ha hb (lt_of_not_ge hd).le]
    rw [show 2*ramp (b*q+δ)*b / (2*b*(a+b)) =
        ramp (b*q+δ)/(a+b) by field_simp] at h
    unfold wedgeArea
    simpa only [ if_neg hd, Function.comp_def] using h

private theorem above_deriv {a b x₀ x₁ y₀ y₁ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) (u v n s : ℝ) :
    HasDerivAt (fun t => corners (cornerArea a b u v n t) x₀ x₁ y₀ y₁)
      (aboveSlice a b u v n x₀ x₁ y₀ y₁ s) s := by
  have hc (x y : ℝ) : HasDerivAt (fun t => cornerArea a b u v n t x y)
      (wedge a b (sep a b u v n x y) (s-x-y)) s := by
    have hg := ((hasDerivAt_id' s).sub_const x).sub_const y
    simpa only [cornerArea, Function.comp_def, mul_one] using
      (wedge_deriv ha hb (sep a b u v n x y) (s-x-y)).comp s hg
  rw [← above_corners ha hb hx hy]
  exact (((hc x₀ y₀).fun_sub (hc x₁ y₀)).fun_sub (hc x₀ y₁)).fun_add (hc x₁ y₁)

theorem binArea_deriv {a b x₀ x₁ y₀ y₁ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) (u v n s : ℝ) :
    HasDerivAt (fun t => binArea a b u v n t x₀ x₁ y₀ y₁)
      (slice a b u v n x₀ x₁ y₀ y₁ s) s := by
  rw [slice_sub ha hb]
  exact (above_deriv ha hb hx hy u v n s).fun_sub (above_deriv ha hb hx hy u v (n+1) s)

/-- The primitive gives the exact area over any strip of source sums. -/
theorem integral_slice {a b x₀ x₁ y₀ y₁ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) (u v n P U : ℝ) :
    (∫ s in P..U, slice a b u v n x₀ x₁ y₀ y₁ s) =
      binArea a b u v n U x₀ x₁ y₀ y₁ - binArea a b u v n P x₀ x₁ y₀ y₁ := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => binArea_deriv ha hb hx hy u v n t)
    ((slice_continuous _ _ _ _ _ _ _ _ _).intervalIntegrable _ _)

theorem binArea_zero {a b x₀ x₁ y₀ y₁ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) (h₀ : 0 ≤ x₀+y₀) (u v n : ℝ) :
    binArea a b u v n 0 x₀ x₁ y₀ y₁ = 0 := by
  have he (m : ℝ) : corners (cornerArea a b u v m 0) x₀ x₁ y₀ y₁ = 0 := by
    unfold corners cornerArea
    rw [wedgeArea_vanish ha hb (by linarith : 0-x₀-y₀ ≤ 0),
        wedgeArea_vanish ha hb (by linarith : 0-x₁-y₀ ≤ 0),
        wedgeArea_vanish ha hb (by linarith : 0-x₀-y₁ ≤ 0),
        wedgeArea_vanish ha hb (by linarith : 0-x₁-y₁ ≤ 0)]
    ring
  rw [binArea, he, he, sub_zero]

theorem integral_slice_extend {a b u v n x₀ x₁ y₀ y₁ U U' : ℝ}
    (hu : x₁+y₁ ≤ U) (hu' : U ≤ U') :
    (∫ s in (0:ℝ)..U, slice a b u v n x₀ x₁ y₀ y₁ s) =
      ∫ s in (0:ℝ)..U', slice a b u v n x₀ x₁ y₀ y₁ s := by
  have hf := slice_continuous a b u v n x₀ x₁ y₀ y₁
  have he : (∫ s in U..U', slice a b u v n x₀ x₁ y₀ y₁ s) = 0 := by
    rw [← intervalIntegral.integral_zero (a := U) (b := U') (E := ℝ)
      (μ := MeasureTheory.volume)]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hu']
    exact fun s hs => slice_zero (hu.trans hs.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (0:ℝ) U) (hf.intervalIntegrable U U'), he, add_zero]

/-- The area under the clipped slice length, multiplied by the product of
the slopes, is the alternating sum of the four target corner primitives. -/
theorem integral_bin_transport {a b x₀ x₁ y₀ y₁ U : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) (h₀ : 0 ≤ x₀+y₀) (hU : x₁+y₁ ≤ U) (u v n : ℝ) :
    a*b*(∫ s in (0:ℝ)..U, slice a b u v n x₀ x₁ y₀ y₁ s) =
      corners (binKernel n) (affine a u x₀) (affine a u x₁)
        (affine b v y₀) (affine b v y₁) := by
  let L := ((a+b)*y₁+v-u-n)/a
  let H := ((a+b)*x₁-v+u+n+1)/b
  let V := max U (max L H)
  have hu : U ≤ V := le_max_left _ _
  have hl : (a+b)*y₁+v-u-n ≤ V*a :=
    (div_le_iff₀ ha).mp (show L ≤ V from le_max_of_le_right (le_max_left _ _))
  have hh : (a+b)*x₁-v+u+n+1 ≤ V*b :=
    (div_le_iff₀ hb).mp (show H ≤ V from le_max_of_le_right (le_max_right _ _))
  rw [integral_slice_extend hU hu, integral_slice ha hb hx hy,
    binArea_zero ha hb hx hy h₀, sub_zero]
  apply bin_transport ha hb
  intro t ht x hxf y hyf
  simp only [mem_insert, mem_singleton] at ht hxf hyf
  have ht₀ : n ≤ t := by rcases ht with rfl|rfl <;> linarith
  have ht₁ : t ≤ n+1 := by rcases ht with rfl|rfl <;> linarith
  have hex : x ≤ x₁ := by rcases hxf with rfl|rfl; exact hx; exact le_rfl
  have hey : y ≤ y₁ := by rcases hyf with rfl|rfl; exact hy; exact le_rfl
  unfold Beyond sep affine
  constructor
  · linarith only [ht₀, hl, mul_le_mul_of_nonneg_left hey (add_pos ha hb).le]
  · linarith only [ht₁, hh, mul_le_mul_of_nonneg_left hex (add_pos ha hb).le]

/-- The unclipped source slice. -/
def rawSlice (x₀ x₁ y₀ y₁ s : ℝ) :=
  ramp (min x₁ (s-y₀) - max x₀ (s-y₁))

/-- The two extreme thresholds have simple lengths if the affine images
are contained in [0,M]. It suffices to check their endpoints. -/
theorem above_extremes {a b u v x₀ x₁ y₀ y₁ M : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hx₀ : 0 ≤ affine a u x₀) (hx₁ : affine a u x₁ ≤ M)
    (hy₀ : 0 ≤ affine b v y₀) (hy₁ : affine b v y₁ ≤ M) (s : ℝ) :
    aboveSlice a b u v (-M) x₀ x₁ y₀ y₁ s = rawSlice x₀ x₁ y₀ y₁ s ∧
    aboveSlice a b u v M x₀ x₁ y₀ y₁ s = 0 := by
  let L := max x₀ (s-y₁)
  let H := min x₁ (s-y₀)
  unfold affine at hx₀ hx₁ hy₀ hy₁
  have hh : H ≤ cut a b u v (-M) s := by
    apply (le_div_iff₀ (add_pos ha hb)).mpr
    have hu := mul_le_mul_of_nonneg_left (show H ≤ x₁ from min_le_left _ _) ha.le
    have hv := mul_le_mul_of_nonneg_left (show H ≤ s-y₀ from min_le_right _ _) hb.le
    linarith only [hu,hv,hx₁,hy₀]
  have hl : cut a b u v M s ≤ L := by
    apply (div_le_iff₀ (add_pos ha hb)).mpr
    have hu := mul_le_mul_of_nonneg_left (show x₀ ≤ L from le_max_left _ _) ha.le
    have hv := mul_le_mul_of_nonneg_left (show s-y₁ ≤ L from le_max_right _ _) hb.le
    linarith only [hu,hv,hx₀,hy₁]
  unfold aboveSlice rawSlice ramp
  constructor
  · rw [min_eq_left hh]
  · exact max_eq_left (sub_nonpos.mpr (min_le_of_right_le hl))

/-- Summing all signed bins recovers the raw slice, including partial
boundary cells and the case where the slice misses the box. -/
theorem sum_slice {a b u v x₀ x₁ y₀ y₁ : ℝ} {M : ℕ}
    (ha : 0 < a) (hb : 0 < b)
    (hx₀ : 0 ≤ affine a u x₀) (hx₁ : affine a u x₁ ≤ M)
    (hy₀ : 0 ≤ affine b v y₀) (hy₁ : affine b v y₁ ≤ M) (s : ℝ) :
    (∑ n ∈ range M, (slice a b u v (n:ℝ) x₀ x₁ y₀ y₁ s +
      slice a b u v (-(n:ℝ)-1) x₀ x₁ y₀ y₁ s)) = rawSlice x₀ x₁ y₀ y₁ s := by
  let f (i : ℕ) := aboveSlice a b u v (i:ℝ) x₀ x₁ y₀ y₁ s
  let g (i : ℕ) := aboveSlice a b u v (-(i:ℝ)) x₀ x₁ y₀ y₁ s
  have he (i : ℕ) : slice a b u v (i:ℝ) x₀ x₁ y₀ y₁ s = f i - f (i+1) := by
    rw [slice_sub ha hb]
    unfold f
    rw [Nat.cast_add, Nat.cast_one]
  have he' (i : ℕ) : slice a b u v (-(i:ℝ)-1) x₀ x₁ y₀ y₁ s = g (i+1) - g i := by
    rw [slice_sub ha hb]
    unfold g
    rw [sub_add_cancel, show -((i+1:ℕ):ℝ) = -(i:ℝ)-1 by push_cast; ring]
  simp only [he, he', sum_add_distrib]
  rw [sum_range_sub' f, sum_range_sub g]
  obtain ⟨hl,hh⟩ := above_extremes ha hb hx₀ hx₁ hy₀ hy₁ s
  unfold f g
  rw [Nat.cast_zero, neg_zero, hl, hh]
  ring

/-- Integrating and summing the paired bins over any source strip. -/
theorem sum_integral_slice {a b u v x₀ x₁ y₀ y₁ : ℝ} {M : ℕ}
    (ha : 0 < a) (hb : 0 < b)
    (hx₀ : 0 ≤ affine a u x₀) (hx₁ : affine a u x₁ ≤ M)
    (hy₀ : 0 ≤ affine b v y₀) (hy₁ : affine b v y₁ ≤ M) (P U : ℝ) :
    (∑ n ∈ range M, ((∫ s in P..U, slice a b u v (n:ℝ) x₀ x₁ y₀ y₁ s) +
      (∫ s in P..U, slice a b u v (-(n:ℝ)-1) x₀ x₁ y₀ y₁ s))) =
        ∫ s in P..U, rawSlice x₀ x₁ y₀ y₁ s := by
  let f (n : ℕ) (s : ℝ) := slice a b u v (n:ℝ) x₀ x₁ y₀ y₁ s +
    slice a b u v (-(n:ℝ)-1) x₀ x₁ y₀ y₁ s
  have hc (n : ℕ) : Continuous (f n) := (slice_continuous _ _ _ _ _ _ _ _ _).add
    (slice_continuous _ _ _ _ _ _ _ _ _)
  have he : (∫ s in P..U, ∑ n ∈ range M, f n s) =
      ∫ s in P..U, rawSlice x₀ x₁ y₀ y₁ s :=
    intervalIntegral.integral_congr (fun s _ => sum_slice ha hb hx₀ hx₁ hy₀ hy₁ s)
  rw [← he, intervalIntegral.integral_finsetSum
    (fun n _ => (hc n).intervalIntegrable _ _)]
  refine sum_congr rfl fun n hn => ?_
  exact (intervalIntegral.integral_add
    ((slice_continuous _ _ _ _ _ _ _ _ _).intervalIntegrable _ _)
    ((slice_continuous _ _ _ _ _ _ _ _ _).intervalIntegrable _ _)).symm

/-- Inclusion-exclusion for a source slice without a separation cut. -/
theorem rawSlice_corners {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁)
    (s : ℝ) :
    rawSlice x₀ x₁ y₀ y₁ s =
      corners (fun x y => ramp (s-y-x)) x₀ x₁ y₀ y₁ := by
  unfold corners rawSlice
  rw [sub_add, clip₁ hx, clip₁ hx, clip₂ (show s-y₁ ≤ s-y₀ by linarith)]

private theorem above_neg_deriv (s x y : ℝ) :
    HasDerivAt (fun t => above (-t) x (-y)) (-ramp (s-y-x)) s := by
  have he : (fun t => above (-t) x (-y)) = (fun t => -(ramp (t-y-x)^2)/2) := by
    funext t
    unfold above
    rw [show -y-x- -t = t-y-x by ring]
  rw [he]
  have h := (ramp_sq_deriv (s-y-x)).comp s
    (((hasDerivAt_id' s).sub_const y).sub_const x)
  rw [show -ramp (s-y-x) = -(2*ramp (s-y-x)*1)/2 by ring]
  exact h.neg.div_const 2

/-- The area under the raw slice on a unit interval is given by the same
bin kernel after reflecting the second coordinate. -/
theorem integral_rawSlice {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁)
    (k : ℝ) :
    (∫ s in k..k+1, rawSlice x₀ x₁ y₀ y₁ s) =
      corners (binKernel (-k-1)) x₀ x₁ (-y₁) (-y₀) := by
  let f (s : ℝ) := corners (above (-s)) x₀ x₁ (-y₁) (-y₀)
  have hf (s : ℝ) : HasDerivAt f (rawSlice x₀ x₁ y₀ y₁ s) s := by
    have h := (((above_neg_deriv s x₀ y₁).fun_sub (above_neg_deriv s x₁ y₁)).fun_sub
      (above_neg_deriv s x₀ y₀)).fun_add (above_neg_deriv s x₁ y₀)
    rw [rawSlice_corners hx hy]
    have he : corners (fun x y => ramp (s-y-x)) x₀ x₁ y₀ y₁ =
        -ramp (s-y₁-x₀) - -ramp (s-y₁-x₁) - -ramp (s-y₀-x₀) + -ramp (s-y₀-x₁) := by
      unfold corners
      ring
    rw [he]
    exact h
  have hc : Continuous (rawSlice x₀ x₁ y₀ y₁) := by unfold rawSlice ramp; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hf s)
    (hc.intervalIntegrable _ _)]
  unfold f corners binKernel
  rw [sub_add_cancel, show -(k+1) = -k-1 by ring]
  ring

/-- A unit source square contributes area one half to each of two strips. -/
theorem integral_rawSlice_unit (i j k : ℕ) :
    (∫ s in (k:ℝ)..(k:ℝ)+1, rawSlice i (i+1) j (j+1) s) =
      if i+j=k ∨ i+j+1=k then (1:ℝ)/2 else 0 := by
  rw [integral_rawSlice (by linarith : (i:ℝ) ≤ i+1) (by linarith : (j:ℝ) ≤ j+1)]
  have he := unit_bin i (-((j:ℤ)+1)) (-(k:ℤ)-1)
  push_cast at he
  rw [show -((j:ℝ)+1)+1 = -j by ring] at he
  rw [he]
  split <;> split <;> first | rfl | omega

end Peng.Ramps
