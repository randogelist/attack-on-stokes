import QQRH_PartB.Spine.Interval
import QQRH_PartB.Spine.Exp

/-!
For signed arguments the algorithm computes either a positive exponential
or its reciprocal. At a zero limit both candidates tend to one, so the
sign is allowed to change arbitrarily often.
-/

namespace QQRHPrimeRootArithmetic.PartB.Enclosure
noncomputable section

open Filter
open scoped Topology

theorem expPoint_sound (l : ℕ) (hl : 0 < l) (q : ℚ) (a : Bounds)
    (ha : expPoint l q = some a) : Encloses a (Real.exp (q : ℝ)) := by
  by_cases h : q < 0
  · cases he : expNonneg l (-q) with
    | none => simp [expPoint, h, he] at ha
    | some b =>
      have hb := expNonneg_sound l hl (-q) (neg_nonneg.mpr h.le) b he
      have hd : divide (point 1) b = some a := by
        simpa [expPoint, h, he] using ha
      have hone : Encloses (point 1) (1 : ℝ) := by simp [Encloses, point]
      simpa only [Rat.cast_neg, Real.exp_neg, one_div, inv_inv] using
        divide_sound hone hb hd
  · exact expNonneg_sound l hl q (le_of_not_gt h) a (by simpa [expPoint, h] using ha)

private theorem expSwitch {q : ℕ → ℚ} {z : ℝ} {a b : ℕ → ℝ}
    (ht : Tendsto (fun l => (q l : ℝ)) atTop (𝓝 z))
    (ha : Tendsto a atTop (𝓝 (Real.exp |z|)))
    (hb : Tendsto b atTop (𝓝 (1 / Real.exp |z|))) :
    Tendsto (fun l => if q l < 0 then b l else a l) atTop (𝓝 (Real.exp z)) := by
  rcases lt_trichotomy z 0 with hz | hz | hz
  · rw [abs_of_neg hz, Real.exp_neg, one_div, inv_inv] at hb
    refine hb.congr' ?_
    filter_upwards [ht.eventually (gt_mem_nhds hz)] with l hl
    have hq : q l < 0 := by exact_mod_cast (show (q l : ℝ) < 0 from hl)
    exact (if_pos hq).symm
  · subst z
    simp only [abs_zero, Real.exp_zero, div_one] at ha hb ⊢
    exact hb.if' (p := fun l => q l < 0) ha
  · rw [abs_of_pos hz] at ha
    refine ha.congr' ?_
    filter_upwards [ht.eventually (lt_mem_nhds hz)] with l hl
    have hq : 0 < q l := by exact_mod_cast (show 0 < (q l : ℝ) from hl)
    exact (if_neg (not_lt.mpr hq.le)).symm

theorem expPoint_limit (q : ℕ → ℚ) (z : ℝ)
    (ht : Tendsto (fun l => (q l : ℝ)) atTop (𝓝 z)) :
    ∃ a : ℕ → Bounds, (∀ᶠ l in atTop, expPoint l (q l) = some (a l)) ∧
      Ends a (Real.exp z) := by
  have ht' : Tendsto (fun l => ((|q l| : ℚ) : ℝ)) atTop (𝓝 |z|) := by
    simpa only [Rat.cast_abs] using ht.abs
  obtain ⟨a, ha, hlo, hhi⟩ :=
    expNonneg_limit (fun l => |q l|) |z| (fun l => abs_nonneg _) ht'
  have hone : Ends (fun _ => point 1) (1 : ℝ) := by
    simp only [Ends, point, Rat.cast_one]
    exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
  have hends : Ends a (Real.exp |z|) := ⟨hlo, hhi⟩
  obtain ⟨b, hb, hb'⟩ := divide_limit hone hends (Real.exp_pos _)
  let w : ℕ → Bounds := fun l => if q l < 0 then b l else a l
  refine ⟨w, ?_, ?_⟩
  · filter_upwards [ha, hb] with l he hd
    by_cases h : q l < 0
    · rw [abs_of_neg h] at he
      simpa [w, expPoint, h, he] using hd
    · rw [abs_of_nonneg (le_of_not_gt h)] at he
      simp [w, expPoint, h, he]
  · constructor
    · refine (expSwitch ht hlo hb'.1).congr' (Eventually.of_forall fun l => ?_)
      dsimp only [w]
      split <;> rfl
    · refine (expSwitch ht hhi hb'.2).congr' (Eventually.of_forall fun l => ?_)
      dsimp only [w]
      split <;> rfl

theorem expPointTracks (z : ℚ) :
    Tracks (fun l => expPoint l z) (Real.exp (z : ℝ)) := by
  constructor
  · exact fun l hl a ha => expPoint_sound l hl z a ha
  · exact expPoint_limit (fun _ => z) (z : ℝ) tendsto_const_nhds

theorem Tracks.exp {f : ℕ → Option Bounds} {x : ℝ} (hf : Tracks f x) :
    Tracks (fun l => (f l).bind (expBounds l)) (Real.exp x) := by
  refine hf.lift expBounds ?_ ?_
  · intro l hl u v hu hv
    cases ha : expPoint l u.lo with
    | none => simp [expBounds, ha] at hv
    | some a =>
      cases hb : expPoint l u.hi with
      | none => simp [expBounds, ha, hb] at hv
      | some b =>
        have hv' : (⟨a.lo, b.hi⟩ : Bounds) = v := by
          simpa [expBounds, ha, hb] using hv
        subst v
        exact ⟨(expPoint_sound l hl u.lo a ha).1.trans (Real.exp_le_exp.mpr hu.1),
          (Real.exp_le_exp.mpr hu.2).trans (expPoint_sound l hl u.hi b hb).2⟩
  · intro u hu
    obtain ⟨a, ha, ha'⟩ := expPoint_limit (fun l => (u l).lo) x hu.1
    obtain ⟨b, hb, hb'⟩ := expPoint_limit (fun l => (u l).hi) x hu.2
    refine ⟨fun l => ⟨(a l).lo, (b l).hi⟩, ?_, ha'.1, hb'.2⟩
    filter_upwards [ha, hb] with l hlo hhi
    simp [expBounds, hlo, hhi]

end
end QQRHPrimeRootArithmetic.PartB.Enclosure
