import GL2FixedGap.Spine.Defs

/-! BX01. Coincident fourth rows give either a tie or a unit gap
in the unsquared absolute values, at every prime power. -/

set_option autoImplicit false
noncomputable section
namespace GL2FixedGap
open GL2Improvement Filter
open scoped Topology Classical

variable {ι : Type*} {M : ℝ → (ι → ℝ) →ₗ[ℝ] ℝ}
  {x y : ι → ℝ} {s : Prop} {t : ℝ}

theorem total_unit (t : ℝ) (x y : ι → ℝ) :
    InUnit (fun i => totalHit t (x i) (y i)) := by
  intro i
  by_cases h : t < |Real.sqrt (x i) - Real.sqrt (y i)| <;> simp [totalHit, h]

theorem dir_unit (t : ℝ) (x y : ι → ℝ) :
    InUnit (fun i => dirHit t (x i) (y i)) := by
  intro i
  by_cases h : t < Real.sqrt (x i) - Real.sqrt (y i) <;> simp [dirHit, h]

private theorem root_gap_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hlt : a < b)
    (hs : a + b = 3) (hp : a * b = 1) : Real.sqrt b - Real.sqrt a = 1 := by
  have hm : Real.sqrt a * Real.sqrt b = 1 := by
    rw [← Real.sqrt_mul ha, hp, Real.sqrt_one]
  have hsq : (Real.sqrt b - Real.sqrt a) ^ 2 = 1 := by
    nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb, hs, hm]
  have he : (Real.sqrt b - Real.sqrt a - 1) * (Real.sqrt b - Real.sqrt a + 1) = 0 := by
    linear_combination hsq
  have hpos : 0 < Real.sqrt b - Real.sqrt a + 1 :=
    add_pos_of_nonneg_of_pos (sub_nonneg.mpr (Real.sqrt_le_sqrt hlt.le)) zero_lt_one
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hpos.ne')

/-- The factor drops to zero at the strict threshold t = 1. -/
theorem equal_hits (H : TraceLaws x y s) (hs : s) (ht : 0 ≤ t) (i : ι) :
    totalHit t (x i) (y i) = (if t < 1 then (1 : ℝ) else 0) * mismatch (x i) (y i) ∧
    dirHit t (x i) (y i) = (if t < 1 then (1 : ℝ) else 0) * greater (x i) (y i) ∧
    dirHit t (y i) (x i) = (if t < 1 then (1 : ℝ) else 0) * greater (y i) (x i) := by
  have hneg : ¬ t < -1 := by linarith only [ht]
  rcases lt_trichotomy (x i) (y i) with h | h | h
  · have e := double_gap (H.equal hs i) (H.at_double hs i) h.ne
    have hu := root_gap_one (H.left i) (H.right i) h e.1 e.2.1
    have hv : Real.sqrt (x i) - Real.sqrt (y i) = -1 := by linarith only [hu]
    simp [totalHit, dirHit, mismatch, greater, h.ne, h, h.not_gt, hu, hv, hneg]
  · simp [totalHit, dirHit, mismatch, greater, h, not_lt.mpr ht]
  · have e := double_gap (H.equal hs i) (H.at_double hs i) h.ne'
    have hu := root_gap_one (H.right i) (H.left i) h
      ((add_comm _ _).trans e.1) ((mul_comm _ _).trans e.2.1)
    have hv : Real.sqrt (y i) - Real.sqrt (x i) = -1 := by linarith only [hu]
    simp [totalHit, dirHit, mismatch, greater, h.ne', h, h.not_gt, hu, hv, hneg]

theorem BX01_equal (H : TraceLaws x y s) (G : GramAt M x y s) (hs : s) (ht : 0 ≤ t) :
    Moment M (fun i => totalHit t (x i) (y i)) (if t < 1 then 2/5 else 0) ∧
    Moment M (fun i => dirHit t (x i) (y i)) (if t < 1 then 1/5 else 0) ∧
    Moment M (fun i => dirHit t (y i) (x i)) (if t < 1 then 1/5 else 0) := by
  obtain ⟨hd,hf,hr⟩ := GL2Improvement.BX03 H G hs
  let c : ℝ := if t < 1 then (1 : ℝ) else 0
  refine ⟨(hd.scale c).changeRow (fun i => (equal_hits H hs ht i).1.symm) ?_,
    (hf.scale c).changeRow (fun i => (equal_hits H hs ht i).2.1.symm) ?_,
    (hr.scale c).changeRow (fun i => (equal_hits H hs ht i).2.2.symm) ?_⟩
  all_goals by_cases h : t < 1 <;> simp [c, h]

end GL2FixedGap
end
