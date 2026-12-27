import MMSMPhysical.CXCore.Spine.Atlas
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Topology.Order.AtTopBotIxx

/-!
Strict survival at real horizons for the original physical lifetime.
The atlas identifies the open survival event, including at a possible
terminal time. The probability limit at zero uses only positive lifetime.
-/
noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace MMSMPhysical.RestartGrid
open CXCore

variable {i : MMSM.Case} {ν : MMSM.RealViscosity}

def alive (F : Flow i ν) (t : ℝ) : Set (Data i) :=
  {a | ENNReal.ofReal t < F.lifetime a}

variable (F : Flow i ν) (A : CXCore.Atlas F) (hr : CXCore.CriticalRestart F)

theorem alive_antitone : Antitone (alive F) := by
  intro r s hrs a ha
  exact (ENNReal.ofReal_le_ofReal hrs).trans_lt ha

theorem alive_nonpos (t : ℝ) (ht : t ≤ 0) : alive F t = univ := by
  apply eq_univ_of_forall
  intro a
  change ENNReal.ofReal t < F.lifetime a
  rw [ENNReal.ofReal_of_nonpos ht]
  exact F.positive a

/-- If the lifetime ends by the slab horizon, every active time of
every integer window lies inside the slab. Its cost bounds the action. -/
private theorem finite_of_terminal_hit (t : ℝ) (ht : 0 < t) (n : ℕ)
    {a : Data i} {x : (A.slab t).stokes.B.X} (hx : (A.slab t).stokes.Hit a x)
    (hend : F.lifetime a ≤ ENNReal.ofReal t) :
    F.evolution.action ν n a ≠ ∞ := by
  classical
  unfold Evolution.action
  apply ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (pow_ne_zero 3
    (ENNReal.ofReal_ne_zero_iff.mpr ν.property)))
  refine ne_top_of_le_ne_top (A.cost t ht x) (lintegral_mono ?_)
  intro s
  change (if F.evolution.active n a s then F.evolution.criticalNorm a s ^ 4 else 0) ≤
    slabDensity (A.slab t).stokes t x s
  by_cases hs : F.evolution.active n a s
  · have hst : s < t :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs.1).mp (hs.2.2.trans_le hend)
    have hs' : 0 ≤ s ∧ s < t := ⟨hs.1, hst⟩
    have read := A.overlap (h := t) hx ⟨s, hs.1⟩ hst hs.2.2
    have hv : ((A.slab t).stokes.read x ⟨s, hs.1⟩).1 = F.velocity a s :=
      congrArg Prod.fst read
    unfold slabDensity
    simp only [if_pos hs, dif_pos hs', F.critical_fourth, hv, le_refl]
  · rw [if_neg hs]
    exact bot_le

include A hr in
theorem alive_eq_range (t : ℝ) (ht : 0 < t) :
    alive F t = (A.slab t).stokes.E ⁻¹' range (A.slab t).stokes.residual := by
  ext a
  constructor
  · intro ha
    obtain ⟨x, hx, _⟩ := A.encode a t ht ha
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    change ENNReal.ofReal t < F.lifetime a
    by_contra h
    have hend := le_of_not_gt h
    obtain ⟨n, hn⟩ := exists_nat_gt t
    have hle : ENNReal.ofReal t ≤ ((n + 1 : ℕ) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (hn.le.trans (Nat.cast_le.mpr (Nat.le_succ n)))
    have hf := finite_of_terminal_hit F A t ht n (a := a) (x := x) hx hend
    have hs : ((n + 1 : ℕ) : ℝ≥0∞) < F.lifetime a :=
      (restart_calibrated F hr n a).mp hf
    exact h (hle.trans_lt hs)

include A hr in
theorem open_alive (t : ℝ) : IsOpen (alive F t) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [alive_nonpos F t ht]
    exact isOpen_univ
  · rw [alive_eq_range F A hr t ht]
    exact (A.slab t).stokes.open_range.preimage (A.slab t).stokes.E.continuous

include A hr in
theorem zero_alive (t : ℝ) : (0 : Data i) ∈ alive F t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [alive_nonpos F t ht]
    exact mem_univ _
  · rw [alive_eq_range F A hr t ht]
    refine ⟨0, ?_⟩
    simp [Stokes.residual]

include A hr in
theorem positive_mass (L : FixedLaw (Data i)) (t : ℝ) : 0 < L.μ (alive F t) := by
  letI : L.μ.IsOpenPosMeasure := L.support
  exact (open_alive F A hr t).measure_pos L.μ ⟨0, zero_alive F A hr t⟩

/-- Strict survival is right-continuous in probability even if the
lifetime distribution has atoms. -/
theorem mass_right (L : FixedLaw (Data i)) (t : ℝ) :
    Tendsto (fun r : ℝ => L.μ (alive F r)) (𝓝[>] t) (𝓝 (L.μ (alive F t))) := by
  let B : Ioi t → Set (Data i) := fun r => alive F r.val
  have hB : Antitone B := by
    intro r s hrs
    exact alive_antitone F (show r.val ≤ s.val from hrs)
  have hu : (⋃ r, B r) = alive F t := by
    apply Subset.antisymm
    · exact iUnion_subset fun r => alive_antitone F (show t < r.val from r.property).le
    · intro a ha
      obtain ⟨r, _, htr, hra⟩ := ENNReal.lt_iff_exists_real_btwn.mp
        (show ENNReal.ofReal t < F.lifetime a from ha)
      have hlt : t < r := lt_of_not_ge fun h => htr.not_ge (ENNReal.ofReal_le_ofReal h)
      exact mem_iUnion.mpr ⟨⟨r, hlt⟩, hra⟩
  haveI : (atBot : Filter (Ioi t)).IsCountablyGenerated := by
    rw [← comap_coe_Ioi_nhdsGT t (.of_dense t)]
    infer_instance
  have h := tendsto_measure_iUnion_atBot (μ := L.μ) hB
  rw [hu] at h
  rw [← map_coe_Ioi_atBot t (.of_dense t), tendsto_map'_iff]
  exact h

theorem mass_at_zero (L : FixedLaw (Data i)) :
    Tendsto (fun r : ℝ => L.μ (alive F r)) (𝓝[>] 0) (𝓝 1) := by
  letI : IsProbabilityMeasure L.μ := L.prob
  have h := mass_right F L 0
  rw [alive_nonpos F 0 le_rfl, measure_univ] at h
  exact h

end MMSMPhysical.RestartGrid
end
