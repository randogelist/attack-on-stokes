import EmporerGRH.Spine.Residual

/-! After the character rows have been discharged, one monotone row
remains. This gives eventual equality of the whole matrix orbit,
including the exact first-hit criterion. -/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.HerglotzDynamics.Cross.Next.Dirichlet
open TheEndOfRH Filter
open scoped Classical

def alarm : Model := chart (binaryCube (frozen (singletonBit 0)))

theorem alarm_bound : 1 ≤ sample alarm := by
  rw [alarm, sample_binary]
  have hb : frozen (singletonBit 0) (Nat.pair 0 0) = true := by
    simp [frozen, singletonBit]
  have he := (reading_summable (frozen (singletonBit 0))).le_tsum (Nat.pair 0 0) (by
    intro i _
    split
    · unfold digitWeight
      positivity
    · exact le_rfl)
  rw [if_pos hb] at he
  exact le_trans (by norm_num [digitWeight, Nat.pair]) he

theorem root_iff_site (F : RHFamilyData) (t : ℕ) :
    root F ↔ sample (shift^[t] (origin (residualCert F).location.rows)) = 0 :=
  (residual_line F).trans (line_iff_site _ (residualCert F).rows_mono t)

/-- At time t, the entire matrix has already reached the same fixed
alarm precisely when row zero has fired by t+1. -/
theorem alarm_iff (F : RHFamilyData) (t : ℕ) :
    shift^[t] (origin (residualCert F).location.rows) = alarm ↔
      ∃ z, remaining F z ∧ |z.im| < (↑(t+1 : ℕ) : ℝ) * |z.re - 1/2| := by
  let D := (residualCert F).location
  have hc : D.rows 0 (t+1) = true ↔ D.slope (t+1) := by
    simp [LocationData.rows]
  rw [shifted_frame]
  change chart (binaryCube (frame D.rows t)) = chart (binaryCube (frozen (singletonBit 0))) ↔
    D.slope (t+1)
  rw [← hc]
  constructor
  · intro h
    have e := sample_separates (x := frame D.rows t) (y := frozen (singletonBit 0))
      (congrArg sample h)
    simpa [frame, frozen, singletonBit] using congrFun e (Nat.pair 0 0)
  · intro h
    have eq : frame D.rows t = frozen (singletonBit 0) := by
      funext n
      unfold frame frozen
      cases hj : (Nat.unpair n).2 with
      | zero =>
        have hm : D.rows 0 ((Nat.unpair n).1 + t + 1) = true :=
          (residualCert F).rows_mono 0 (t+1) _ (by omega) h
        simpa [singletonBit] using hm
      | succ j =>
        have hm : D.rows (j+1) ((Nat.unpair n).1 + t + 1) = false :=
          residual_rows F j _
        simpa [singletonBit] using hm
    rw [eq]

theorem root_orbit (F : RHFamilyData) :
    (root F → ∀ t : ℕ, shift^[t] (origin (residualCert F).location.rows) = basePoint) ∧
    (¬ root F → ∀ᶠ t : ℕ in atTop, shift^[t] (origin (residualCert F).location.rows) = alarm) := by
  constructor
  · intro hr t
    have h := (residual_line F).mp hr
    have hb := (frame_blank (residualCert F).rows_mono
      (residualCert F).location.stabilizes t).mpr ((residualCert F).location.flags_iff.mp h)
    rw [shifted_frame, show frame (residualCert F).location.rows t = fun _ => false from
      funext hb]
    rfl
  · intro hr
    have h : (residualCert F).location.grandFailure := by
      by_contra hn
      apply hr
      apply (root_iff_remaining F).mpr
      intro z hz
      by_contra he
      exact hn ⟨z,hz,he⟩
    obtain ⟨k,hk⟩ := eventually_atTop.mp ((residualCert F).location.slope_eventual h)
    filter_upwards [eventually_ge_atTop k] with t ht
    exact (alarm_iff F t).mpr (hk (t+1) (by omega))

theorem root_iff_eventual_small (F : RHFamilyData) :
    root F ↔ ∀ᶠ t : ℕ in atTop,
      sample (shift^[t] (origin (residualCert F).location.rows)) < 1 := by
  constructor
  · intro h
    exact Eventually.of_forall fun t => ((root_iff_site F t).mp h).trans_lt zero_lt_one
  · intro h
    by_contra hn
    obtain ⟨t,ht,he⟩ := (h.and ((root_orbit F).2 hn)).exists
    rw [he] at ht
    exact alarm_bound.not_gt ht

#print axioms alarm_bound
#print axioms alarm_iff
#print axioms root_iff_site
#print axioms root_orbit
#print axioms root_iff_eventual_small

end EmporerAllDimensions.HerglotzDynamics.Cross.Next.Dirichlet
end
