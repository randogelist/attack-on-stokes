import GL2FixedGap.Spine.Rows.T1_10
import GL2FixedGap.Spine.Rows.T1_8
import GL2FixedGap.Spine.Rows.T1_6
import GL2FixedGap.Spine.Rows.T1_5
import GL2FixedGap.Spine.Rows.T1_4
import GL2FixedGap.Spine.Rows.T1_3
import GL2FixedGap.Spine.Rows.T3_8
import GL2FixedGap.Spine.Rows.T2_5
import GL2FixedGap.Spine.Rows.T12_25
import GL2FixedGap.Spine.Rows.T1_2
import GL2FixedGap.Spine.Rows.T3_5
import GL2FixedGap.Spine.Rows.T5_8
import GL2FixedGap.Spine.Rows.T2_3
import GL2FixedGap.Spine.Rows.T7_10
import GL2FixedGap.Spine.Rows.T3_4
import GL2FixedGap.Spine.Rows.D1_10
import GL2FixedGap.Spine.Rows.D1_8
import GL2FixedGap.Spine.Rows.D1_6
import GL2FixedGap.Spine.Rows.D1_5
import GL2FixedGap.Spine.Rows.D1_4
import GL2FixedGap.Spine.Rows.D1_3
import GL2FixedGap.Spine.Rows.D3_8
import GL2FixedGap.Spine.Rows.D2_5
import GL2FixedGap.Spine.Rows.D12_25
import GL2FixedGap.Spine.Rows.D1_2
import GL2FixedGap.Spine.Rows.D3_5
import GL2FixedGap.Spine.Rows.D5_8

/-! The two finite relations index every positive-gap bound in the paper. -/
set_option autoImplicit false
noncomputable section
namespace GL2FixedGap

inductive TotalRow : ℝ → ℝ → Prop where
  | gap1_10 : TotalRow (1 / 10) (1060757 / 4000000)
  | gap1_8 : TotalRow (1 / 8) (1045246 / 4000000)
  | gap1_6 : TotalRow (1 / 6) (1011700 / 4000000)
  | gap1_5 : TotalRow (1 / 5) (977899 / 4000000)
  | gap1_4 : TotalRow (1 / 4) (915610 / 4000000)
  | gap1_3 : TotalRow (1 / 3) (781500 / 4000000)
  | gap3_8 : TotalRow (3 / 8) (716032 / 4000000)
  | gap2_5 : TotalRow (2 / 5) (687023 / 4000000)
  | gap12_25 : TotalRow (12 / 25) (579516 / 4000000)
  | gap1_2 : TotalRow (1 / 2) (548373 / 4000000)
  | gap3_5 : TotalRow (3 / 5) (360810 / 4000000)
  | gap5_8 : TotalRow (5 / 8) (305292 / 4000000)
  | gap2_3 : TotalRow (2 / 3) (205587 / 4000000)
  | gap7_10 : TotalRow (7 / 10) (121072 / 4000000)
  | gap3_4 : TotalRow (3 / 4) (510 / 4000000)

set_option maxHeartbeats 1400000 in
theorem TotalRow.spec {t c : ℝ} (h : TotalRow t c) :
    0 ≤ t ∧ t < 1 ∧ c ≤ 2/5 ∧ TotalProof t c := by
  cases h with
  | gap1_10 => exact ⟨by norm_num, by norm_num, by norm_num, Rows.T1_10.certifiedRow⟩
  | gap1_8 => exact ⟨by norm_num, by norm_num, by norm_num, Rows.T1_8.certifiedRow⟩
  | gap1_6 => exact ⟨by norm_num, by norm_num, by norm_num, Rows.T1_6.certifiedRow⟩
  | gap1_5 => exact ⟨by norm_num, by norm_num, by norm_num, Rows.T1_5.certifiedRow⟩
  | gap1_4 => exact ⟨by norm_num, by norm_num, by norm_num, Rows.T1_4.certifiedRow⟩
  | gap1_3 => exact ⟨by norm_num, by norm_num, by norm_num, Rows.T1_3.certifiedRow⟩
  | gap3_8 => exact ⟨by norm_num, by norm_num, by norm_num, Rows.T3_8.certifiedRow⟩
  | gap2_5 => exact ⟨by norm_num, by norm_num, by norm_num, Rows.T2_5.certifiedRow⟩
  | gap12_25 => exact ⟨by norm_num, by norm_num, by norm_num, Rows.T12_25.certifiedRow⟩
  | gap1_2 => exact ⟨by norm_num, by norm_num, by norm_num, Rows.T1_2.certifiedRow⟩
  | gap3_5 => exact ⟨by norm_num, by norm_num, by norm_num, Rows.T3_5.certifiedRow⟩
  | gap5_8 => exact ⟨by norm_num, by norm_num, by norm_num, Rows.T5_8.certifiedRow⟩
  | gap2_3 => exact ⟨by norm_num, by norm_num, by norm_num, Rows.T2_3.certifiedRow⟩
  | gap7_10 => exact ⟨by norm_num, by norm_num, by norm_num, Rows.T7_10.certifiedRow⟩
  | gap3_4 => exact ⟨by norm_num, by norm_num, by norm_num, Rows.T3_4.certifiedRow⟩

inductive DirRow : ℝ → ℝ → Prop where
  | gap1_10 : DirRow (1 / 10) (101075 / 1000000)
  | gap1_8 : DirRow (1 / 8) (92496 / 1000000)
  | gap1_6 : DirRow (1 / 6) (80668 / 1000000)
  | gap1_5 : DirRow (1 / 5) (72489 / 1000000)
  | gap1_4 : DirRow (1 / 4) (60741 / 1000000)
  | gap1_3 : DirRow (1 / 3) (42066 / 1000000)
  | gap3_8 : DirRow (3 / 8) (33275 / 1000000)
  | gap2_5 : DirRow (2 / 5) (28247 / 1000000)
  | gap12_25 : DirRow (12 / 25) (13815 / 1000000)
  | gap1_2 : DirRow (1 / 2) (10698 / 1000000)
  | gap3_5 : DirRow (3 / 5) (586 / 1000000)
  | gap5_8 : DirRow (5 / 8) (43 / 1000000)

set_option maxHeartbeats 1400000 in
theorem DirRow.spec {t c : ℝ} (h : DirRow t c) :
    0 ≤ t ∧ t < 1 ∧ c ≤ 1/5 ∧ DirProof t c := by
  cases h with
  | gap1_10 => exact ⟨by norm_num, by norm_num, by norm_num, Rows.D1_10.certifiedRow⟩
  | gap1_8 => exact ⟨by norm_num, by norm_num, by norm_num, Rows.D1_8.certifiedRow⟩
  | gap1_6 => exact ⟨by norm_num, by norm_num, by norm_num, Rows.D1_6.certifiedRow⟩
  | gap1_5 => exact ⟨by norm_num, by norm_num, by norm_num, Rows.D1_5.certifiedRow⟩
  | gap1_4 => exact ⟨by norm_num, by norm_num, by norm_num, Rows.D1_4.certifiedRow⟩
  | gap1_3 => exact ⟨by norm_num, by norm_num, by norm_num, Rows.D1_3.certifiedRow⟩
  | gap3_8 => exact ⟨by norm_num, by norm_num, by norm_num, Rows.D3_8.certifiedRow⟩
  | gap2_5 => exact ⟨by norm_num, by norm_num, by norm_num, Rows.D2_5.certifiedRow⟩
  | gap12_25 => exact ⟨by norm_num, by norm_num, by norm_num, Rows.D12_25.certifiedRow⟩
  | gap1_2 => exact ⟨by norm_num, by norm_num, by norm_num, Rows.D1_2.certifiedRow⟩
  | gap3_5 => exact ⟨by norm_num, by norm_num, by norm_num, Rows.D3_5.certifiedRow⟩
  | gap5_8 => exact ⟨by norm_num, by norm_num, by norm_num, Rows.D5_8.certifiedRow⟩

end GL2FixedGap
end
