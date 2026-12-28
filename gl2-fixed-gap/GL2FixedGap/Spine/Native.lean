import GL2FixedGap.Spine.Minorants
import GL2FixedGap.Spine.Hand
import GL2FixedGap.Spine.Transfer

/-! No pole, transfer or counting assumptions in addition to the native record. -/
set_option autoImplicit false
noncomputable section
namespace GL2FixedGap
open GL2Improvement GL2Improvement.Native GL2PairingData Filter
open scoped Topology

universe u
variable {K : Type u} [Field K] [NumberField K] (D : GL2Mismatch.Pair K)
  {s : Prop} {a b t c : ℝ}

theorem native_total (h : NativePD D s) (ha : 0 ≤ a) (hab : a < b) (k : Bool)
    (ht : 0 ≤ t) (ht1 : t < 1) (hc : c ≤ 2/5) (proofRow : TotalProof t c) :
    c ≤ liminf (totalCount D k a b t) atTop := by
  by_cases hs : s
  · have hd := (equal_limits D h hs ha hab k ht ht1).1
    exact hc.trans hd.liminf_eq.symm.le
  have he : s = False := propext (iff_false_intro hs)
  subst s
  refine total_lower D (t := t) (c := c) h ha hab k ?_
  obtain ⟨A⟩ := h
  have H := traceLaws D A
  exact GL2FixedGap.BX03 proofRow (BX04_table (A.gram.interval ha hab))
    ((places D).interval_positive hab) H.left H.right

theorem native_directions (h : NativePD D s) (ha : 0 ≤ a) (hab : a < b) (k : Bool)
    (ht : 0 ≤ t) (ht1 : t < 1) (hc : c ≤ 1/5) (proofRow : DirProof t c) :
    c ≤ liminf (forwardCount D k a b t) atTop ∧
    c ≤ liminf (reverseCount D k a b t) atTop := by
  by_cases hs : s
  · obtain ⟨_,hf,hr⟩ := equal_limits D h hs ha hab k ht ht1
    exact ⟨hc.trans hf.liminf_eq.symm.le, hc.trans hr.liminf_eq.symm.le⟩
  have he : s = False := propext (iff_false_intro hs)
  subst s
  obtain ⟨A⟩ := h
  have H := traceLaws D A
  have G := A.gram.interval ha hab
  have T := GL2FixedGap.BX01 G
  have P := (places D).interval_positive hab
  have mix : Moment (gapMean D a b) (fun i => x D i ^ 2 * y D i ^ 2) 4 := by
    apply (BX04_table G).p2.changeRow
    · intro i
      unfold prod
      ring
    · rfl
  have rev : Moment (gapMean D a b) (fun i => y D i ^ 2 * x D i ^ 2) 4 :=
    mix.changeRow (fun _ => mul_comm _ _) rfl
  exact ⟨forward_lower D (s := False) (t := t) (c := c) ⟨A⟩ ha hab k
      (GL2FixedGap.BX04 proofRow T mix P H.left H.right),
    reverse_lower D (s := False) (t := t) (c := c) ⟨A⟩ ha hab k
      (GL2FixedGap.BX04 proofRow T.swap rev P H.right H.left)⟩

theorem native_hand (h : NativePD D s) (hs : ¬s)
    (ha : 0 ≤ a) (hab : a < b) (k : Bool) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    handBound t ≤ liminf (totalCount D k a b t) atTop := by
  have he : s = False := propext (iff_false_intro hs)
  subst s
  refine total_lower D (t := t) (c := handBound t) h ha hab k ?_
  obtain ⟨A⟩ := h
  have H := traceLaws D A
  exact BX02_total (BX04_table (A.gram.interval ha hab))
    ((places D).interval_positive hab) H.left H.right ht ht1

theorem native_hand_both (h : NativePD D s) (ha : 0 ≤ a) (hab : a < b) (k : Bool) :
    1/54 ≤ liminf (forwardCount D k a b (3/8)) atTop ∧
    1/54 ≤ liminf (reverseCount D k a b (3/8)) atTop := by
  obtain ⟨A⟩ := h
  have H := traceLaws D A
  have T := GL2FixedGap.BX01 (A.gram.interval ha hab)
  have P := (places D).interval_positive hab
  exact ⟨forward_lower D (s := s) (t := 3/8) (c := 1/54) ⟨A⟩ ha hab k (BX02_direction T P H.left H.right),
    reverse_lower D (s := s) (t := 3/8) (c := 1/54) ⟨A⟩ ha hab k (BX02_direction T.swap P H.right H.left)⟩

private theorem joint_unit {ι : Type*} (f g : ι → ℝ) :
    InUnit (fun i => jointHit (f i) (g i)) := by
  intro i
  by_cases h : 1 < f i - g i ∧ 3/8 < Real.sqrt (f i) - Real.sqrt (g i) <;>
    simp [jointHit, h]

/-- Both strict gaps hold on the same set, including when k selects degree one.
The displayed trace rows are evaluated only at first powers by proportion. -/
theorem native_joint (h : NativePD D s) (ha : 0 ≤ a) (hab : a < b) (k : Bool) :
    1/54 ≤ liminf ((places D).proportion k a b
      (fun i => jointHit (x D i) (y D i))) atTop ∧
    1/54 ≤ liminf ((places D).proportion k a b
      (fun i => jointHit (y D i) (x D i))) atTop := by
  obtain ⟨A⟩ := h
  have H := traceLaws D A
  have T := GL2FixedGap.BX01 (A.gram.interval ha hab)
  have P := (places D).interval_positive hab
  constructor
  · exact GL2FixedGap.BX05 (places D) A.gram (powerBound D) ha hab k
      (joint_unit (x D) (y D)) (BX02_joint T P H.left H.right)
  · exact GL2FixedGap.BX05 (places D) A.gram (powerBound D) ha hab k
      (joint_unit (y D) (x D)) (BX02_joint T.swap P H.right H.left)

end GL2FixedGap
end
