
import Spine.Bridges.StokesBand
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace AttackOnStokes.Bridges.TimePartition

open MeasureTheory Set
open scoped Interval
noncomputable section

/-- Partition an actual nonnegative time action into exactly m cells.
The cutpoints are chosen in the original physical interval. -/
structure Mesh (T : ℝ) (m : ℕ) where
  cut : Fin (m+1) → ℝ
  start : cut 0 = 0
  stop : cut (Fin.last m) = T
  strict : StrictMono cut

private theorem quantiles {T : ℝ} (hT : 0 < T) {m : ℕ} (hm : 0 < m)
    (F : ℝ → ℝ) (hc : ContinuousOn F (Icc 0 T)) (hmono : MonotoneOn F (Icc 0 T))
    (hzero : F 0 = 0) (hpos : 0 < F T) :
    ∃ mesh : Mesh T m, ∀ i, F (mesh.cut i) = (i:ℕ) * (F T / m) := by
  let L := F T / m
  have hp : 0 < L := div_pos hpos (by exact_mod_cast hm)
  have last : (m:ℝ)*L = F T := by dsimp [L]; field_simp
  have hit (i : Fin (m+1)) : ∃ t ∈ Icc 0 T, F t = (i:ℕ)*L := by
    apply intermediate_value_Icc hT.le hc
    constructor
    · rw [hzero]; positivity
    · have ii : (i:ℕ) ≤ m := Nat.lt_succ_iff.mp i.isLt
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast ii) hp.le).trans_eq last
  choose t inside action using hit
  let cut (i : Fin (m+1)) := if i=0 then 0 else if i=Fin.last m then T else t i
  have z : cut 0 = 0 := by simp [cut]
  have e : cut (Fin.last m) = T := by
    have ne : Fin.last m ≠ 0 := by intro hh; have := congrArg Fin.val hh; simp at this; omega
    simp [cut,ne]
  have inside' (i : Fin (m+1)) : cut i ∈ Icc 0 T := by
    unfold cut; split
    · exact left_mem_Icc.mpr hT.le
    · split
      · exact right_mem_Icc.mpr hT.le
      · exact inside i
  have act (i : Fin (m+1)) : F (cut i) = (i:ℕ)*L := by
    by_cases hz : i=0
    · subst i; rw [z,hzero]; simp
    by_cases he : i=Fin.last m
    · subst i; rw [e]; exact last.symm
    simpa [cut,hz,he] using action i
  refine ⟨⟨cut,z,e,?_⟩,act⟩
  intro i j hij
  by_contra! h
  have h' := hmono (inside' j) (inside' i) h
  rw [act,act] at h'
  exact (not_le_of_gt (mul_lt_mul_of_pos_right (by exact_mod_cast hij : ((i:ℕ):ℝ) < ((j:ℕ):ℝ)) hp)) h'

/-- The fourth-power density (or any nonnegative integrable density)
admits equal-action cuts even when it vanishes on an interval. -/
theorem equalAction {T : ℝ} (hT : 0 < T) {m : ℕ} (hm : 0 < m)
    (w : ℝ → ℝ) (hi : IntervalIntegrable w volume 0 T) (positive : ∀ t, 0 ≤ w t) :
    ∃ mesh : Mesh T m, ∀ i : Fin m,
      (∫ t in mesh.cut i.castSucc..mesh.cut i.succ, w t) = (∫ t in 0..T, w t)/m := by
  let F (t : ℝ) := ∫ r in 0..t, w r
  have F0 : F 0 = 0 := by simp [F]
  have hc : ContinuousOn F (Icc 0 T) := by simpa only [uIcc_of_le hT.le] using (StokesBand.ac_integral hi).continuousOn
  have sub {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) (ord : a ≤ b) : IntervalIntegrable w volume a b := by
    apply hi.mono_set'; rw [uIoc_of_le ord,uIoc_of_le hT.le]; exact Ioc_subset_Ioc ha hb
  have diff {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (ord : a ≤ b) :
      F a + (∫ t in a..b, w t) = F b :=
    intervalIntegral.integral_add_adjacent_intervals (sub le_rfl ha.2 ha.1) (sub ha.1 hb.2 ord)
  have mono : MonotoneOn F (Icc 0 T) := by
    intro a ha b hb ab
    linarith [diff ha hb ab,intervalIntegral.integral_nonneg (μ:=volume) ab (fun x _ => positive x)]
  have FT : 0 ≤ F T := intervalIntegral.integral_nonneg hT.le (fun x _ => positive x)
  obtain ⟨mesh,act⟩ : ∃ mesh : Mesh T m, ∀ i, F (mesh.cut i) = (i:ℕ) * (F T / m) := by
    rcases FT.eq_or_lt with hz|hp
    · obtain ⟨q,_⟩ := quantiles hT hm id continuousOn_id (fun _ _ _ _ ab => ab) rfl hT
      refine ⟨q,fun i => ?_⟩
      have hzero : (0:ℝ) ≤ q.cut i := by simpa only [q.start] using q.strict.monotone (Fin.zero_le i)
      have hfull : q.cut i ≤ T := by simpa only [q.stop] using q.strict.monotone (Fin.le_last i)
      have h := le_antisymm (mono ⟨hzero,hfull⟩ (right_mem_Icc.mpr hT.le) hfull)
        ((mono (left_mem_Icc.mpr hT.le) ⟨hzero,hfull⟩ hzero).trans' (by rw [F0,← hz]))
      rw [h,← hz,zero_div,mul_zero]
    · exact quantiles hT hm F hc mono F0 hp
  refine ⟨mesh,fun i => ?_⟩
  have bounds (j : Fin (m+1)) : mesh.cut j ∈ Icc 0 T :=
    ⟨by simpa only [mesh.start] using mesh.strict.monotone (Fin.zero_le j),by simpa only [mesh.stop] using mesh.strict.monotone (Fin.le_last j)⟩
  have H := diff (bounds i.castSucc) (bounds i.succ) (mesh.strict (Fin.castSucc_lt_succ (i:=i))).le
  rw [act,act] at H
  simp only [Fin.val_castSucc,Fin.val_succ,Nat.cast_succ,add_mul,one_mul] at H
  exact add_left_cancel H


def cells (κ R : ℝ) : ℕ := max 1 ⌈(4*κ*R)^(4:ℕ)⌉₊

/-- The ceiling in the registered ball bound makes the local fourth
root small for every cell of the actual cumulative action. -/
theorem smallAction {T κ R b : ℝ} (hT : 0 < T) (hb : 0 ≤ b) (w : ℝ → ℝ)
    (hi : IntervalIntegrable w volume 0 T) (positive : ∀ t, 0 ≤ w t)
    (budget : b^4*(∫ t in 0..T, w t) ≤ (2*κ*R)^4) :
    ∃ mesh : Mesh T (cells κ R), ∀ i : Fin (cells κ R),
      b * (∫ t in mesh.cut i.castSucc..mesh.cut i.succ, w t)^(1/4:ℝ) ≤ 1/2 := by
  let m := cells κ R
  have hm : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hn : ⌈(4*κ*R)^(4:ℕ)⌉₊ ≤ m := le_max_right _ _
  have mc : (4*κ*R)^(4:ℕ) ≤ (m:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  obtain ⟨q,hq⟩ := equalAction hT hm w hi positive
  refine ⟨q,fun i => ?_⟩
  rw [hq]
  let a := (∫ t in 0..T,w t)/(m:ℝ)
  have ha : 0 ≤ a := div_nonneg (intervalIntegral.integral_nonneg hT.le (fun x _ => positive x)) (Nat.cast_nonneg _)
  apply (pow_le_pow_iff_left₀ (mul_nonneg hb (Real.rpow_nonneg ha _)) (by norm_num) (by decide : (4:ℕ)≠0)).mp
  change (b*a^(1/4:ℝ))^4 ≤ (1/2:ℝ)^4
  rw [mul_pow,← Real.rpow_natCast (a^(1/4:ℝ)) 4,← Real.rpow_mul ha,show (1/4:ℝ)*(4:ℕ) = 1 by norm_num,Real.rpow_one]
  dsimp only [a]; rw [← mul_div_assoc,div_le_iff₀ (by exact_mod_cast hm)]
  nlinarith only [budget,mc]

#print axioms smallAction

#print axioms equalAction
end
end AttackOnStokes.Bridges.TimePartition
