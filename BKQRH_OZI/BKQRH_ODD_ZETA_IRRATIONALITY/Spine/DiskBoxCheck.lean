import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.DiskBoxCoeff
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.DiskBoxData

noncomputable section
namespace BKQ

def boxErrorA (n : ℕ) : DBox :=
  ((boxCoeff boxA boxInvA n).add (boxACoeff n).neg).add (boxSampleA n).neg

def boxErrorJ (n : ℕ) : DBox :=
  (((boxCoeff boxA boxInvA n).add (boxCoeff boxB boxInvB n).neg).add
    (boxJCoeff n).neg).add (boxSampleJ n).neg

def boxCheck (n : ℕ) : Bool := (boxErrorA n).small && (boxErrorJ n).small

theorem algebraicDiskTests_of_box
    (h : ∀ n : ℕ, n < 13 → boxCheck n = true) : AlgebraicDiskTests := by
  intro n hn
  have ha := boxCoeff_covers boxA boxInvA center boxA_covers boxInvA_covers n
  have hb := boxCoeff_covers boxB boxInvB (center - 1) boxB_covers boxInvB_covers n
  have hc := (ha.add (boxACoeff_covers n hn).neg).add (boxSampleA_covers n hn).neg
  have hd := ((ha.add hb.neg).add (boxJCoeff_covers n hn).neg).add (boxSampleJ_covers n hn).neg
  have ht : (boxErrorA n).small = true ∧ (boxErrorJ n).small = true := by
    simpa [boxCheck] using h n hn
  constructor
  · simpa only [sub_eq_add_neg] using hc.bound ht.1
  · simpa only [sub_eq_add_neg] using hd.bound ht.2

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem diskCheck_all : ((List.range 13).all boxCheck) = true := by
  decide +kernel

theorem algebraicDiskTests : AlgebraicDiskTests := by
  apply algebraicDiskTests_of_box
  intro n hn
  exact List.all_eq_true.mp diskCheck_all n (List.mem_range.mpr hn)

end BKQ
end
