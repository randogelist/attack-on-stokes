import CollatzDeltaOne.Positive.Single.Stopped.Spine.Heavy
import CollatzDeltaOne.Positive.Single.Stopped.Spine.Law
import CollatzDeltaOne.Positive.Single.Stopped.Spine.Pairing
import CollatzDeltaOne.GoodPaths.Congruence

/-!
The same stopped law is used for the seed, the two comparisons and
the time cut. The remaining arithmetic requirements are stated separately.
This module does not alter the type of the earlier Single.main.
-/
namespace CollatzDeltaOne.Positive.Single.Stopped
open Filter
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- All ranks up to the pivot allowance have an unconditional joint witness. -/
theorem small_seed (q : ℕ) (hq : q ≤ 2^34 + 24) :
    ∃ s y : ℕ, y ∈ Inverse.layer s ∧ 64 * weight ≤ Inverse.factor s y ∧
      92/1000 ≤ stopped y q := by
  obtain ⟨a,_,ha⟩ := high_class q
  obtain ⟨s,y,hy,hr,hf⟩ := heavy_class q a hq
  exact ⟨s,y,hy,hf,ha.trans_eq (stopped_mod (j := q) (x := y) (y := a) hr).symm⟩

/-- Determine the site before requesting estimates at any later rank. -/
theorem seed_of_cover (h : GoodPaths.Schedule.WordCover Q (Q*L)) :
    ∃ y ∈ Inverse.layer (Q*L), 92/1000 ≤ stopped y Q := by
  obtain ⟨a,ha,hh⟩ := high_class Q
  obtain ⟨y,hy,he⟩ := GoodPaths.Schedule.reach Q (Q*L) h ⟨a,ha⟩
  have hm : y ≡ a [MOD 3^Q] := he.trans (Nat.mod_eq_of_lt ha).symm
  exact ⟨y,hy,hh.trans_eq (stopped_mod hm).symm⟩

theorem of_site {s y : ℕ} (hy : y ∈ Inverse.layer s)
    (hf : 64 * weight ≤ Inverse.factor s y) (hg : 91/1000 ≤ stopped y Q)
    (hp : PairingBounds (stopped y)) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY := by
  obtain ⟨b,e,h₁,h₂⟩ := nc113_signs (local_of_pairing (stopped_nonneg y) hp)
  refine CollatzDeltaOne.Positive.Single.main hy hf (stopped y) b e hg h₁ h₂ ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with j hj
  exact stopped_tail hj (Inverse.layer_positive hy)

/-- A finite word cover and the local projected-law estimates suffice.
The pairing estimates are needed only on the high part of this one layer. -/
theorem main (cover : GoodPaths.Schedule.WordCover Q (Q*L))
    (pairs : ∀ y ∈ Inverse.layer (Q*L), 92/1000 ≤ stopped y Q →
      PairingBounds (stopped y)) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY := by
  obtain ⟨y,hy,hg⟩ := seed_of_cover cover
  exact of_site hy (heavy_before le_rfl y) ((by norm_num : (91:ℝ)/1000 ≤ 92/1000).trans hg)
    (pairs y hy hg)

#print axioms pair_survival
#print axioms high_class
#print axioms small_seed
#print axioms nc113_signs
#print axioms local_of_pairing
#print axioms main

end CollatzDeltaOne.Positive.Single.Stopped
