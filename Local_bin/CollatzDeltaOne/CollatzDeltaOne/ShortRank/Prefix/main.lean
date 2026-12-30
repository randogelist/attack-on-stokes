import CollatzDeltaOne.ShortRank.Prefix.Spine.Scale

/-!
The ordinary prefix and the progression 3j+2 have the same limit.
The two tests characterize bounds on this number. Neither test is
assumed in the proof of the common limit.
-/
namespace CollatzDeltaOne.ShortRank.Prefix
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem main :
    ∃! δ : ℝ, 0 ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) ∧
      Tendsto portion atTop (𝓝 δ) ∧
      Tendsto (fun n : ℕ => portion (2^n)) atTop (𝓝 δ) := by
  obtain ⟨δ,hn,hu,ht⟩ := CollatzDeltaOne.prefix_limit
  have hs : Tendsto share atTop (𝓝 δ) := ht
  refine ⟨δ,⟨hn,hu,hs,portion_limit hs,dyadic_limit hs⟩,?_⟩
  intro b hb
  exact tendsto_nhds_unique hb.2.2.1 hs

theorem explicit_iff :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY ↔ FloorTest lower := by
  constructor
  · rintro ⟨_,δ,hl,_,ht⟩
    exact (floor_iff ht).mpr hl
  · intro h
    obtain ⟨A,_,_,hu,ht⟩ := density_limit
    exact ⟨lower_pos,A / drift,(floor_iff ht).mp h,hu,ht⟩

theorem explicit_iff_scaled :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY ↔
      ScaledTest floorShift floorNumerator floorScale :=
  explicit_iff.trans ((iff_of_eq (congrArg FloorTest reduced_lower)).trans
    (scale_iff floorShift floorNumerator floorScale floorScale_pos))

#print axioms count_split
#print axioms portion_eq
#print axioms third_quota
#print axioms positive_iff_shift
#print axioms reduced_lower
#print axioms explicit_iff_scaled
#print axioms main
#print axioms positive_iff
#print axioms explicit_iff

end CollatzDeltaOne.ShortRank.Prefix
