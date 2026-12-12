import KTheta6N.Spine.P3Arch

/-!
Candidate exact arithmetic facts about the explicit comparison measure in
Appendix E of the handoff. They do not prove the real interval enclosure,
the potential bound, the configuration bound, or irrationality. No local Lean
compilation or axiom audit has been performed.
-/

namespace KTheta.Frontier.Arch

/-- Rational masses of the ten arcsine components. -/
def masses : List ℚ :=
  [0, 68606/1000000, 85413/1000000, 93096/1000000, 94403/1000000,
   95118/1000000, 94333/1000000, 93597/1000000, 92500/1000000,
   32934/1000000]

/-- Radii of the ten arcsine components. -/
def radii : List ℚ :=
  [79/1000, 158/1000, 237/1000, 316/1000, 395/1000,
   474/1000, 553/1000, 632/1000, 711/1000, 790/1000]

set_option maxRecDepth 4096 in
theorem masses_nonnegative : ∀ w ∈ masses, 0 ≤ w := by
  norm_num [masses]

set_option maxRecDepth 4096 in
theorem radii_positive : ∀ r ∈ radii, 0 < r := by
  norm_num [radii]

set_option maxRecDepth 4096 in
theorem masses_sum : masses.sum = (3/4 : ℚ) := by
  norm_num [masses]

set_option maxRecDepth 4096 in
theorem weighted_inverse_radii_exact :
    ((masses.zip radii).map (fun wr => wr.1 / wr.2)).sum =
      (80402387/39816000 : ℚ) := by
  norm_num [masses, radii]

theorem weighted_inverse_radii_lt :
    ((masses.zip radii).map (fun wr => wr.1 / wr.2)).sum < (21/10 : ℚ) := by
  rw [weighted_inverse_radii_exact]
  norm_num

end KTheta.Frontier.Arch
