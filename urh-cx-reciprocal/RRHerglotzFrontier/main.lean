import RRHerglotzFrontier.Spine.Bounds
import RRHerglotzFrontier.Spine.Compression
import RRHerglotzFrontier.Spine.Interpolation

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace URHConditional.RRHerglotzFrontier

/- Joint endpoints on the frozen row. No assumed accuracy inputs. -/
theorem interpolation_accuracy : InterpolationAccuracy := by
  intro L m he i j
  obtain ⟨hp, hl, hr, _, hw⟩ := selection L m he
  exact interpolation_entry L m he hp hl hr hw i j

theorem e09 : E09 := compression prefix_error interpolation_accuracy

theorem e10 : E10 := certificate e09 grid_bound

theorem main : E09 ∧ E10 := ⟨e09, e10⟩

theorem cofinal_iff (L : Input) : Late L ↔ LateCheck L := late_iff_lateCheck e10 L

theorem pass_twice (L : Input) (m : ℕ) (he : eligible L m) (hp : Pass L.code (2*m)) :
    ∀ n : ℕ, eligible L n → n ≤ m → Pass L.code n :=
  pass_twice_implies_through e10 L m he hp

#print axioms e09
#print axioms e10
#print axioms main
#print axioms cofinal_iff
#print axioms pass_twice

/-- The arithmetic tests can be quantified over all eligible sizes.
This is a rowwise equivalence, with no existence claim about the codes. -/
theorem late_iff_all_checks (L : Input) :
    Late L ↔ ∀ m : ℕ, eligible L m → Check L m := by
  constructor
  · intro h m hm
    obtain ⟨M, hM, hp⟩ := h (2*m)
    exact (e10 L m hm).2.1 M hM hp
  · intro h B
    let m := max B (max 2 L.d)
    have hm : eligible L m := le_max_right _ _
    exact ⟨m, le_max_left _ _, ((e10 L m hm).2.2.1 (h m hm) m hm le_rfl).1⟩

theorem partA_iff_all_checks (R : ℕ → Input) :
    PartA (fun i => (R i).code) ↔ ∀ i m : ℕ, eligible (R i) m → Check (R i) m := by
  change (∀ i, Late (R i)) ↔ _
  exact forall_congr' fun i => late_iff_all_checks (R i)

#print axioms partA_iff_all_checks

/-- A failure of Part A has a single row and a single integer direction
which rules out every sufficiently large pass in that row. -/
theorem failure_witness (R : ℕ → Input) (h : ¬ PartA (fun i => (R i).code)) :
    ∃ (i m : ℕ) (u : Fin m → ℤ), eligible (R i) m ∧ Mixed u ∧
      ∀ M : ℕ, 2*m ≤ M →
        extendedScore (R i).code u M ≤
          -(9 : ℚ) * (∑ j, (u j : ℚ)^2) / (400*(m : ℚ)^2) ∧ ¬ Pass (R i).code M := by
  rw [partA_iff_all_checks] at h
  unfold Check at h
  push Not at h
  obtain ⟨i, m, hm, z, hz, hs⟩ := h
  obtain ⟨_, u, _, hu, _, htail⟩ := (e10 (R i) m hm).2.2.2 z hz hs
  exact ⟨i, m, u, hm, hu, htail⟩

#print axioms failure_witness

theorem pass_score_margin (L : Input) (m M : ℕ)
    (he : eligible L m) (hM : 2*m ≤ M) (hp : Pass L.code M)
    (z : Node L m → ℚ) (hz : z ≠ 0) :
    9 * (∑ i, (liftVec L m z i)^2) / (400*(m : ℚ)^2) < score L m z :=
  score_margin e09 grid_bound L m M he hM hp z hz

#print axioms pass_score_margin

end URHConditional.RRHerglotzFrontier
end
