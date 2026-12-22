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

end URHConditional.RRHerglotzFrontier
end
