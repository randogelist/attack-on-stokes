import RHRedPrimeRoot.RRProfile.BX23.Spine.Spectrum

set_option autoImplicit false

namespace RHRedPrimeRoot.RRProfile.BX23

/-- At one fixed height, a reflected grouped expansion is eventually bounded
    exactly when every represented displacement is zero. -/
theorem grouped_line_iff {ι : Type*} (a z : ι → ℂ)
    (ha : Summable fun i => ‖a i‖) (hnz : ∀ i, a i ≠ 0)
    (hstrip : ∀ i, (z i).re < 1)
    (hreflect : ∀ i, ∃ j, (z j).re = -(z i).re)
    (hinj : Function.Injective (fun i => cayleySquared (z i)))
    (hfinite : ∀ r : ℝ, 1 < r → ∃ S : Finset ι, ∀ i ∉ S, ‖cayleySquared (z i)‖ ≤ r) :
    Envelope 1 (fun n => ∑' i, a i * (cayleySquared (z i)) ^ n) ↔
      ∀ i, (z i).re = 0 := by
  rw [grouped_envelope_iff a (fun i => cayleySquared (z i)) ha hnz hinj hfinite 1 le_rfl]
  constructor
  · intro hb i
    have hnonpos (j : ι) : (z j).re ≤ 0 := by
      exact le_of_not_gt fun h => (not_lt_of_ge (hb j))
        ((cayley_expands_iff _ (hstrip j)).mpr h)
    obtain ⟨j, hj⟩ := hreflect i
    linarith [hnonpos i, hnonpos j]
  · intro hz i
    exact (cayley_on_line (z i) (hz i)).le

#print axioms folded_on_line
#print axioms summable_line_bound
#print axioms grouped_envelope_iff
#print axioms positive_envelope_iff
#print axioms grouped_line_iff

end RHRedPrimeRoot.RRProfile.BX23
