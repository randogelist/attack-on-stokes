import OZDI_asym.DensityOne.PrimeDetection
import OZDI_asym.DensityOne.PrimeReal
import OZDI_asym.DensityOne.SeparatedPrimes
import OZDI_asym.DensityOne.PrimeMinorScale
import OZDI_asym.DensityOne.JetInterpolation

/-!
# Density one for the moving box

The square grid is closed under lowering the derivative order. A set of
separated logarithms of primes supplies the samples for real interpolation.
The two real estimates give complex prime control, which in turn supplies
the quantitative coefficient estimate required by the density theorem.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

open Filter

private theorem grid_is_stair (t : ℕ) : stair (grid t) := by
  intro k m h
  rw [grid] at h ⊢
  obtain ⟨hk, hm⟩ := Finset.mem_product.mp h
  exact Finset.mem_product.mpr ⟨hk, Finset.mem_range.mpr
    (lt_trans (Nat.lt_succ_self m) (Finset.mem_range.mp hm))⟩

private theorem grid_labels_lt {t s : ℕ} (hc : (grid t).card ≤ s) :
    ∀ j ∈ grid t, j.1 < s ∧ j.2 < s := by
  have ht : t + 1 ≤ s := by
    refine le_trans ?_ hc
    rw [grid, Finset.card_product, Finset.card_range]
    exact le_mul_of_one_le_right (Nat.zero_le _) (show 1 ≤ t + 1 from Nat.succ_pos t)
  intro j hj
  rw [grid] at hj
  obtain ⟨hl, hr⟩ := Finset.mem_product.mp hj
  exact ⟨lt_of_lt_of_le (Finset.mem_range.mp hl) ht,
    lt_of_lt_of_le (Finset.mem_range.mp hr) ht⟩

theorem shell_prime_control : ∀ᶠ i : ℕ in atTop, ShellPrimeControl i := by
  filter_upwards [shellSize_tendsto.eventually_ge_atTop 16, shellDegree_bound] with i hs hb
  let t := shellDegree i
  have hgrid : (grid t).card ≤ shellSize i := prime_grid_le hb
  obtain ⟨Z, hz, hsep, hx⟩ := separated_prime_samples t hb
  refine prime_control_of_real (s := shellSize i) (t := t) ?_
    (le_trans (by decide : (8 : ℕ) ≤ 16) hs)
  intro a E he hp
  refine jet_interpolation hs (grid t) (grid_is_stair t) hgrid (grid_labels_lt hgrid)
    a Z hz hsep (fun x h => (hx x h).1) he ?_
  intro x h
  obtain ⟨p, hbound, rfl⟩ := (hx x h).2
  exact hp p hbound

end Secondgen.Admission.OZDIAsym.DensityOne

namespace Secondgen.Admission

/-- The subpower bound and simultaneous density-one conclusion for all
integer tests admitted by the moving degree, height and label cutoffs. -/
theorem OZDI_Density_One_by_separated_samples : OZDIAsym.DensityOne.Statement :=
  OZDI_Density_One_of_prime_control OZDIAsym.DensityOne.shell_prime_control

#print axioms OZDI_Density_One_by_separated_samples

end Secondgen.Admission

end
