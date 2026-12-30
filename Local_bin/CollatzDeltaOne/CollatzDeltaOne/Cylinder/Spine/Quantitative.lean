import CollatzDeltaOne.Cylinder.Spine.Capture
import CollatzDeltaOne.Spine.Cut

/-! The numerical version needs a lower estimate at a particular scale.
Keep only the upper pair tests at the fixed target 4. -/
namespace CollatzDeltaOne.Cylinder
open Filter Topology Finset CollatzAP
noncomputable section
set_option autoImplicit false

def pairSafe (k n : ℕ) : Prop :=
  ∀ j ≤ k, 20 * Inverse.odds (2*j) (orbit (2*(k-j)) n) ≤ 21*j

def restricted (k : ℕ) : ℝ := by
  classical
  exact ∑ n ∈ (Inverse.layer (2*k)).filter (pairSafe k), Inverse.factor (2*k) n

theorem restricted_le (k : ℕ) : restricted k ≤ Inverse.weight (2*k) := by
  classical
  unfold restricted
  change _ ≤ ∑ n ∈ Inverse.layer (2*k), Inverse.factor (2*k) n
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun n _ _ => Inverse.factor_nonneg _ _)

/-- NC91 at the constant mark and NC120 at 4 suffice. -/
theorem explicit_of_restricted {a : ℝ} (ht : Tendsto restricted atTop (𝓝 a))
    (ha : kappa ≤ a) : CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY := by
  apply of_shell_and_weight shell_mix
  intro ε hε
  have he := ht.eventually (lt_mem_nhds
    (show kappa - ε < a from (sub_lt_self _ hε).trans_le ha))
  apply frequently_atTop.2
  intro N
  obtain ⟨k,hk,h⟩ := ((eventually_ge_atTop N).and he).exists
  have hl : kappa - ε < restricted k := h
  exact ⟨2*k, by omega, hl.le.trans (restricted_le k)⟩

/-- Only one class with enough initial mass and a persistent lower
bound at its sites is needed for the numerical constant. -/
theorem explicit_of_capture {q a s : ℕ} (h : Holds q a)
    (hs : 2 * weight ≤ captured q a s) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY := by
  obtain ⟨A,hA,_,hu,ht⟩ := density_limit
  refine ⟨lower_pos,A / drift,lower_of_mass ?_,hu,ht⟩
  have hc := captured_bound h s hA
  unfold kappa
  linarith only [hc,hs,weight_pos]

/-- The elementary steering estimate of the companion paper is only
needed for the single class selected by the continuation argument. -/
theorem explicit_at_rank {q a : ℕ} (hq : q ≤ Q) (h : Holds q a)
    (hs : 2 * weight ≤ captured Q a (2*(Q*L))) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY := by
  refine explicit_of_capture ?_ hs
  intro y hy he
  apply h y hy
  have hd : (3:ℕ)^q ∣ 3^Q := pow_dvd_pow _ hq
  exact Nat.ModEq.of_dvd hd (show y ≡ a [MOD 3^Q] from he)

end
end CollatzDeltaOne.Cylinder
