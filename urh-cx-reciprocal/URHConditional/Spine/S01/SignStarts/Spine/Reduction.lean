import URHConditional.Spine.S01.SignStarts.Spine.Budget
import URHConditional.Spine.S01.SignStarts.Spine.Spacing

/-!
This module isolates the support estimate and the existence of
a run extremizer. Sparse.lean supplies the former. The comparison below
transfers the support cost to the original indices of the sign runs.
-/

set_option autoImplicit false
noncomputable section

namespace URHConditional.S01Core.SignStarts

def realMoment {m : ℕ} (v : Fin m → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, (2 : ℝ) * v i * v j /
    (11 - (k : ℝ) + (i.val : ℝ) + (j.val : ℝ))

/-- The nonzero indices with their original values, including any gaps. -/
def realSupport {m : ℕ} (v : Fin m → ℝ) : Finset ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin m => v i ≠ 0).image Fin.val

/-- Paper input for an arbitrary real vector on its full nonzero support. -/
def SparseBound : Prop :=
  ∀ (m : ℕ) (v : Fin m → ℝ) (k : ℕ), k ≤ 10 →
    realMoment v k ≤ (cost k (realSupport v))^2 * realMoment v 0

/-- The unit-mass witness has at least the input ratio, written without
division. The map is required to be injective only on the support. -/
def RunExtremizer : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℤ) (k : ℕ), 1 ≤ k → k ≤ 10 → w ≠ 0 →
    ∃ (v : Fin m → ℝ) (f : ℕ → ℕ),
      realMoment v 0 = 1 ∧
      moment w k ≤ realMoment v k * mass w ∧
      Set.InjOn f (realSupport v : Set ℕ) ∧
      (∀ a ∈ realSupport v, f a ∈ starts w) ∧
      (∀ a ∈ realSupport v, f a ≤ a)

/-- Additional factors are at least one. -/
theorem cost_le_of_subset {s t : Finset ℕ} (k : ℕ) (hk : k ≤ 10)
    (hst : s ⊆ t) : cost k s ≤ cost k t := by
  let g (a : ℕ) := if a ∈ s then factor k a else 1
  have he : cost k s = ∏ a ∈ t, g a := by
    calc
      _ = ∏ a ∈ s, g a := by
        unfold cost
        exact Finset.prod_congr rfl fun a ha => by simp [g, ha]
      _ = _ := Finset.prod_subset hst (fun a _ ha => by simp [g, ha])
  rw [he]
  unfold cost
  refine Finset.prod_le_prod ?_ ?_
  · intro a _
    dsimp only [g]
    split
    · exact le_trans zero_le_one (one_le_factor k a hk)
    · exact zero_le_one
  · intro a _
    dsimp only [g]
    split
    · exact le_rfl
    · exact one_le_factor k a hk

/-- Moving a support index left can only increase its factor. Injectivity
ensures no factor of the target product has been counted twice. -/
theorem cost_le_of_injection {s t : Finset ℕ} (k : ℕ) (hk : k ≤ 10)
    (f : ℕ → ℕ) (hinj : Set.InjOn f (s : Set ℕ))
    (hmem : ∀ a ∈ s, f a ∈ t) (hle : ∀ a ∈ s, f a ≤ a) :
    cost k s ≤ cost k t := by
  have hsub : s.image f ⊆ t := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact hmem a ha
  refine le_trans ?_ (cost_le_of_subset k hk hsub)
  unfold cost
  rw [Finset.prod_image hinj]
  exact Finset.prod_le_prod
    (fun a _ => le_trans zero_le_one (one_le_factor k a hk))
    (fun a ha => factor_antitone k hk (hle a ha))

theorem momentLaw_of_extremizer (hs : SparseBound) (hr : RunExtremizer) :
    MomentLaw := by
  intro m w k hk
  by_cases hk0 : k = 0
  · subst k
    rw [moment_zero, cost_zero]
    simp
  by_cases hw : w = 0
  · subst w
    simp [moment, mass, formR]
  obtain ⟨v, f, hv, hratio, hinj, hmem, hle⟩ := hr m w k (by omega) hk hw
  have hsparse := hs m v k hk
  rw [hv, mul_one] at hsparse
  have hc := cost_le_of_injection k hk f hinj hmem hle
  have hsquare := pow_le_pow_left₀ (cost_nonneg k (realSupport v) hk) hc 2
  exact hratio.trans (mul_le_mul_of_nonneg_right (hsparse.trans hsquare) (mass_nonneg w))

end URHConditional.S01Core.SignStarts
end

#print axioms URHConditional.S01Core.SignStarts.cost_le_of_injection
#print axioms URHConditional.S01Core.SignStarts.momentLaw_of_extremizer
