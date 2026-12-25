import Erdos687Jacobs.Problem687
import Erdos687Jacobs.LeftToSolve.Attach687
import Mathlib.Analysis.Asymptotics.Defs

open Filter
open scoped Asymptotics

namespace Erdos687Jacobs.Spine

/-- D12 in its finite-witness form.  For every prime cutoff and every
assignment of one forbidden residue to each prime, a positive integer
survives below the stated bound.  This is the explicit CX interface;
it is not asserted as a theorem of the current project. -/
def UniformSurvivorCertificate (B : ℕ → ℕ) : Prop :=
  ∀ x : ℕ, 2 ≤ x → ∀ a : ℕ → ℕ,
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ B x ∧
      ∀ p ∈ Nat.primesLE x, i % p ≠ a p % p

/-- The arithmetic input required by the conditional spine.  The
survivor certificate is the finite combinatorial content of D12;
the growth estimate fixes the exact R1.H1 scale. -/
structure D12Input where
  bound : ℕ → ℕ
  survivors : UniformSurvivorCertificate bound
  growthExponent : ℝ
  growthExponent_nonneg : 0 ≤ growthExponent
  growth : (fun x : ℕ => (bound x : ℝ)) =O[atTop]
    (fun x : ℕ => (x : ℝ) * Real.log x ^ (2 : ℝ) *
      Real.log (Real.log x) ^ growthExponent)

/-- A D12 survivor rules out every covering interval whose length
reaches the survivor bound. -/
theorem notCovered_of_survivor
    (hD12 : D12Input) {x y : ℕ} (hx : 2 ≤ x)
    (hy : hD12.bound x ≤ y) :
    ¬ Erdos687Jacobs.Problem687.IsCoveredByResidues x y := by
  intro hcover
  rcases hcover with ⟨a, hall⟩
  obtain ⟨i, hi_pos, hi_bound, hi_survives⟩ :=
    hD12.survivors x hx a
  have hi_le_y : i ≤ y := hi_bound.trans hy
  obtain ⟨p, hp_le_x, hp_prime, hcongr⟩ :=
    hall i (Finset.mem_Icc.mpr ⟨hi_pos, hi_le_y⟩)
  have hp_mem : p ∈ Nat.primesLE x :=
    Nat.mem_primesLE.mpr ⟨hp_le_x, hp_prime⟩
  have hmod : i % p = a p % p := by
    simpa [Nat.ModEq] using hcongr
  exact (hi_survives p hp_mem) hmod

/-- The finite survivor certificate bounds the exact supremum Y. -/
theorem Y_le_D12_bound (hD12 : D12Input) {x : ℕ} (hx : 2 ≤ x) :
    Erdos687Jacobs.Problem687.Y x ≤ hD12.bound x := by
  unfold Erdos687Jacobs.Problem687.Y
  apply csSup_le
  · refine ⟨0, ?_⟩
    refine ⟨fun _ => 0, ?_⟩
    intro m hm
    have hm' := Finset.mem_Icc.mp hm
    omega
  · intro y hy
    change Erdos687Jacobs.Problem687.IsCoveredByResidues x y at hy
    by_contra hnot
    have hlt : hD12.bound x < y := Nat.lt_of_not_ge hnot
    exact (notCovered_of_survivor hD12 hx (Nat.le_of_lt hlt)) hy

/-- D12 implies the exact selected LeftToSolve parent endpoint.
No estimate is hidden: the finite survivor certificate and its growth
majorant are explicit fields of the input. -/
theorem conditional_parent_of_D12
    (hD12 : D12Input) :
    Erdos687Jacobs.LeftToSolve.ERDOS687_R1_H1 := by
  refine ⟨hD12.growthExponent, hD12.growthExponent_nonneg, ?_⟩
  have hdom :
      ∀ᶠ x : ℕ in atTop,
        ‖(Erdos687Jacobs.Problem687.Y x : ℝ)‖ ≤
          ‖(hD12.bound x : ℝ)‖ := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with x hx
    have hY := Y_le_D12_bound hD12 hx
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
        Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hY
  exact hdom.trans_isBigO hD12.growth

/-- Conditional formal closure of Erdős 687 from the single explicit
D12 input.  The parent-to-conjecture implication is the existing
LeftToSolve theorem, already checked separately on Leaner-01. -/
theorem conditional_maier_pomerance_of_D12
    (hD12 : D12Input) :
    Erdos687Jacobs.LeftToSolve.ERDOS687_MAIER_POMERANCE :=
  Erdos687Jacobs.LeftToSolve.erdos687_maier_pomerance_of_parent
    (conditional_parent_of_D12 hD12)

end Erdos687Jacobs.Spine
