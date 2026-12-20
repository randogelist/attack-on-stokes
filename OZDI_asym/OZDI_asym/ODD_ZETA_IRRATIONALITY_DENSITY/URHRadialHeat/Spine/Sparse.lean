import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHRadialHeat.Spine.Spectrum
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHRadialHeat.Spine.Leading

/-!
Sections 100.2 and 102.2. The hypotheses on inversion and the prime
series are separate. A cofinal set of good blocks is sufficient.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.RadialHeat

open Filter
open scoped Topology

variable {Q : ℂ → ℂ} {N J : ℕ → ℕ}

/-- Input from the real part of (102.3) at a pole-free gap.
The real and imaginary parts of the poles are in the Laplace plane. -/
def Inversion (Q : ℂ → ℂ) (P : ℕ → ℝ) : Prop :=
  ∀ δ β : ℝ, Gap Q δ β → Nonempty (Leading P δ β)

/-- A common lower bound across every member of infinitely many blocks. -/
def SparseFloor (P : ℕ → ℝ) (N J : ℕ → ℕ) : Prop :=
  ∃ B : ℝ, ∃ᶠ l in atTop, ∀ k : ℕ, 1 ≤ k → k ≤ J l → B ≤ P (k * N l)

variable {u : ℕ → ℝ}

theorem floor_of_limit {L : ℝ} (h : Tendsto u atTop (𝓝 L)) (hN : Tendsto N atTop atTop)
    (J : ℕ → ℕ) : SparseFloor u N J := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_order.mp h).1 (L-1) (by linarith))
  refine ⟨L-1, Eventually.frequently ?_⟩
  filter_upwards [hN.eventually_ge_atTop M] with l hl
  intro k hk _
  have hkn : N l ≤ k * N l := by simpa only [one_mul] using Nat.mul_le_mul_right (N l) hk
  exact (hM _ (hl.trans hkn)).le

theorem floor_of_nonneg (hu : ∀ n : ℕ, 0 ≤ u n) (N J : ℕ → ℕ) :
    SparseFloor u N J := by
  refine ⟨0, Eventually.frequently ?_⟩
  exact Eventually.of_forall fun l k _ _ => hu (k * N l)

/-- Only the part of inversion with positive leading rate is needed. -/
theorem noRight_of_sparse (hd : DiscreteHeights Q) (hi : Inversion Q u)
    (hN : Tendsto N atTop atTop) (hJ : Tendsto J atTop atTop)
    (hf : SparseFloor u N J) : NoRight Q := by
  by_contra hz
  obtain ⟨δ, β, hg⟩ := gap_of_right hd hz
  obtain ⟨D⟩ := hi δ β hg
  obtain ⟨B,hB⟩ := hf
  have he := D.escape hg.2.1 (hg.1.trans hg.2.1) hN (hJ.eventually_ge_atTop (4*D.b)) B
  exact hB (he.mono fun l hl h => by
    obtain ⟨k, hk, hj, hp⟩ := hl
    exact hp.not_ge (h k hk hj))

/-- If the deficits have zero exponential rate then no positive transformed
height can exist. This implication also uses no zero-free asymptotic. -/
theorem noRight_of_zero_rate (hd : DiscreteHeights Q) (hi : Inversion Q u)
    (hN : Tendsto N atTop atTop) (hJ : Tendsto J atTop atTop)
    (hz : Tendsto (fun l => blockScore u (N l) (J l)) atTop (𝓝 0)) : NoRight Q := by
  by_contra hr
  obtain ⟨δ, β, hg⟩ := gap_of_right hd hr
  obtain ⟨D⟩ := hi δ β hg
  have hb := hg.1.trans hg.2.1
  have ht := D.fixed_rate hg.2.1 hb.le hN (hJ.eventually_ge_atTop (4*D.b))
  exact hb.ne (tendsto_nhds_unique hz ht)

/-- The subexponential estimate in the zero-height case is weaker than
the bias calculation of §103. The resulting limit identifies the greatest
height and hence the supremum, also when the set of positive heights is empty. -/
theorem exact_rate (hd : DiscreteHeights Q) (hi : Inversion Q u)
    (quiet : NoRight Q → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      |u n| ≤ Real.exp (ε * (n : ℝ)))
    (hN : Tendsto N atTop atTop) (hJ : Tendsto J atTop atTop) :
    ∃ β : ℝ, IsGreatest (heights Q) β ∧
      Tendsto (fun l => blockScore u (N l) (J l)) atTop (𝓝 β) := by
  by_cases hz : NoRight Q
  · refine ⟨0, (zero_top_iff Q).mpr hz, blockScore_tendsto le_rfl ?_ ?_ hN hJ⟩
    · intro ε he
      simpa only [zero_add] using quiet hz ε he
    · exact fun h => False.elim (lt_irrefl _ h)
  obtain ⟨δ, β, hg⟩ := gap_of_right hd hz
  obtain ⟨D⟩ := hi δ β hg
  exact ⟨β, hg.2.2.1, D.fixed_rate hg.2.1 (hg.1.trans hg.2.1).le hN
    (hJ.eventually_ge_atTop (4*D.b))⟩

/-- All three tests follow from the limit implication, once supplied.
No rate of convergence to the limiting bias is needed here. -/
theorem criteria (hd : DiscreteHeights Q) (hi : Inversion Q u) {L : ℝ}
    (bias : NoRight Q → Tendsto u atTop (𝓝 L))
    (hN : Tendsto N atTop atTop) (hJ : Tendsto J atTop atTop) :
    (NoRight Q ↔ SparseFloor u N J) ∧
    (NoRight Q ↔ Tendsto (fun l => blockScore u (N l) (J l)) atTop (𝓝 0)) ∧
    (NoRight Q ↔ Tendsto u atTop (𝓝 L)) := by
  have hf := noRight_of_sparse hd hi hN hJ
  exact ⟨⟨fun h => floor_of_limit (bias h) hN J, hf⟩,
    ⟨fun h => blockScore_tendsto_of_tendsto (bias h) hN, noRight_of_zero_rate hd hi hN hJ⟩,
    ⟨bias, fun h => hf (floor_of_limit h hN J)⟩⟩

#print axioms noRight_of_sparse
#print axioms noRight_of_zero_rate
#print axioms exact_rate
#print axioms criteria

end Secondgen.Admission.OddURH.RadialHeat

end
