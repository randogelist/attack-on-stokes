import GGHGaussianEmporer.Spine.Rotation
import GGHGaussianEmporer.Spine.Dyadic

/-! BX15–BX17. Per-window bounds, with the Gaussian inputs exposed. -/
noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace GGHGaussianEmporer

/-- beta is the mass missing from D_m, delta the combination failure
probability, full the squared norm after all three projections. -/
structure Mass (β δ full : ℝ) (V : ℕ → ℝ) : Prop where
  beta_nonneg : 0 ≤ β
  delta_nonneg : 0 ≤ δ
  subset : δ ≤ β
  combination : ∃ C : ℝ, 0 < C ∧ β ≤ C * δ
  support : ∃ r s : ℝ, β * δ ≤ r ∧ β * r ≤ s ∧ β * s ≤ full
  contraction : full ≤ δ
  /-- Cauchy on the eight terms with common second moment delta. -/
  corner_bound : ∀ k : ℕ, 0 < k → V k ≤ 64 * δ

/-- For nonnegative responses this is liminf k V_k = 0, in tail quantifiers. -/
def SmallRotation (V : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ 0 < k ∧ (k : ℝ) * V k < ε

namespace Mass

variable {β δ full : ℝ} {V : ℕ → ℝ} (h : Mass β δ full V)
include h

theorem support_bound : β ^ 3 * δ ≤ full := by
  obtain ⟨r, s, hr, hs, ht⟩ := h.support
  calc
    β ^ 3 * δ = β * (β * (β * δ)) := by ring
    _ ≤ β * (β * r) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hr h.beta_nonneg) h.beta_nonneg
    _ ≤ β * s := mul_le_mul_of_nonneg_left hs h.beta_nonneg
    _ ≤ full := ht

theorem full_nonneg : 0 ≤ full :=
  le_trans (mul_nonneg (pow_nonneg h.beta_nonneg 3) h.delta_nonneg) h.support_bound

theorem quartic : ∃ C : ℝ, 0 < C ∧ β ^ 4 ≤ C * full := by
  obtain ⟨C, hc, hδ⟩ := h.combination
  refine ⟨C, hc, ?_⟩
  calc
    β ^ 4 = β ^ 3 * β := by ring
    _ ≤ β ^ 3 * (C * δ) := mul_le_mul_of_nonneg_left hδ (pow_nonneg h.beta_nonneg _)
    _ = C * (β ^ 3 * δ) := by ring
    _ ≤ C * full := mul_le_mul_of_nonneg_left h.support_bound hc.le

theorem zero_iff : β = 0 ↔ full = 0 := by
  constructor
  · intro hb
    exact le_antisymm (h.contraction.trans (h.subset.trans hb.le)) h.full_nonneg
  · intro hf
    obtain ⟨C, _, hc⟩ := h.quartic
    rw [hf, mul_zero] at hc
    exact le_antisymm (le_of_not_gt (fun hp => (not_lt_of_ge hc) (pow_pos hp 4)))
      h.beta_nonneg

theorem delta_iff : β = 0 ↔ δ = 0 := by
  constructor
  · exact fun hb => le_antisymm (h.subset.trans hb.le) h.delta_nonneg
  · intro hd
    obtain ⟨C, _, hc⟩ := h.combination
    rw [hd, mul_zero] at hc
    exact le_antisymm hc h.beta_nonneg

/-- The rare-event premise is the separate consequence of (41). -/
theorem linear {b : ℝ} (hb : 0 < b) (rare : β ≤ b → β / 2 ≤ full) :
    ∃ c : ℝ, 0 < c ∧ c * β ≤ full := by
  obtain ⟨C, hc, hq⟩ := h.quartic
  let c := min (1 / 2 : ℝ) (b ^ 3 / C)
  refine ⟨c, lt_min (by norm_num) (div_pos (pow_pos hb 3) hc), ?_⟩
  rcases le_total β b with hsmall | hlarge
  · calc
      c * β ≤ (1 / 2 : ℝ) * β := mul_le_mul_of_nonneg_right (min_le_left _ _) h.beta_nonneg
      _ ≤ full := by linarith [rare hsmall]
  · have hb3 := pow_le_pow_left₀ hb.le hlarge 3
    calc
      c * β ≤ (b ^ 3 / C) * β := mul_le_mul_of_nonneg_right (min_le_right _ _) h.beta_nonneg
      _ = (b ^ 3 * β) / C := by ring
      _ ≤ full := by
        apply (div_le_iff₀ hc).mpr
        calc
          _ ≤ β ^ 3 * β := mul_le_mul_of_nonneg_right hb3 h.beta_nonneg
          _ = β ^ 4 := by ring
          _ ≤ C * full := hq
          _ = full * C := mul_comm _ _

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem rotation_iff (law : Rotation.Law μ full V) : β = 0 ↔ SmallRotation V := by
  constructor
  · intro hb ε hε K
    have hu := h.corner_bound (K + 1) (Nat.succ_pos _)
    rw [h.delta_iff.mp hb, mul_zero] at hu
    exact ⟨K+1, Nat.le_succ _, Nat.succ_pos _,
      lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hu) hε⟩
  · intro hs
    apply h.zero_iff.mpr
    refine le_antisymm ?_ h.full_nonneg
    by_contra ht
    have hp : 0 < full := lt_of_not_ge ht
    obtain ⟨k, _, hk, hv⟩ := hs (2 * full) (by linarith) 1
    exact (not_lt_of_ge (Rotation.bound law k hk)) hv

theorem block_suffices (law : Rotation.Law μ full V) {B : ℕ → ℝ}
    (hm : Dyadic.MehlerBound B V)
    (decay : Tendsto (Dyadic.scaled B) atTop (𝓝 0)) : β = 0 := by
  have hl : ∀ n : ℕ, 2 * full ≤ Dyadic.small V n := by
    intro n
    simpa [Dyadic.small] using Rotation.bound law (2 ^ n) (by positivity)
  have hz := Dyadic.obstruction_zero hm decay (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h.full_nonneg) hl
  exact h.zero_iff.mpr (by linarith)

theorem linear_rotation (law : Rotation.Law μ full V) {b : ℝ} (hb : 0 < b)
    (rare : β ≤ b → β / 2 ≤ full) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 0 < k → 2 * c * β ≤ (k : ℝ) * V k := by
  obtain ⟨c, hc, hcb⟩ := h.linear hb rare
  refine ⟨c, hc, fun k hk => ?_⟩
  calc
    _ = 2 * (c * β) := mul_assoc _ _ _
    _ ≤ 2 * full := mul_le_mul_of_nonneg_left hcb (by norm_num)
    _ ≤ _ := Rotation.bound law k hk

end Mass
end GGHGaussianEmporer
