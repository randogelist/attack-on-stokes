import HLChan.PrimeRoot.Spine.Plain

/-!
Numerical majorants suffice for the two reference estimates. The input
contains no prime tuple counts, rounded reference counts or scores.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open MasterPackage.HardyLittlewood.Composite194
open scoped Classical BigOperators Topology

namespace MasterPackage.HardyLittlewood.PrimeRoot

/-- A common majorant on all boxes. On paper H may be taken to be a
sufficiently large fixed power of 1 + log t with a k-dependent constant. -/
def ReferenceBounds (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in atTop, ∃ H : ℝ,
    3 ≤ H ∧ H ^ 2 ≤ (t : ℝ) ∧ H ^ 8 ≤ ((t : ℝ) ^ 2) ^ ε ∧
    localCountLoss k t ≤ (t : ℝ) * H ∧
    (∀ D ∈ family k (8 * t ^ 2), localReferenceLoss k t D ≤ (t : ℝ) * H) ∧
    (∀ D ∈ family k (16 * t ^ 2),
      2 * (t : ℝ) ^ 2 ≤ H * expectedHits D (t ^ 2) ∧
      expectedHits D (t ^ 2) ≤ (t : ℝ) ^ 2 * H)

private theorem loss_calculus {t H c r : ℝ} (ht : 1 ≤ t) (hH : 3 ≤ H)
    (hc : c ≤ t * H) (hr : r ≤ t * H) :
    1 + t ^ 2 * c / (t ^ 2 / H) +
      t ^ 2 * t ^ 2 * r / (t ^ 2 / H) ^ 2 ≤ t * H ^ 4 := by
  have hp : 0 < H := by linarith
  have h1 : 1 ≤ H := by linarith
  have hx : 0 < t := by linarith
  have hh : 1 ≤ t * H ^ 3 := one_le_mul_of_one_le_of_one_le ht (one_le_pow₀ h1)
  have he : t * H ^ 2 ≤ t * H ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by decide : 2 ≤ 3)) hx.le
  calc
    _ = 1 + c * H + r * H ^ 2 := by field_simp <;> ring
    _ ≤ 1 + (t * H) * H + (t * H) * H ^ 2 := by gcongr
    _ ≤ t * H ^ 4 := by
      linarith only [hh, he, mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ t * H ^ 3)]

theorem precision_of_bounds {k : ℕ} (h : ReferenceBounds k) : LocalPrecision k := by
  intro ε he
  filter_upwards [h ε he, eventually_ge_atTop (1 : ℕ)] with t hs ht
  obtain ⟨H, h3, h2, h8, hc, hr, hf⟩ := hs
  have hp : 0 < H := by linarith
  have ht1 : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  have ht0 : 0 < (t : ℝ) := by linarith
  intro U hu w hw
  obtain ⟨hwD, hi⟩ := Finset.mem_product.mp hw
  obtain ⟨hpow, had, _⟩ := Finset.mem_filter.mp hwD
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hpow
  have hD : w.1 ∈ family k (8 * t ^ 2) :=
    family_mono k hu.2.1 (Finset.mem_filter.mpr ⟨hpow, had⟩)
  have hwid : 2 * U ≤ 16 * t ^ 2 := by have := hu.2.1; omega
  have hemit : emit w ∈ family k (16 * t ^ 2) :=
    family_mono k hwid
      (family_extend k t U (Finset.mem_image_of_mem emit hw))
  have hi' := (lt_min_iff.mp (Finset.mem_range.mp hi)).1
  have hd : ∀ d ∈ w.1, 1 ≤ d := fun _ h' => (Finset.mem_Icc.mp (hsub h')).1
  have hg := (reference_gap ht hd hcard hi').trans (hr _ hD)
  let B := (t : ℝ) ^ 2 / H
  have hB : 0 < B := by unfold B; positivity
  have hlow : 2 * B ≤ expectedHits (emit w) (t ^ 2) := by
    unfold B
    rw [← mul_div_assoc, div_le_iff₀ hp, mul_comm _ H]
    exact (hf _ hemit).1
  have hsmall : (t : ℝ) * H ≤ B := by
    unfold B
    rw [le_div_iff₀ hp, mul_assoc, ← sq, sq (t : ℝ)]
    exact mul_le_mul_of_nonneg_left h2 ht0.le
  have hb : B ≤ (referenceCount k t w.1 : ℝ) := by
    change |(referenceCount k t w.1 : ℝ) - expectedHits (emit w) (t ^ 2)| ≤ _ at hg
    linarith only [hsmall, hlow, (abs_le.mp hg).1]
  have hb' : B ≤ expectedHits (emit w) (t ^ 2) := by linarith
  refine ⟨B, hB, hb, hb', ?_⟩
  have hD' := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hD).1).1
  have hn : 0 ≤ localBound k t w.1 B := (abs_nonneg _).trans (score_shift_error ht hD' hcard hi' hB hb hb')
  have hle : localBound k t w.1 B ≤ (t : ℝ) * H ^ 4 :=
    loss_calculus ht1 h3 hc (hr _ hD)
  refine (pow_le_pow_left₀ hn hle 2).trans ?_
  rw [mul_pow, ← pow_mul, Real.rpow_add (pow_pos ht0 2), Real.rpow_one]
  exact mul_le_mul_of_nonneg_left h8 (sq_nonneg _)

theorem range_of_bounds {k : ℕ} (h : ReferenceBounds k) : ReferenceRange k := by
  intro ε he
  filter_upwards [h ε he, eventually_ge_atTop (1 : ℕ)] with t hs ht
  obtain ⟨H, h3, _, h8, _, _, hf⟩ := hs
  have hp : 0 < H := by linarith
  have ht0 : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t from ht)
  have ht2 := pow_pos ht0 2
  have h2 := (pow_le_pow_right₀ (by linarith : 1 ≤ H) (by decide : 2 ≤ 8)).trans h8
  intro D hD
  obtain ⟨hl, hu⟩ := hf D (family_mono k (show 4 * t ^ 2 ≤ 16 * t ^ 2 by omega) hD)
  have hh : (t : ℝ) ^ 2 ≤ H * expectedHits D (t ^ 2) := by linarith
  have hpos := pos_of_mul_pos_right (ht2.trans_le hh) hp.le
  refine ⟨hpos, ?_, ?_⟩
  · have hb := (div_le_iff₀ ht2).mpr (hu.trans_eq (mul_comm _ _))
    exact (pow_le_pow_left₀ (div_nonneg hpos.le ht2.le) hb 2).trans h2
  · have hb := (div_le_iff₀ hpos).mpr hh
    exact (pow_le_pow_left₀ (div_nonneg ht2.le hpos.le) hb 2).trans h2

end MasterPackage.HardyLittlewood.PrimeRoot
