import HLChan.PrimeRoot.Spine.Dispersion
import HLChan.PrimeRoot.Spine.LocalScore
import HLChan.PrimeRoot.Spine.Glue

/-! Transport between the sparse integer scores and ordinary normalized counts.
The input bounds only the explicit reference approximation and denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open MasterPackage.HardyLittlewood.Composite194
open scoped Classical BigOperators Topology

namespace MasterPackage.HardyLittlewood.PrimeRoot

def LocalPrecision (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in atTop, ∀ U : ℕ, InGrid k t U →
    ∀ w ∈ copies k t U, ∃ B : ℝ, 0 < B ∧ B ≤ (referenceCount k t w.1 : ℝ) ∧
      B ≤ expectedHits (emit w) (t ^ 2) ∧
      (localBound k t w.1 B) ^ 2 ≤ ((t : ℝ) ^ 2) ^ (1 + ε)

def FixedAt (k q : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop,
    ∀ B : ℕ, 1 ≤ B → B ≤ q * t ^ 2 →
      familyMass k B (idealScore t) ((t : ℝ) ^ 2) ≤ C * sparseBudget k t B ε

def SpreadAt (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop, ∃ c : ℝ,
    ∀ B : ℕ, 1 ≤ B → B ≤ 4 * t ^ 2 →
      familyMass k B (idealScore t) c ≤ C * sparseBudget k t B ε

theorem family_cap (k U : ℕ) : (family k U).card ≤ U ^ k := by
  unfold family
  refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
  rw [Finset.card_powersetCard, Nat.card_Icc]
  simpa using Nat.choose_le_pow U k

theorem copies_cap (k t U : ℕ) : (copies k t U).card ≤ (2 * U) ^ k := by
  rw [← Finset.card_image_of_injOn (emit_inj k t U)]
  exact (Finset.card_le_card (family_extend k t U)).trans (family_cap k (2 * U))

theorem roster_expand (k t U : ℕ) (c : ℝ) :
    rosterMass k t U c = ∑ w ∈ copies k t U, ((score k t w.1 : ℝ) - c) ^ 2 := by
  rw [rosterMass, copies, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro D _
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_range]

def copyError (k t U : ℕ) : ℝ :=
  ∑ w ∈ copies k t U, ((score k t w.1 : ℝ) - idealScore t (emit w)) ^ 2

theorem copy_error_uniform {k : ℕ} (h : LocalPrecision k) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ U : ℕ, InGrid k t U →
      copyError k t U ≤ 2 ^ k * sparseBudget k t U ε := by
  filter_upwards [h ε he, eventually_ge_atTop (2 : ℕ)] with t hloc ht
  intro U hu
  have hc : ((copies k t U).card : ℝ) ≤ (2 * (U : ℝ)) ^ k := by
    exact_mod_cast copies_cap k t U
  unfold copyError
  calc
    _ ≤ ∑ _w ∈ copies k t U, ((t : ℝ) ^ 2) ^ (1 + ε) := by
      refine Finset.sum_le_sum ?_
      intro w hw
      obtain ⟨B, hB, hr, hf, hb⟩ := hloc U hu w hw
      obtain ⟨hwD, hi⟩ := Finset.mem_product.mp hw
      obtain ⟨hs, hk⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hwD).1
      have hd : w.1 ⊆ Finset.Icc 1 (8 * t ^ 2) := by
        intro d hdy
        obtain ⟨ha, he'⟩ := Finset.mem_Icc.mp (hs hdy)
        exact Finset.mem_Icc.mpr ⟨ha, he'.trans hu.2.1⟩
      have hi' := (lt_min_iff.mp (Finset.mem_range.mp hi)).1
      have hp := score_shift_error (by omega : 1 ≤ t) hd hk hi' hB hr hf
      have hq := pow_le_pow_left₀ (abs_nonneg _) hp 2
      rw [sq_abs] at hq
      exact hq.trans hb
    _ ≤ (2 * (U : ℝ)) ^ k * (((t : ℝ) ^ 2) ^ (1 + ε)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by unfold sparseBudget; rw [mul_pow]; ring

theorem family_of_roster {k t U : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t) (hu : 1 ≤ U) (c : ℝ) :
    familyMass k U (idealScore t) c ≤ 2 * rosterMass k t U c + 2 * copyError k t U := by
  unfold familyMass
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun D => (idealScore t D - c) ^ 2)
    (family_cover hk ht hu) (fun _ _ _ => sq_nonneg _)).trans ?_
  rw [Finset.sum_image (emit_inj k t U), roster_expand, copyError,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro w _
  nlinarith only [sq_nonneg (((score k t w.1 : ℝ) - c) +
    ((score k t w.1 : ℝ) - idealScore t (emit w)))]

theorem roster_of_family (k t U : ℕ) (c : ℝ) :
    rosterMass k t U c ≤ 2 * familyMass k (2 * U) (idealScore t) c + 2 * copyError k t U := by
  have h : (∑ w ∈ copies k t U, (idealScore t (emit w) - c) ^ 2) ≤
      familyMass k (2 * U) (idealScore t) c := by
    unfold familyMass
    have hh : (∑ D ∈ (copies k t U).image emit, (idealScore t D - c) ^ 2) ≤
        ∑ D ∈ family k (2 * U), (idealScore t D - c) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (family_extend k t U) (fun _ _ _ => sq_nonneg _)
    rwa [Finset.sum_image (emit_inj k t U)] at hh
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)) le_rfl)
  rw [roster_expand, copyError, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro w _
  nlinarith only [sq_nonneg ((idealScore t (emit w) - c) -
    ((score k t w.1 : ℝ) - idealScore t (emit w)))]

theorem roster_of_fixed {k : ℕ} (hk : 2 ≤ k) (hloc : LocalPrecision k)
    (h : FixedAt k 16) : RosterAt k := by
  intro ε he
  obtain ⟨C, hC, hf⟩ := h ε he
  refine ⟨2 * (C + 1) * 2 ^ k, by positivity, ?_⟩
  filter_upwards [hf, copy_error_uniform hloc he] with t ht herr
  intro U hu
  have hU : 0 < U := (firstWidth_pos hk).trans_le hu.1
  have hh := ht (2 * U) (by omega) (by have := hu.2.1; omega)
  refine ⟨(t : ℝ) ^ 2, (roster_of_family k t U _).trans ?_⟩
  refine (add_le_add (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (herr U hu) (by norm_num : (0 : ℝ) ≤ 2))).trans_eq ?_
  unfold sparseBudget
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow (2 : ℝ) (U : ℝ) k]
  ring

private theorem glue_absorb {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, (1 + Real.log (t : ℝ)) ^ 2 ≤ ((t : ℝ) ^ 2) ^ ε := by
  have hl : Tendsto (fun t : ℕ => Real.log (t : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually_ge_atTop 1, ChanEndpoints.absorb_log_power 2 4 he,
    eventually_ge_atTop (1 : ℕ)] with t ht hh ht'
  have hu : 1 ≤ (t : ℝ) := by exact_mod_cast ht'
  have hb : (1 + Real.log (t : ℝ)) ^ 2 ≤ 4 * (Real.log (t : ℝ)) ^ 2 := by
    nlinarith
  exact hb.trans (hh.trans (Real.rpow_le_rpow (Nat.cast_nonneg _)
    (show (t : ℝ) ≤ (t : ℝ) ^ 2 by nlinarith) he.le))

theorem spread_of_roster {k : ℕ} (hk : 2 ≤ k) (hloc : LocalPrecision k)
    (h : RosterAt k) : SpreadAt k := by
  intro ε he
  obtain ⟨G, hG, hg⟩ := glue_widths k hk
  obtain ⟨C, hC, hc⟩ := h (ε / 2) (half_pos he)
  let A := 2 * C + 2 * (2 : ℝ) ^ k
  have hA : 0 < A := by unfold A; positivity
  refine ⟨G * A, by positivity, ?_⟩
  filter_upwards [hc, copy_error_uniform hloc (half_pos he), glue_absorb (half_pos he),
    eventually_ge_atTop (2 : ℕ), eventually_ge_atTop (firstWidth k)] with t ht herr hl ht' ht0
  have hp : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hsize : firstWidth k ≤ 4 * t ^ 2 := by nlinarith
  let P := ((t : ℝ) ^ 2) ^ (1 + ε / 2)
  have hP : 0 ≤ P := by unfold P; positivity
  have hw (U : ℕ) (hu : InGrid k t U) :
      ∃ c : ℝ, familyMass k U (idealScore t) c ≤ A * P * (U : ℝ) ^ k := by
    obtain ⟨a, ha⟩ := ht U hu
    refine ⟨a, (family_of_roster hk ht' ((firstWidth_pos hk).trans_le hu.1) a).trans ?_⟩
    refine (add_le_add (mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left (herr U hu) (by norm_num : (0 : ℝ) ≤ 2))).trans_eq ?_
    unfold sparseBudget A P
    ring
  obtain ⟨a, ha⟩ := hg t ht' hsize (idealScore t) (A * P) (by positivity) hw
  refine ⟨a, ?_⟩
  intro B hb hbt
  refine (ha B hb hbt).trans ?_
  calc
    _ ≤ G * (((t : ℝ) ^ 2) ^ (ε / 2)) * (A * P) * (B : ℝ) ^ k := by gcongr
    _ = _ := by
      unfold sparseBudget P
      rw [show 1 + ε = ε / 2 + (1 + ε / 2) by ring,
        Real.rpow_add (pow_pos hp 2) (ε / 2) (1 + ε / 2)]
      ring

end MasterPackage.HardyLittlewood.PrimeRoot
