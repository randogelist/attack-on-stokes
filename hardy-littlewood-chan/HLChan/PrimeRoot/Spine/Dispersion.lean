import HLChan.PrimeRoot.Spine.Power
import HLChan.PrimeRoot.Spine.Rank

/-! The integer test and variance of the actual unpadded scores. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open MasterPackage.HardyLittlewood.Composite194
open scoped Classical BigOperators Topology

namespace MasterPackage.HardyLittlewood.PrimeRoot

def rosterMass (k t U : ℕ) (c : ℝ) : ℝ :=
  ((min t U : ℕ) : ℝ) * ∑ D ∈ roster k t U, ((score k t D : ℝ) - c) ^ 2

def RosterAt (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ t : ℕ in atTop, ∀ U : ℕ, InGrid k t U →
      ∃ c : ℝ, rosterMass k t U c ≤ C * sparseBudget k t U ε

def ROSTER_VARIANCE : Prop := ∀ k : ℕ, 2 ≤ k → RosterAt k

theorem roster_card_le (k t U : ℕ) : (roster k t U).card ≤ U ^ k := by
  unfold roster
  refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
  rw [Finset.card_powersetCard, Nat.card_Icc, show U + 1 - 1 = U by omega]
  exact Nat.choose_le_pow U k

private theorem depth_le {k t U L : ℕ} (ht : 2 ≤ t) (hu : U ≤ 8 * t ^ 2)
    (hn : 1 ≤ (roster k t U).card) (hl : padSize k t U = 2 ^ L) :
    (L : ℝ) ≤ (((1 + 4 * k : ℕ) : ℝ) / Real.log 2) * Real.log ((t : ℝ) ^ 2) := by
  have hx : 2 ≤ t ^ 2 := by nlinarith
  have hu' : U ≤ (t ^ 2) ^ 4 := by
    have hh := Nat.pow_le_pow_left hx 3
    rw [pow_succ (t ^ 2) 3]
    exact hu.trans (Nat.mul_le_mul_right _ hh)
  have he : 2 ^ L ≤ (t ^ 2) ^ (1 + 4 * k) := by
    rw [← hl, pow_add, pow_one, pow_mul (t ^ 2) 4 k]
    exact ((width_spec _ hn).2.1).trans
      (Nat.mul_le_mul hx ((roster_card_le k t U).trans (Nat.pow_le_pow_left hu' k)))
  have he' : (2 : ℝ) ^ L ≤ ((t : ℝ) ^ 2) ^ (1 + 4 * k) := by exact_mod_cast he
  have hh := Real.log_le_log (by positivity) he'
  rw [Real.log_pow, Real.log_pow] at hh
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  exact hh

theorem depth_absorption (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ U : ℕ, U ≤ 8 * t ^ 2 → 1 ≤ (roster k t U).card →
      ∀ L : ℕ, padSize k t U = 2 ^ L → (L : ℝ) ^ 2 ≤ ((t : ℝ) ^ 2) ^ ε := by
  let d := (((1 + 4 * k : ℕ) : ℝ) / Real.log 2)
  filter_upwards [eventual_squares (ChanEndpoints.absorb_log_power 2 (d ^ 2) he),
    eventually_ge_atTop (2 : ℕ)] with t h ht
  intro U hu hn L hl
  have hL : (L : ℝ) ≤ d * Real.log ((t : ℝ) ^ 2) := depth_le ht hu hn hl
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg L) hL 2
  rw [mul_pow] at hsq
  rw [Nat.cast_pow] at h
  exact hsq.trans h

private theorem centered_label {k t U : ℕ} (hn : 1 ≤ (roster k t U).card) :
    ∃ c : ℝ, (∑ i ∈ Finset.range (padSize k t U),
      (labelReal k t U (orderedRow k t U) i - c)) = 0 := by
  have hp : 0 < padSize k t U := hn.trans (width_spec _ hn).1
  have hp' : (padSize k t U : ℝ) ≠ 0 := by positivity
  refine ⟨(∑ i ∈ Finset.range (padSize k t U), labelReal k t U (orderedRow k t U) i) /
    (padSize k t U : ℝ), ?_⟩
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_range,
    mul_div_cancel₀ _ hp', sub_self]

theorem roster_of_edges {k t U L : ℕ} (hn : 1 ≤ (roster k t U).card)
    (hl : padSize k t U = 2 ^ L) :
    ∃ c : ℝ, rosterMass k t U c ≤
      ((L : ℝ) ^ 2 / 2) * (sparseEnergy k t U (orderedRow k t U) : ℝ) := by
  obtain ⟨c, hc⟩ := centered_label hn
  refine ⟨c, le_trans ?_ (sparse_variance k t U (orderedRow k t U) hl c hc)⟩
  exact mul_le_mul_of_nonneg_left
    (roster_pad_bounds k t U hn (fun D => ((score k t D : ℝ) - c) ^ 2)
      (fun _ => sq_nonneg _)).1 (Nat.cast_nonneg _)

theorem edges_of_roster (k t U : ℕ) (c : ℝ) :
    (sparseEnergy k t U (orderedRow k t U) : ℝ) ≤ 16 * rosterMass k t U c := by
  by_cases hn : 1 ≤ (roster k t U).card
  · have hb := (roster_pad_bounds k t U hn (fun D => ((score k t D : ℝ) - c) ^ 2)
      (fun _ => sq_nonneg _)).2
    refine (sparse_le_deviations k t U (orderedRow k t U) c).trans ?_
    have hw := mul_le_mul_of_nonneg_left hb
      (show (0 : ℝ) ≤ 8 * ((min t U : ℕ) : ℝ) by positivity)
    exact hw.trans_eq (by unfold rosterMass; ring)
  · have hz : roster k t U = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [sparseEnergy, label, rosterMass, orderedRow, hz]

theorem edge_iff_roster (k : ℕ) : EdgeAt k ↔ RosterAt k := by
  constructor
  · intro h ε he
    obtain ⟨C, hC, hu⟩ := h (ε / 2) (half_pos he)
    refine ⟨C, hC, ?_⟩
    filter_upwards [hu, depth_absorption k (half_pos he),
      eventually_ge_atTop (2 : ℕ)] with t hv hd ht
    intro U hU
    by_cases hn : 1 ≤ (roster k t U).card
    · obtain ⟨L, hL⟩ := (width_spec _ hn).2.2
      obtain ⟨c, hc⟩ := roster_of_edges hn hL
      have hp : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
      have hd' : (L : ℝ) ^ 2 / 2 ≤ ((t : ℝ) ^ 2) ^ (ε / 2) :=
        (half_le_self (sq_nonneg _)).trans (hd U hU.2.1 hn L hL)
      refine ⟨c, hc.trans ((mul_le_mul hd' (hv U hU) (Nat.cast_nonneg _)
        (by positivity)).trans_eq ?_)⟩
      unfold sparseBudget
      rw [show 1 + ε = ε / 2 + (1 + ε / 2) by ring,
        Real.rpow_add (pow_pos hp 2) (ε / 2) (1 + ε / 2)]
      ring
    · have hz : roster k t U = ∅ := Finset.card_eq_zero.mp (by omega)
      refine ⟨0, ?_⟩
      rw [rosterMass, hz, Finset.sum_empty, mul_zero]
      exact mul_nonneg hC.le (sparse_budget_nonneg k t U ε)
  · intro h ε he
    obtain ⟨C, hC, hu⟩ := h ε he
    refine ⟨16 * C, by positivity, ?_⟩
    filter_upwards [hu] with t hv
    intro U hU
    obtain ⟨c, hc⟩ := hv U hU
    exact (edges_of_roster k t U c).trans
      ((mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 16)).trans_eq
        (mul_assoc _ _ _).symm)

theorem sparse_iff_roster {k : ℕ} (hk : 2 ≤ k) : SparseAt k ↔ RosterAt k :=
  (sparse_iff_edge hk).trans (edge_iff_roster k)

theorem SPARSE_ROOT_IFF_ROSTER : SPARSE_ROOT ↔ ROSTER_VARIANCE :=
  ⟨fun h k hk => (sparse_iff_roster hk).mp (h k hk),
   fun h k hk => (sparse_iff_roster hk).mpr (h k hk)⟩

end MasterPackage.HardyLittlewood.PrimeRoot
