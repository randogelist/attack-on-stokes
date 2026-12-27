import HLChan.PrimeRoot.Spine.Average
import HLChan.PrimeRoot.Spine.NormalizedBlocks
import HLChan.PrimeRoot.Spine.Rate

/-!
Comparison of the same center at every width up to 4X, and its
quantitative replacement by X. The center is selected at one small
exponent, then used at all larger exponents.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open MasterPackage.HardyLittlewood.Composite194
open scoped Classical BigOperators Topology

namespace MasterPackage.HardyLittlewood.PrimeRoot

theorem precision_positive {k : ℕ} (hk : 2 ≤ k) (h : LocalPrecision k) :
    ∀ᶠ t : ℕ in atTop, ∀ D ∈ family k (4 * t ^ 2), 0 < expectedHits D (t ^ 2) := by
  filter_upwards [h 1 zero_lt_one, eventually_ge_atTop (2 : ℕ),
    eventually_ge_atTop (firstWidth k)] with t hl ht hn
  have hh : 1 ≤ 4 * t ^ 2 := by nlinarith
  obtain ⟨hu, hb, hd⟩ := width_spec _ hh
  have hg : InGrid k t (upperWidth (4 * t ^ 2)) :=
    ⟨le_trans (by nlinarith : firstWidth k ≤ 4 * t ^ 2) hu, hb.trans_eq (by ring), hd⟩
  intro D hD
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (family_cover hk ht (hh.trans hu)
    (family_mono k hu hD))
  obtain ⟨_, hp, _, hf, _⟩ := hl _ hg w hw
  exact hp.trans_le hf

def Fits (k : ℕ) (δ C : ℝ) (m : ℕ → ℝ) (t : ℕ) : Prop :=
  ∀ B : ℕ, 1 ≤ B → B ≤ 4 * t ^ 2 →
    familyMass k B (idealScore t) (m t) ≤ C * sparseBudget k t B δ

theorem choose_centers {k : ℕ} (hs : SpreadAt k) {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ → ℝ, ∀ᶠ t : ℕ in atTop, Fits k δ C m t := by
  obtain ⟨C, hC, hc⟩ := hs δ hd
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc
  have hp (t : ℕ) : ∃ c : ℝ, N ≤ t → ∀ B : ℕ, 1 ≤ B → B ≤ 4 * t ^ 2 →
      familyMass k B (idealScore t) c ≤ C * sparseBudget k t B δ := by
    by_cases h : N ≤ t
    · obtain ⟨c, hh⟩ := hN t h
      exact ⟨c, fun _ => hh⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose m hm using hp
  exact ⟨C, hC, m, eventually_atTop.2 ⟨N, hm⟩⟩

private theorem scale_parent (k t : ℕ) (δ : ℝ) :
    sparseBudget k (2 * t) (t ^ 2) δ =
      (4 : ℝ) ^ (1 + δ) * sparseBudget k t (t ^ 2) δ := by
  unfold sparseBudget
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow (2 : ℝ) (t : ℝ) 2,
    show (2 : ℝ) ^ 2 = 4 by norm_num,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg _), mul_assoc]

private theorem scale_child (k t : ℕ) (δ : ℝ) :
    sparseBudget k t (4 * t ^ 2) δ =
      (4 : ℝ) ^ k * sparseBudget k t (t ^ 2) δ := by
  unfold sparseBudget
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow (4 : ℝ) _ k]
  ring

theorem centers_step {k : ℕ} (hk : 2 ≤ k) (hloc : LocalPrecision k)
    {δ C : ℝ} (hC : 0 < C) {m : ℕ → ℝ} (hf : ∀ᶠ t : ℕ in atTop, Fits k δ C m t) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ t : ℕ in atTop,
      (m (2 * t) - 4 * m t) ^ 2 ≤ A * ((t : ℝ) ^ 2) ^ (1 + δ) := by
  obtain ⟨K, hK, hsize⟩ := family_size k hk
  obtain ⟨N, hN⟩ := eventually_atTop.1 hf
  refine ⟨K * C * (2 * (4 : ℝ) ^ (1 + δ) + 128 * 4 ^ k), by positivity, ?_⟩
  filter_upwards [precision_positive hk hloc, eventually_ge_atTop (firstWidth k),
    eventually_ge_atTop N] with t hp ht hn
  have ht1 : 1 ≤ t := (firstWidth_pos hk).trans_le ht
  have ht2 : firstWidth k ≤ t ^ 2 := ht.trans (by nlinarith)
  have hx : 1 ≤ t ^ 2 := (firstWidth_pos hk).trans_le ht2
  have hb := hN (2 * t) (by omega) (t ^ 2) hx (by nlinarith)
  have ha := hN t hn (4 * t ^ 2) (by omega) le_rfl
  rw [scale_parent] at hb
  rw [scale_child] at ha

  have hsum := (normalized_step k t ht1 hp (m t) (m (2 * t))).trans
    (add_le_add (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 128)))
  have ht' : 0 < ((t ^ 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < t ^ 2 from hx)
  apply (mul_le_mul_iff_right₀ (pow_pos ht' k)).mp
  refine (mul_le_mul_of_nonneg_right (hsize _ ht2) (sq_nonneg _)).trans ?_
  rw [mul_assoc K]
  refine (mul_le_mul_of_nonneg_left hsum hK.le).trans_eq ?_
  unfold sparseBudget
  ring

theorem fixed_of_spread {k : ℕ} (hk : 2 ≤ k) (hloc : LocalPrecision k)
    (hlim : CenterLimit k) (hs : SpreadAt k) : FixedAt k 4 := by
  intro ε he
  let δ := min ε (1 / 2)
  have hd : 0 < δ := lt_min he (by norm_num)
  have hd' : δ ≤ 1 / 2 := min_le_right _ _
  have hδε : δ ≤ ε := min_le_left _ _
  obtain ⟨C, hC, m, hf⟩ := choose_centers hs hd
  have hm : Tendsto (fun t : ℕ => m t / (t : ℝ) ^ 2) atTop (𝓝 1) := by
    refine hlim m ⟨C, hC, ?_⟩
    filter_upwards [hf, eventually_ge_atTop (1 : ℕ)] with t ht ht1
    have hu : 1 ≤ (t : ℝ) := by exact_mod_cast ht1
    refine (ht (t ^ 2) (by nlinarith) (by omega)).trans ?_
    unfold sparseBudget
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le
        (one_le_pow₀ hu) (add_le_add le_rfl hd')) (by positivity)) hC.le
  obtain ⟨A, hA, ha⟩ := centers_step hk hloc hC hf
  obtain ⟨R, hR, hr⟩ := center_rate m hd' hA hm ha
  refine ⟨2 * C + 2 * R, by positivity, ?_⟩
  filter_upwards [hf, hr, eventually_ge_atTop (1 : ℕ)] with t ht hrate ht1
  intro B hb hbt
  have hu : 1 ≤ (t : ℝ) := by exact_mod_cast ht1
  refine (familyMass_recenter k B (idealScore t) (m t) _).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left (ht B hb hbt) (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrate (by norm_num : (0 : ℝ) ≤ 2))
      (by positivity : 0 ≤ (B : ℝ) ^ k))).trans ?_
  calc
    _ = (2 * C + 2 * R) * sparseBudget k t B δ := by unfold sparseBudget; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le
        (one_le_pow₀ hu) (add_le_add le_rfl hδε)) (by positivity)) (by positivity)

end MasterPackage.HardyLittlewood.PrimeRoot
