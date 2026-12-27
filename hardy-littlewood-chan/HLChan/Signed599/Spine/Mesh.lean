import HLChan.Spine.ChanDischarge
import HLChan.Signed599.Spine.Index

/-! From fixed rational powers of the length to all widths in Chan's mean square. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Filter
open scoped Classical

namespace MasterPackage.HardyLittlewood.Signed599

/-- The constant and threshold may depend on the fixed exponent j/m. -/
def FixedBox (k m j : ℕ) (e : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
    let B := ceilRoot m (x ^ j)
    ChanEndpoints.ordered ChanEndpoints.squareError k x B ≤
      C * (x : ℝ) ^ (1 + (e + ε)) * (B : ℝ) ^ k

open ChanEndpoints

theorem ordered_squareError_mono {B W : ℕ} (k x : ℕ) (h : B ≤ W) :
    ordered squareError k x B ≤ ordered squareError k x W := by
  have hs : (Finset.range B).powersetCard k ⊆ (Finset.range W).powersetCard k := by
    intro s hmem
    obtain ⟨hu, hc⟩ := Finset.mem_powersetCard.mp hmem
    exact Finset.mem_powersetCard.mpr ⟨hu.trans (Finset.range_mono h), hc⟩
  unfold ordered squareError
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _

/-- Take the first positive mesh point reaching B. The upper estimate is in
integer powers and includes both the bottom interval and ceiling rounding. -/
private theorem mesh_choice {m x B : ℕ} (hm : 0 < m) (hB : 1 ≤ B) (hBx : B ≤ x) :
    ∃ j : ℕ, 0 < j ∧ j ≤ m ∧ B ≤ ceilRoot m (x ^ j) ∧
      ceilRoot m (x ^ j) ^ m ≤ (2 * B) ^ m * x := by
  have hx : 0 < x := hB.trans hBx
  have hB0 : 0 < B := hB
  have hex : ∃ j : ℕ, 0 < j ∧ B ^ m ≤ x ^ j :=
    ⟨m, hm, Nat.pow_le_pow_left hBx m⟩
  let j := Nat.find hex
  obtain ⟨hj, hlo⟩ : 0 < j ∧ B ^ m ≤ x ^ j := Nat.find_spec hex
  have hjm : j ≤ m := Nat.find_min' hex ⟨hm, Nat.pow_le_pow_left hBx m⟩
  have hprev : x ^ (j - 1) ≤ B ^ m := by
    by_cases h : j = 1
    · rw [h, Nat.sub_self, pow_zero]
      exact pow_pos hB0 m
    · have hnot : ¬ (0 < j - 1 ∧ B ^ m ≤ x ^ (j - 1)) :=
        Nat.find_min hex (show j - 1 < j by omega)
      omega
  have hhi : x ^ j ≤ B ^ m * x := by
    calc
      x ^ j = x ^ (j - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel hj]
      _ ≤ _ := Nat.mul_le_mul_right x hprev
  obtain ⟨hw, hw'⟩ := ceilRoot_bounds hm (pow_pos hx j)
  refine ⟨j, hj, hjm, ?_, ?_⟩
  · apply le_of_not_gt
    intro hlt
    exact (not_lt_of_ge (hlo.trans hw')) (pow_lt_pow_left₀ hlt (Nat.zero_le _) hm.ne')
  · let W := ceilRoot m (x ^ j)
    change W ^ m ≤ (2 * B) ^ m * x
    by_cases h : 2 ≤ W
    · calc
        W ^ m ≤ (2 * (W - 1)) ^ m := Nat.pow_le_pow_left (by omega) m
        _ = 2 ^ m * (W - 1) ^ m := mul_pow _ _ _
        _ ≤ 2 ^ m * (B ^ m * x) := Nat.mul_le_mul_left _ (hw.le.trans hhi)
        _ = _ := by rw [mul_pow, mul_assoc]
    · have hp : 0 < (2 * B) ^ m * x := by positivity
      refine (Nat.pow_le_pow_left (show W ≤ 1 by omega) m).trans ?_
      rw [one_pow]
      exact hp

/-- Exchange the two natural exponents before absorbing the mesh spacing
into the real exponent δ. -/
private theorem mesh_power {k m W B x : ℕ} {δ : ℝ} (hm : 0 < m) (hx : 1 ≤ x)
    (hk : (k : ℝ) ≤ δ * (m : ℝ)) (hw : W ^ m ≤ (2 * B) ^ m * x) :
    (W : ℝ) ^ k ≤ (2 * (B : ℝ)) ^ k * (x : ℝ) ^ δ := by
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hw' : (W : ℝ) ^ m ≤ (2 * (B : ℝ)) ^ m * (x : ℝ) := by exact_mod_cast hw
  have hr : (x : ℝ) ^ k ≤ ((x : ℝ) ^ δ) ^ m := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg x), ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx' hk
  have hp : ((W : ℝ) ^ k) ^ m ≤ ((2 * (B : ℝ)) ^ k * (x : ℝ) ^ δ) ^ m := by
    calc
      _ = ((W : ℝ) ^ m) ^ k := by rw [← pow_mul, ← pow_mul, Nat.mul_comm k m]
      _ ≤ ((2 * (B : ℝ)) ^ m * (x : ℝ)) ^ k :=
        pow_le_pow_left₀ (by positivity) hw' k
      _ = ((2 * (B : ℝ)) ^ k) ^ m * (x : ℝ) ^ k := by
        rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm m k]
      _ ≤ ((2 * (B : ℝ)) ^ k) ^ m * ((x : ℝ) ^ δ) ^ m :=
        mul_le_mul_of_nonneg_left hr (by positivity)
      _ = _ := (mul_pow _ _ _).symm
  apply le_of_not_gt
  intro hlt
  exact (not_lt_of_ge hp) (pow_lt_pow_left₀ hlt (by positivity) hm.ne')

private theorem mesh_raise {k x B : ℕ} {δ C D : ℝ} (hCD : C ≤ D)
    (h : ordered squareError k x B ≤ C * (x : ℝ) ^ (1 + δ) * (B : ℝ) ^ k) :
    ordered squareError k x B ≤ D * (x : ℝ) ^ (1 + δ) * (B : ℝ) ^ k :=
  h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCD (by positivity)) (by positivity))

/-- Uniformize only the finitely many exponents in this mesh. -/
private theorem mesh_uniform {k m : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hm : ∀ j : ℕ, 0 < j → j ≤ m → FixedBox k m j 0) (r : ℕ) (hr : r ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ j : ℕ, 0 < j → j ≤ r →
      ordered squareError k x (ceilRoot m (x ^ j)) ≤
        C * (x : ℝ) ^ (1 + δ) * (ceilRoot m (x ^ j) : ℝ) ^ k := by
  induction r with
  | zero =>
    refine ⟨1, zero_lt_one, Eventually.of_forall ?_⟩
    intro x j hj hjr
    omega
  | succ r ih =>
    obtain ⟨C, hC, eC⟩ := ih (by omega)
    obtain ⟨D, hD, eD⟩ := hm (r + 1) (by omega) hr δ hδ
    simp only [zero_add] at eD
    refine ⟨C + D, add_pos hC hD, ?_⟩
    filter_upwards [eC, eD] with x hx hd
    intro j hj hjr
    by_cases hj' : j ≤ r
    · exact mesh_raise (le_add_of_nonneg_right hD.le) (hx j hj hj')
    · have he : j = r + 1 := by omega
      subst j
      exact mesh_raise (le_add_of_nonneg_left hC.le) hd

/-- Every fixed rational exponent suffices, with no uniformity across meshes. -/
theorem chan_of_mesh (hm : ∀ k : ℕ, 2 ≤ k → ∀ m j : ℕ, 0 < j → j ≤ m →
    FixedBox k m j 0) : CX_CHAN_MS := by
  apply chan_iff_controlled.mpr
  intro k hk ε hε
  have hδ := half_pos hε
  obtain ⟨m, hlarge⟩ := exists_nat_gt ((k : ℝ) / (ε / 2))
  have hm0 : 0 < m := by
    have h : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hlarge
    exact_mod_cast h
  have hk' : (k : ℝ) ≤ ε / 2 * (m : ℝ) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hδ).mp hlarge).le
  obtain ⟨C, hC, hgrid⟩ := mesh_uniform hδ (hm k hk m) m le_rfl
  refine ⟨C * (2 : ℝ) ^ k, by positivity, ?_⟩
  filter_upwards [hgrid] with x hx
  intro B hB hBx
  obtain ⟨j, hj, hjm, hw, hw'⟩ := mesh_choice hm0 hB hBx
  have hscale := mesh_power hm0 (hB.trans hBx) hk' hw'
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x from hB.trans hBx)
  have hexp : (x : ℝ) ^ (1 + ε) =
      (x : ℝ) ^ (1 + ε / 2) * (x : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_add hx0, show 1 + ε / 2 + ε / 2 = 1 + ε by ring]
  refine (ordered_squareError_mono k x hw).trans ((hx j hj hjm).trans ?_)
  refine (mul_le_mul_of_nonneg_left hscale
    (show 0 ≤ C * (x : ℝ) ^ (1 + ε / 2) by positivity)).trans_eq ?_
  rw [hexp, mul_pow (2 : ℝ) (B : ℝ)]
  ring

end MasterPackage.HardyLittlewood.Signed599
end
