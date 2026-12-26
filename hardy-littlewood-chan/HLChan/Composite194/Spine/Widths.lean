import HLChan.Composite194.Spine.Norm
import HLChan.Composite194.Spine.Grid
import HLChan.Composite194.Spine.Translation

/-! Recovering arbitrary widths, including x/2 < B ≤ x. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.Composite194

def ChanAt (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
    ∀ B : ℕ, 1 ≤ B → B ≤ x →
      chanMoment k x B ≤ C * (x : ℝ) ^ (1 + ε) * (B : ℝ) ^ k

def DyadicAt (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
    ∀ B : ℕ, 1 ≤ B → B ≤ x → IsDyadic B →
      chanMoment k x B ≤ C * (x : ℝ) ^ (1 + ε) * (B : ℝ) ^ k

theorem box_mono {B W : ℕ} (k : ℕ) (h : B ≤ W) : box k B ⊆ box k W := by
  intro s hs
  obtain ⟨hu, hc⟩ := Finset.mem_powersetCard.mp hs
  exact Finset.mem_powersetCard.mpr ⟨hu.trans (Finset.range_mono h), hc⟩

theorem moment_mono {B W : ℕ} (k x : ℕ) (h : B ≤ W) :
    chanMoment k x B ≤ chanMoment k x W := by
  unfold chanMoment
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum_of_subset_of_nonneg (box_mono k h) fun _ _ _ => sq_nonneg _

private theorem shift_subset {x B W : ℕ} (k : ℕ) (h : x + B ≤ W) :
    (box k B).image (shift x) ⊆ box k W := by
  intro u hu
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
  exact Finset.mem_powersetCard.mpr
    ⟨(shift_subset_range x hsub).trans (Finset.range_mono h), (shift_card x s).trans hcard⟩

/-- At the top width the translated shorter sum still fits inside width W. -/
theorem moment_cut {x B W : ℕ} (k y : ℕ) (h : x + B ≤ W) :
    chanMoment k x B ≤ 2 * chanMoment k (x + y) W + 2 * chanMoment k y W := by
  let v : Row := fun s => chanError ⟨shift x s⟩ y
  have hv : mass k B v ≤ chanMoment k y W := by
    have hs := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun s : Finset ℕ => chanError ⟨s⟩ y ^ 2) (shift_subset k h) (fun _ _ _ => sq_nonneg _)
    rw [Finset.sum_image (shift_injective x).injOn] at hs
    exact mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
  have he : raw x B = fun s => raw (x + y) B s - v s := by
    funext s
    exact chan_translate x y s
  rw [← raw_mass, he]
  exact (mass_sub_le k B (raw (x + y) B) v).trans (add_le_add
    (mul_le_mul_of_nonneg_left (moment_mono k (x + y) (show B ≤ W by omega)) (by norm_num))
    (mul_le_mul_of_nonneg_left hv (by norm_num)))

theorem dyadic_to_chan {k : ℕ} (h : DyadicAt k) : ChanAt k := by
  intro ε he
  obtain ⟨C, hC, hgrid⟩ := h ε he
  obtain ⟨n, hn⟩ := eventually_atTop.1 hgrid
  let D := C * (5 : ℝ) ^ (1 + ε) * (4 : ℝ) ^ k
  have hD : 0 < D := by unfold D; positivity
  refine ⟨4 * D, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop n] with x hx
  intro B hB hBx
  obtain ⟨hw, hw', hd⟩ := width_spec B hB
  have hup (y W : ℕ) (hxy : x ≤ y) (hy : y ≤ 5 * x) (hW : 1 ≤ W)
      (hWy : W ≤ y) (hWB : W ≤ 4 * B) (hdW : IsDyadic W) :
      chanMoment k y W ≤ D * (x : ℝ) ^ (1 + ε) * (B : ℝ) ^ k := by
    have hy' : (y : ℝ) ≤ 5 * (x : ℝ) := by exact_mod_cast hy
    have hW' : (W : ℝ) ≤ 4 * (B : ℝ) := by exact_mod_cast hWB
    refine (hn y (hx.trans hxy) W hW hWy hdW).trans ?_
    calc
      _ ≤ C * (5 * (x : ℝ)) ^ (1 + ε) * (4 * (B : ℝ)) ^ k := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hy' (by positivity)) hC.le)
          (pow_le_pow_left₀ (by positivity) hW' k) (by positivity) (by positivity)
      _ = _ := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) (Nat.cast_nonneg x), mul_pow]
        unfold D
        ring
  by_cases hwx : upperWidth B ≤ x
  · have hh := (moment_mono k x hw).trans
      (hup x (upperWidth B) le_rfl (by omega) (by omega) hwx (by omega) hd)
    have h0 : 0 ≤ D * (x : ℝ) ^ (1 + ε) * (B : ℝ) ^ k := by positivity
    linarith only [hh, h0]
  · let W := 2 * upperWidth B
    have hwide : x + B ≤ W := by unfold W; omega
    have hsmall : W ≤ 4 * B := by unfold W; omega
    have hdW : IsDyadic W := dyadic_double hd
    have h₁ := hup (x + W) W (by omega) (by omega) (by omega) (by omega) hsmall hdW
    have h₂ := hup W W (by omega) (by omega) (by omega) le_rfl hsmall hdW
    linarith only [moment_cut k W hwide, h₁, h₂]

end MasterPackage.HardyLittlewood.Composite194
