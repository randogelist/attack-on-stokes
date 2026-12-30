import CollatzReciprocal20.Spine.Drift
import CollatzReciprocal20.Spine.Terminal

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace CollatzRS20
open ConditionalClosure

private noncomputable def scale (j : ℕ) : ℝ := 2 ^ (50009 * j)

private theorem scale_pos (j : ℕ) : 0 < scale j := by
  unfold scale
  positivity

private theorem scale_eq (j : ℕ) :
    (precision j : ℝ) = scale j * 2^(50001*j) := by
  unfold precision scale
  push_cast
  rw [← pow_add, show 50009*j + 50001*j = 100010*j by omega]

private theorem mass_iff {j X : ℕ} (hX : 0 < X) (C : ℝ) :
    mass j X ≤ C * scale j ↔
      ((survivors j X).card : ℝ) * 2^(50001*j) ≤ C * X := by
  unfold mass
  rw [div_le_iff₀ (by positivity : 0 < (X:ℝ)), scale_eq,
      show scale j * 2^(50001*j) * ((survivors j X).card : ℝ) =
        scale j * (((survivors j X).card : ℝ) * 2^(50001*j)) by ac_rfl,
      show C * scale j * (X:ℝ) = scale j * (C * X) by ac_rfl]
  exact ⟨fun h => le_of_mul_le_mul_left h (scale_pos j),
    fun h => mul_le_mul_of_nonneg_left h (scale_pos j).le⟩

private theorem mass_small {j : ℕ} (hj : 1 ≤ j) :
    ∀ x < lowCut j, mass j x ≤ 8 * scale j := by
  intro x hx
  by_cases h : x = 0
  · rw [h]
    simp only [mass, Nat.cast_zero, div_zero]
    exact mul_nonneg (by norm_num) (scale_pos j).le
  apply (mass_iff (Nat.pos_of_ne_zero h) 8).mpr
  exact_mod_cast small_sample hj hx

private theorem log_window {j X : ℕ} (hX : 0 < X)
    (hx : X ≤ 2 ^ (2 * 2 ^ (50000*(j+1)))) :
    Real.log (X : ℝ) ≤ (2 * (2:ℝ)^50000) * scale j := by
  let k : ℕ := 2 * 2 ^ (50000*(j+1))
  have hk : (X:ℝ) ≤ 2^k := by
    unfold k
    exact_mod_cast hx
  have hh := Real.log_le_log (by positivity) hk
  rw [Real.log_pow] at hh
  have hl : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have he : (2:ℝ)^(50000*j) ≤ scale j := by
    unfold scale
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ ≤ (k:ℝ) * Real.log 2 := hh
    _ ≤ (k:ℝ) := mul_le_of_le_one_right (by positivity) hl
    _ = (2 * (2:ℝ)^50000) * 2^(50000*j) := by
      unfold k
      push_cast
      rw [show 50000*(j+1) = 50000 + 50000*j by omega, pow_add, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

private theorem extend_window {u x a b : ℝ} (h : u ≤ 8*b + 64*x)
    (hx : x ≤ a*b) : u ≤ (8 + 64*a)*b := by
  linarith

theorem bands_of_residue (mix : ResidueEstimate) : BandBound := by
  obtain ⟨J,hJ⟩ := mix
  let C : ℝ := 8 + 64 * (2 * (2:ℝ)^50000)
  refine ⟨C,max J 64,by unfold C; positivity,?_⟩
  intro j hj X hx
  obtain ⟨h0,h1⟩ := max_le_iff.mp hj
  by_cases h : X = 0
  · subst X
    simp [survivors]
  have hX := Nat.pos_of_ne_zero h
  apply (mass_iff hX C).mp
  have hb := barrier h1 (hJ j h0) (mul_nonneg (by norm_num) (scale_pos j).le)
    (mass_small (show 1 ≤ j by omega)) X
  exact extend_window hb (log_window hX hx)

theorem summability_of_residue (mix : ResidueEstimate) :
    COLLATZ_RECIPROCAL_SUMMABILITY_20 :=
  summability_of_bands (bands_of_residue mix)

end CollatzRS20
