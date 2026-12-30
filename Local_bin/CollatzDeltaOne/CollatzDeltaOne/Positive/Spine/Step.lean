import CollatzDeltaOne.Positive.Spine.Average
import CollatzDeltaOne.Positive.Spine.Persist
import CollatzDeltaOne.Positive.Spine.Transfer

/-! The two averages account for at most two changes of the free suffix.
The geometric term allows for the paths removed by the barrier. -/
namespace CollatzDeltaOne.Positive
open Filter Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

def clock (n : ℕ) : ℕ := n + n/80

def deviation (m : ℕ) : ℝ := cylMean (m+1) (fun y => |jointStep m y|)

def allowance (n : ℕ) : ℝ :=
  9 * 3^32 * ((n:ℝ)+1) *
    (deviation (n/80) + deviation (n/80+1) + (199/200:ℝ)^(n/80+1))

theorem allowance_le_cost :
    ∃ L : ℝ, ∀ᶠ n in atTop, allowance n ≤ cost L n := by
  obtain ⟨L,hL,h⟩ := jointStep_decay
  refine ⟨L, ?_⟩
  filter_upwards [eventually_ge_atTop (80:ℕ)] with n hn
  let m := n / 80
  have hm : 1 ≤ m := by unfold m; omega
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have he : deviation m ≤ L / (6 * (m:ℝ)^3) := h m hm (m+1) (by omega)
  have he' : deviation (m+1) ≤ L / (6 * (m:ℝ)^3) := by
    refine (h (m+1) (by omega) (m+1+1) (by omega)).trans ?_
    apply div_le_div_of_nonneg_left hL (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact pow_le_pow_left₀ hp.le (by push_cast; linarith) _
  unfold allowance cost
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine add_le_add ?_ le_rfl
  calc
    _ ≤ L / (6 * (m:ℝ)^3) + L / (6 * (m:ℝ)^3) := add_le_add he he'
    _ = L / (3 * (m:ℝ)^3) := by ring

theorem of_steps (G : ℕ → ℕ → ℝ)
    (hp : ∀ n a y : ℕ, y % 3^(clock n) = a % 3^(clock n) → G n a = G n y)
    (hm : ∀ n : ℕ, (3:ℝ)^(clock n) / 2 ≤ ∑ y ∈ range (3^(clock n)), G n y)
    (hu : ∀ n y : ℕ, 0 < y → G n y ≤ Inverse.atNode (clock n) y)
    (hd : ∀ᶠ n in atTop, ∀ y : ℕ, G n y - G (n+1) y ≤ allowance n) :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY := by
  obtain ⟨L,hL⟩ := allowance_le_cost
  have hd' : ∀ᶠ n in atTop, ∀ y : ℕ, G n y - G (n+1) y ≤ cost L n := by
    filter_upwards [hd,hL] with n hn hn' using fun y => (hn y).trans hn'
  obtain ⟨N,a,ha⟩ := persist G clock L (Eventually.of_forall hm) hd'
  have hb : ∀ y : ℕ, 0 < y → y % 3^(clock N) = a % 3^(clock N) →
      ∃ᶠ t : ℕ in atTop, (1:ℝ)/4 ≤ Inverse.atNode t y := by
    intro y hy he
    apply frequently_atTop.2
    intro M
    refine ⟨clock (M+N), ?_, (ha y (hp N a y he) (M+N) (by omega)).trans (hu _ y hy)⟩
    unfold clock
    omega
  obtain ⟨δ,hδ,hu',ht⟩ := from_residue (clock N) a hb
  have hpos := drift_pos
  exact ⟨δ, lt_of_lt_of_le (by positivity) hδ, hu', ht⟩

end
end CollatzDeltaOne.Positive
