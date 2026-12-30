import CollatzDeltaOne.Prefix
import CollatzDeltaOne.Spine.Cut

/-! No quantitative steering hypothesis is needed for strict positivity.
A lift must stay in the actual inverse tree of 4. Merely sharing a
forward orbit with 5 would not specify a depth of first arrival at 4. -/
namespace CollatzDeltaOne.Single
open CollatzAP Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1400000

private theorem hop {y : ℕ} (hy : y % 2 = 1) : orbit 3 (4*y+1) = H y := by
  have ha : H (4*y+1) = 6*y+2 := by unfold H; split <;> omega
  have hb : H (6*y+2) = 3*y+1 := by unfold H; split <;> omega
  have hc : H (3*y+1) = H y := by unfold H; split <;> split <;> omega
  simp only [orbit,ha,hb,hc]

private theorem move {s n : ℕ} (hn : n % 2 = 1) (ht : orbit (s+1) n = 4) (m : ℕ) :
    orbit (s+2*m+1) (pivot m n) = 4 := by
  induction m with
  | zero => simpa [pivot] using ht
  | succ m ih =>
    rw [show s + 2*(m+1)+1 = s+2*m+3 by omega,orbit_add]
    change orbit (s+2*m) (orbit 3 (4 * pivot m n + 1)) = 4
    rw [hop (pivot_odd m n hn),← orbit_succ_first]
    exact ih

theorem reach_any (d i : ℕ) :
    ∃ (s y : ℕ), y % 2 = 1 ∧ orbit (s+1) y = 4 ∧ y % (3^d) = i % (3^d) := by
  induction d with
  | zero => exact ⟨1,5,by decide,by decide,by simp only [pow_zero,Nat.mod_one]⟩
  | succ d ih =>
    obtain ⟨s,y,hy,ht,hr⟩ := ih
    let m := 3^d
    have hj : ∀ z, pivot m z % (3*m) = (z+m) % (3*m) := pivot_ternary_jump d
    have hm : 0 < m := pow_pos (by decide : 0 < (3:ℕ)) d
    rw [Nat.pow_succ' (m := 3) (n := d)]
    rcases ternary_residue_cover m i y hm hr with h0 | h1 | h2
    · exact ⟨s,y,hy,ht,h0⟩
    · exact ⟨s+2*m,pivot m y,pivot_odd m y hy,move hy ht m,(hj y).trans h1⟩
    · refine ⟨s+2*m+2*m,pivot m (pivot m y),pivot_odd m _ (pivot_odd m y hy),
        move (pivot_odd m y hy) (move hy ht m) m,?_⟩
      calc
        pivot m (pivot m y) % (3*m) = (pivot m y + m) % (3*m) := hj _
        _ = (pivot m y % (3*m) + m) % (3*m) := (Nat.mod_add_mod _ _ _).symm
        _ = ((y+m) % (3*m) + m) % (3*m) := by rw [hj]
        _ = (y+m+m) % (3*m) := Nat.mod_add_mod _ _ _
        _ = (y+2*m) % (3*m) := by rw [show y+m+m = y+2*m by omega]
        _ = i % (3*m) := h2

theorem one_term {s y : ℕ} (hy : y ∈ Inverse.layer s) (t : ℕ) :
    Inverse.factor s y * Inverse.atNode t y ≤ Inverse.weight (s+t) := by
  rw [Inverse.cut]
  refine Finset.single_le_sum (f := fun z => Inverse.factor s z * Inverse.atNode t z) ?_ hy
  intro n _
  refine mul_nonneg (Inverse.factor_nonneg _ _) ?_
  unfold Inverse.atNode
  exact Finset.sum_nonneg fun z _ => Inverse.factor_nonneg _ _

theorem site_mass {s y : ℕ} (hy : y ∈ Inverse.layer s)
    (hw : ∃ᶠ t in atTop, 1/1000 ≤ Inverse.atNode t y)
    {A : ℝ} (ha : Tendsto Inverse.mass atTop (𝓝 A)) :
    Inverse.factor s y * (1/1000) ≤ 4*A := by
  apply Inverse.lower_of_frequent ha
  intro ε he
  refine frequently_atTop.2 ?_
  intro N
  obtain ⟨t,ht,hn⟩ := (hw.and_eventually (eventually_ge_atTop N)).exists
  refine ⟨s+t, hn.trans (Nat.le_add_left _ _), ?_⟩
  exact (sub_le_self (Inverse.factor s y * (1/1000)) he.le).trans
    ((mul_le_mul_of_nonneg_left ht (Inverse.factor_nonneg s y)).trans (one_term hy t))

theorem positive_of_site {s y : ℕ} (hy : y ∈ Inverse.layer s)
    (hw : ∃ᶠ t in atTop, 1/1000 ≤ Inverse.atNode t y) :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY := by
  obtain ⟨A,ha,_,hu,ht⟩ := density_limit
  have hm := site_mass hy hw ha
  have hp : 0 < Inverse.factor s y :=
    div_pos (pow_pos (by norm_num : (0:ℝ) < 3) (Inverse.odds s y))
      (pow_pos (by norm_num : (0:ℝ) < 2) s)
  have hA : 0 < A := by linarith only [hm,hp]
  exact ⟨A/drift,div_pos hA drift_pos,hu,ht⟩

theorem positive_of_class (d i : ℕ)
    (hc : ∀ y : ℕ, 0 < y → y ≡ i [MOD 3^d] →
      ∃ᶠ t in atTop, 1/1000 ≤ Inverse.atNode t y) :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY := by
  obtain ⟨s,y,_,ht,hr⟩ := reach_any d i
  have hy := (Inverse.mem_layer_iff (s+1) y).mpr ht
  exact positive_of_site hy (hc y (Inverse.layer_positive hy) hr)

end CollatzDeltaOne.Single
