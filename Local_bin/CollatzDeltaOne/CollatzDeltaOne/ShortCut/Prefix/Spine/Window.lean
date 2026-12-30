import CollatzDeltaOne.Prefix
import CollatzDeltaOne.Spine.Witness

/-!
Bounded tests for the ordinary map. A prefix of length X includes X.
The abstract limit argument follows the rational inverse-mass criterion.
-/
namespace CollatzDeltaOne.ShortCut.Prefix
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem dyadic_cofinal : Tendsto (fun j : ℕ => (2:ℕ)^j) atTop atTop := by
  refine tendsto_atTop.2 fun N => ?_
  filter_upwards [eventually_ge_atTop N] with j hj
  have hpow : j < (2:ℕ)^j := Nat.lt_two_pow_self
  exact hj.trans hpow.le

theorem share_as_card (X : ℕ) :
    share X = ((Inverse.hits X).card : ℝ) / X := by
  unfold share
  rw [hits_count]

theorem bounded_subset (X T : ℕ) : witnessed X T ⊆ Inverse.hits X := by
  intro n hn
  obtain ⟨hn', k, _, hk⟩ := (mem_witnessed X T n).mp hn
  obtain ⟨hp,hu⟩ := Finset.mem_Icc.mp hn'
  exact (mem_hits X n).mpr ⟨hu,hp,k,hk⟩

theorem bounded_le (X T : ℕ) :
    ((witnessed X T).card : ℝ) / X ≤ share X := by
  rw [share_as_card]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card (bounded_subset X T))) (Nat.cast_nonneg X)

theorem full_window (X : ℕ) :
    ∃ T : ℕ, ((witnessed X T).card : ℝ) / X = share X := by
  obtain ⟨T,ht⟩ := witnessed_eq X
  refine ⟨T,?_⟩
  rw [ht, share_as_card]

/-- A non-strict bound on a known limit is equivalent to strict tests at
cofinal indices with vanishing slack. This includes the equality case. -/
theorem lower_iff_windows {m : ℕ → ℝ} {a b : ℝ} (h : Tendsto m atTop (𝓝 a)) :
    b ≤ a ↔ ∀ d : ℕ, ∃ t : ℕ, d ≤ t ∧ b < m t + 1 / ((d:ℝ)+1) := by
  constructor
  · intro hb d
    have hpos : (0:ℝ) < 1 / ((d:ℝ)+1) := by positivity
    have hlo : b - 1 / ((d:ℝ)+1) < a := (sub_lt_self _ hpos).trans_le hb
    obtain ⟨t,ht,hu⟩ := ((eventually_ge_atTop d).and (h.eventually (lt_mem_nhds hlo))).exists
    exact ⟨t,ht,sub_lt_iff_lt_add.mp hu⟩
  · intro test
    by_contra! hgt
    let ε := (b - a) / 2
    have he : 0 < ε := half_pos (sub_pos.mpr hgt)
    obtain ⟨N,hN⟩ := eventually_atTop.1
      (h.eventually (gt_mem_nhds (lt_add_of_pos_right a he)))
    obtain ⟨j,hj⟩ := exists_nat_gt (1 / ε)
    let d := max j N
    have hjd : (j : ℝ) ≤ d := Nat.cast_le.mpr (le_max_left j N)
    have hsmall : (1:ℝ) / ((d:ℝ)+1) < ε := by
      have hh := (div_lt_iff₀ he).mp hj
      apply (div_lt_iff₀ (by positivity : 0 < (d:ℝ)+1)).mpr
      linarith only [hh,he,mul_le_mul_of_nonneg_right hjd he.le]
    obtain ⟨t,ht,hb⟩ := test d
    have hu : m t < a + ε := hN t ((le_max_right j N).trans ht)
    have heq : a + ε + ε = b := by unfold ε; ring
    exact (lt_irrefl b) (hb.trans_le ((add_lt_add hu hsmall).le.trans_eq heq))

end CollatzDeltaOne.ShortCut.Prefix
