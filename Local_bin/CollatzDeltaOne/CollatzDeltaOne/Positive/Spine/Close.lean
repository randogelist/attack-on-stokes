import CollatzDeltaOne.Positive.Spine.Orbit
import CollatzDeltaOne.Positive.Spine.Cuts
import CollatzDeltaOne.Positive.Spine.Survival
import CollatzDeltaOne.Prefix

/-!
Select a single unit residue with large surviving mass after the total
remaining loss has become small. Its representative 4 * 2^k stays fixed
while the depth grows, so the cost 2^k cannot destroy strict positivity.
-/

noncomputable section
namespace CollatzDeltaOne.Positive
open Filter Topology Finset CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

def value (t y : ℕ) : ℝ := cut (t - t/100) (t/100) y

theorem mass_congr {t x y : ℕ} (S : Finset (Word t)) (h : x ≡ y [MOD 3^t]) :
    mass S x = mass S y := by
  unfold mass
  refine sum_congr rfl ?_
  intro w _
  have hh := (h.of_dvd (pow_dvd_pow (3:ℕ) (wt_le w))).mul_left (2^t)
  have he : Legal x w ↔ Legal y w :=
    ⟨fun hx => hh.symm.trans hx, fun hy => hh.trans hy⟩
  simp only [he]

theorem value_lower (t y : ℕ) : mass (good t) y ≤ value t y := by
  have hh := cut_lower (t - t/100) (t/100) y
  rw [Nat.add_sub_of_le (Nat.div_le_self t 100)] at hh
  exact hh

theorem value_upper (t y : ℕ) : value t y ≤ mass (univ : Finset (Word t)) y := by
  have hh := cut_upper (t - t/100) (t/100) y
  rw [Nat.add_sub_of_le (Nat.div_le_self t 100)] at hh
  exact hh

private theorem payment {K : ℝ} (hK : 0 ≤ K) {t : ℕ} (ht : 0 < t) :
    K / ((t:ℝ)+1)^2 ≤ K / (t:ℝ) - K / ((t+1:ℕ):ℝ) := by
  have hp : (0:ℝ) < t := by exact_mod_cast ht
  rw [Nat.cast_succ]
  calc
    _ ≤ K / ((t:ℝ) * (t+1)) := by
      apply div_le_div_of_nonneg_left hK (by positivity)
      nlinarith
    _ = _ := by field_simp <;> ring

private theorem persist {K : ℝ} (hK : 0 ≤ K) {T y : ℕ}
    (hp : 0 < T) (hk : K / (T:ℝ) ≤ 1/4) (hi : 1/2 ≤ value T y)
    (hs : ∀ t ≥ T, value t y ≤ value (t+1) y + K / ((t:ℝ)+1)^2) :
    ∀ t ≥ T, 1/4 ≤ value t y := by
  have ht : ∀ t ≥ T, value T y - K / (T:ℝ) ≤ value t y - K / (t:ℝ) := by
    intro t h
    induction t, h using Nat.le_induction with
    | base => exact le_rfl
    | succ t h ih =>
      linarith only [ih, hs t h, payment hK (hp.trans_le h)]
  intro t h
  have hn : 0 ≤ K / (t:ℝ) := div_nonneg hK (Nat.cast_nonneg _)
  linarith only [ht t h, hi, hk, hn]

/-- A numerical lower bound once the tail is small at depth T.
The exponent uses a full unit period and is independent of the selected residue. -/
def floorAt (T : ℕ) : ℝ := 1 / (16 * (2:ℝ)^(2 * 3^(T-1))) / drift

theorem floorAt_pos (T : ℕ) : 0 < floorAt T :=
  div_pos (by positivity) drift_pos

/-- Only need to reach a residue modulo 3^q if it determines the good mass. -/
theorem weight_at_rank {T q : ℕ}
    (hc : ∀ {x y : ℕ}, x ≡ y [MOD 3^q] → mass (good T) x = mass (good T) y)
    (hT : 2 ≤ T) {K : ℝ} (hK : 0 ≤ K) (hk : K / (T:ℝ) ≤ 1/4)
    (hs : ∀ t ≥ T, ∀ y : ℕ, value t y ≤ value (t+1) y + K / ((t:ℝ)+1)^2) :
    ∀ᶠ u in atTop, 4 * (1 / (16 * (2:ℝ)^(2 * 3^(q-1)))) ≤ Inverse.weight u := by
  have hp : 0 < T := by omega
  obtain ⟨y,hy,hi⟩ := high T hT
  obtain ⟨k,hk',he⟩ := reach_bounded hy q
  have hv : 1/2 ≤ value T (4*2^k) := by
    apply le_trans _ (value_lower T (4*2^k))
    rw [hc he]
    exact hi
  have hh := persist hK hp hk hv (fun t ht => hs t ht (4*2^k))
  filter_upwards [eventually_ge_atTop (k+T)] with u hU
  have ha : 1/4 ≤ (2:ℝ)^k * Inverse.weight u := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ u by omega)
    calc
      _ ≤ value t (4*2^k) := hh t (by omega)
      _ ≤ mass (univ : Finset (Word t)) (4*2^k) := value_upper _ _
      _ ≤ (2:ℝ)^k * Inverse.weight (k+t) := mass_le_weight _ k
  have hw : 0 ≤ Inverse.weight u := by
    unfold Inverse.weight
    exact sum_nonneg fun _ _ => by positivity
  have he' : (2:ℝ)^k * Inverse.weight u ≤ (2:ℝ)^(2 * 3^(q-1)) * Inverse.weight u :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk'.le) hw
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [ha, he']

theorem weight_at {T : ℕ} (hT : 2 ≤ T) {K : ℝ} (hK : 0 ≤ K) (hk : K / (T:ℝ) ≤ 1/4)
    (hs : ∀ t ≥ T, ∀ y : ℕ, value t y ≤ value (t+1) y + K / ((t:ℝ)+1)^2) :
    ∀ᶠ u in atTop, 4 * (1 / (16 * (2:ℝ)^(2 * 3^(T-1)))) ≤ Inverse.weight u :=
  weight_at_rank (q := T) (fun {_ _} he => mass_congr (good T) he) hT hK hk hs

theorem close_at_rank {T q : ℕ}
    (hc : ∀ {x y : ℕ}, x ≡ y [MOD 3^q] → mass (good T) x = mass (good T) y)
    (hT : 2 ≤ T) {K : ℝ} (hK : 0 ≤ K) (hk : K / (T:ℝ) ≤ 1/4)
    (hs : ∀ t ≥ T, ∀ y : ℕ, value t y ≤ value (t+1) y + K / ((t:ℝ)+1)^2) :
    ∃ δ : ℝ, floorAt q ≤ δ ∧ δ ≤ 1 ∧ Filter.Tendsto share atTop (𝓝 δ) := by
  obtain ⟨A,hm,_,hu,ht⟩ := density_limit
  refine ⟨A / drift, div_le_div_of_nonneg_right ?_ drift_pos.le, hu, ht⟩
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 4)
  apply Inverse.lower_of_frequent hm
  intro ε he
  apply Eventually.frequently
  filter_upwards [weight_at_rank hc hT hK hk hs] with u hu'
  exact (sub_le_self _ he.le).trans hu'

theorem close_at {T : ℕ} (hT : 2 ≤ T) {K : ℝ} (hK : 0 ≤ K) (hk : K / (T:ℝ) ≤ 1/4)
    (hs : ∀ t ≥ T, ∀ y : ℕ, value t y ≤ value (t+1) y + K / ((t:ℝ)+1)^2) :
    ∃ δ : ℝ, floorAt T ≤ δ ∧ δ ≤ 1 ∧ Filter.Tendsto share atTop (𝓝 δ) :=
  close_at_rank (q := T) (fun {_ _} he => mass_congr (good T) he) hT hK hk hs

theorem close (h : ∃ K : ℝ, 0 ≤ K ∧ ∃ N : ℕ, ∀ t ≥ N, ∀ y : ℕ,
    value t y ≤ value (t+1) y + K / ((t:ℝ)+1)^2) :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY := by
  obtain ⟨K,hK,N,hs⟩ := h
  obtain ⟨B,hB⟩ := exists_nat_gt (4*K)
  let T := N+B+2
  have hT : 2 ≤ T := by dsimp [T]; omega
  have hN : N ≤ T := by dsimp [T]; omega
  have hp : 0 < T := by omega
  have hk : K / (T:ℝ) ≤ 1/4 := by
    have hu : (B:ℝ) ≤ T := by exact_mod_cast (show B ≤ T by dsimp [T]; omega)
    rw [div_le_iff₀ (show (0:ℝ) < T by exact_mod_cast hp)]
    linarith only [hu,hB]
  obtain ⟨δ,hd,hu,ht⟩ := close_at hT hK hk (fun t ht => hs t (hN.trans ht))
  exact ⟨δ, (floorAt_pos T).trans_le hd, hu, ht⟩

end CollatzDeltaOne.Positive
end
