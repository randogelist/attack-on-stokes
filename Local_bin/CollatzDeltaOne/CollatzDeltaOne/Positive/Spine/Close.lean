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
  obtain ⟨y,hy,hi⟩ := high T hT
  obtain ⟨k,he⟩ := reach hy T
  have hv : 1/2 ≤ value T (4*2^k) := by
    apply le_trans _ (value_lower T (4*2^k))
    rw [mass_congr (good T) he]
    exact hi
  have hh := persist hK hp hk hv (fun t ht => hs t (hN.trans ht) _)
  obtain ⟨A,hm,_,hu,ht⟩ := density_limit
  have ha : 1/4 ≤ (2:ℝ)^k * (4*A) := by
    apply ge_of_tendsto ((hm.const_mul 4).const_mul ((2:ℝ)^k))
    filter_upwards [eventually_ge_atTop (k+T)] with u hU
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ u by omega)
    calc
      _ ≤ value t (4*2^k) := hh t (by omega)
      _ ≤ mass (univ : Finset (Word t)) (4*2^k) := value_upper _ _
      _ ≤ (2:ℝ)^k * Inverse.weight (k+t) := mass_le_weight _ k
      _ ≤ (2:ℝ)^k * (4 * Inverse.mass (k+t)) :=
        mul_le_mul_of_nonneg_left (Inverse.weight_le _) (by positivity)
  have hA : 0 < A := by
    by_contra! hA
    have hn : (2:ℝ)^k * (4*A) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hA)
    linarith only [ha,hn]
  exact ⟨A / drift, div_pos hA drift_pos, hu, ht⟩

end CollatzDeltaOne.Positive
end
