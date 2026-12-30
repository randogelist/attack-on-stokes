import CollatzDeltaOne.Positive.Trimmed.Bound

/-!
A smaller denominator for the density of ordinary predecessors of 1.

Only the number of odd departures matters for the modulus. The barrier
already bounds this number, so we match fewer ternary digits. We also
start earlier, retaining 1/8 instead of 1/4. The strict period bound
saves one doubling and pays for the smaller reserve exactly.
-/

noncomputable section
namespace CollatzDeltaOne.Positive.TowardOne
open Filter Topology Finset CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def digits (t : ℕ) : ℕ := (3*t+200)/5

private theorem good_wt {t : ℕ} (w : Word t) (h : Good w) : wt w ≤ digits t := by
  cases t with
  | zero => exact (wt_le w).trans (Nat.zero_le (digits 0))
  | succ t =>
    rw [Good] at h
    unfold digits
    omega

theorem good_congr {t x y : ℕ} (h : x ≡ y [MOD 3^digits t]) :
    mass (good t) x = mass (good t) y := by
  unfold mass
  refine sum_congr rfl ?_
  intro w hw
  have hw' := good_wt w (mem_filter.mp hw).2
  have hh := (h.of_dvd (pow_dvd_pow (3:ℕ) hw')).mul_left (2^t)
  have he : Legal x w ↔ Legal y w :=
    ⟨fun hx => hh.symm.trans hx, fun hy => hh.trans hy⟩
  simp only [he]

private theorem payment {K : ℝ} (hK : 0 ≤ K) {t : ℕ} (ht : 0 < t) :
    K / ((t:ℝ)+1)^2 ≤ K / (t:ℝ) - K / ((t+1:ℕ):ℝ) := by
  have hp : (0:ℝ) < t := by exact_mod_cast ht
  rw [Nat.cast_succ]
  calc
    _ ≤ K / ((t:ℝ) * (t+1)) := by
      apply div_le_div_of_nonneg_left hK (by positivity)
      nlinarith
    _ = _ := by field_simp <;> ring

/-- Keep the actual starting mass and subtract the tail only once. -/
theorem retain {T : ℕ} {K : ℝ} (hp : 0 < T) (hK : 0 ≤ K)
    (hs : ∀ t ≥ T, ∀ y : ℕ, value t y ≤ value (t+1) y + K / ((t:ℝ)+1)^2)
    (y t : ℕ) (ht : T ≤ t) :
    value T y - K / (T:ℝ) ≤ value t y := by
  have h : value T y - K / (T:ℝ) ≤ value t y - K / (t:ℝ) := by
    induction t, ht using Nat.le_induction with
    | base => exact le_rfl
    | succ t h ih => linarith only [ih, hs t h y, payment hK (hp.trans_le h)]
  exact h.trans (sub_le_self _ (div_nonneg hK (Nat.cast_nonneg _)))

/-- A single finite test at any chosen power of two. -/
theorem test {T : ℕ} {K : ℝ} (hp : 0 < T) (hK : 0 ≤ K)
    (hs : ∀ t ≥ T, ∀ y : ℕ, value t y ≤ value (t+1) y + K / ((t:ℝ)+1)^2)
    {A : ℝ} (ha : Tendsto Inverse.mass atTop (𝓝 A)) (k : ℕ) :
    (value T (4*2^k) - K / (T:ℝ)) / (2:ℝ)^k ≤ 4*A := by
  apply Inverse.lower_of_frequent ha
  intro ε he
  refine frequently_atTop.2 ?_
  intro N
  let t := T + N
  refine ⟨k+t, (Nat.le_add_left N T).trans (Nat.le_add_left t k), ?_⟩
  refine (sub_le_self _ he.le).trans ?_
  rw [div_le_iff₀ (by positivity : 0 < (2:ℝ)^k), mul_comm (Inverse.weight _)]
  exact (retain hp hK hs (4*2^k) t (Nat.le_add_right _ _)).trans
    ((value_upper _ _).trans (mass_le_weight _ k))

private theorem period_gain {k p : ℕ} (hk : k < p) :
    4 * (1 / (16 * (2:ℝ)^p)) ≤ (1/8) / (2:ℝ)^k := by
  have hh : (2:ℝ)^(k+1) ≤ 2^p := pow_le_pow_right₀ (by norm_num) hk
  rw [pow_succ] at hh
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hh]

theorem compressed {T : ℕ} {K : ℝ} (ht : 2 ≤ T) (hK : 0 ≤ K)
    (hk : K / (T:ℝ) ≤ 3/8)
    (hs : ∀ t ≥ T, ∀ y : ℕ, value t y ≤ value (t+1) y + K / ((t:ℝ)+1)^2) :
    ∃ δ : ℝ, floorAt (digits T) ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨y,hy,hi⟩ := high T ht
  obtain ⟨k,hp,he⟩ := reach_bounded hy (digits T)
  have hv : 1/2 ≤ value T (4*2^k) := by
    apply le_trans _ (value_lower T (4*2^k))
    rw [good_congr (t := T) he]
    exact hi
  obtain ⟨A,ha,_,hu,hl⟩ := density_limit
  refine ⟨A / drift, div_le_div_of_nonneg_right ?_ drift_pos.le, hu, hl⟩
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 4)
  refine (period_gain hp).trans (le_trans ?_ (test (T := T) (by omega) hK hs ha k))
  exact div_le_div_of_nonneg_right (by linarith only [hv,hk]) (by positivity)

def early (b : ℕ) : ℕ := 50000 + (2*b+2)/3
def rank (b : ℕ) : ℕ := digits (early b)

theorem rank_saving (b : ℕ) : 5 * rank b ≤ 150202 + 2*b := by
  unfold rank digits early
  omega

private theorem affordable (K : ℝ) (b : ℕ) (hb : 4*K ≤ (b:ℝ)) :
    K / (early b:ℝ) ≤ 3/8 := by
  have hh : 2 * (b:ℝ) ≤ 3 * (early b:ℝ) := by
    exact_mod_cast (show 2*b ≤ 3*early b by unfold early; omega)
  have hp : 0 < (early b:ℝ) := by
    exact_mod_cast (show 0 < early b by unfold early; omega)
  rw [div_le_iff₀ hp]
  linarith only [hb,hh]

def newRank : ℕ := rank ⌈4 * Effective.lossConstant⌉₊
def bound : ℝ := floorAt newRank

private theorem improves (b : ℕ) : floorAt (50000+b) < floorAt (rank b) := by
  have h : rank b - 1 < 50000+b-1 := by have := rank_saving b; omega
  have hp : 2 * (3:ℕ)^(rank b-1) < 2 * 3^(50000+b-1) :=
    Nat.mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by decide : 1 < (3:ℕ)) h) (by decide)
  unfold floorAt
  apply div_lt_div_of_pos_right _ drift_pos
  exact one_div_lt_one_div_of_lt (by positivity)
    (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by norm_num) hp) (by norm_num))

theorem beats_previous : Effective.floorValue < bound :=
  improves ⌈4 * Effective.lossConstant⌉₊

private theorem at_budget (K : ℝ) (hK : 0 ≤ K)
    (hs : ∀ t : ℕ, 50000 ≤ t → ∀ y : ℕ,
      value t y ≤ value (t+1) y + K / ((t:ℝ)+1)^2) (b : ℕ) (hb : 4*K ≤ (b:ℝ)) :
    ∃ δ : ℝ, floorAt (rank b) ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  have h : 50000 ≤ early b := Nat.le_add_right _ _
  exact compressed (le_trans (by decide : 2 ≤ (50000:ℕ)) h) hK
    (affordable K b hb) (fun t ht => hs t (h.trans ht))

theorem main : 0 < Effective.floorValue ∧ Effective.floorValue < bound ∧
    ∃ δ : ℝ, bound ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨hK,hs⟩ := Effective.uniform_loss
  exact ⟨Effective.main.1, beats_previous,
    at_budget _ hK hs _ (Nat.le_ceil (4 * Effective.lossConstant))⟩

#print axioms test
#print axioms beats_previous
#print axioms main

end CollatzDeltaOne.Positive.TowardOne
end
