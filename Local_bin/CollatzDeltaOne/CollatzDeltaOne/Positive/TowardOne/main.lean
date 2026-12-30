import CollatzDeltaOne.Positive.Windows.Central
import CollatzDeltaOne.Positive.Windows.Refined
import CollatzDeltaOne.Positive.Windows.Staged
import CollatzDeltaOne.Positive.TowardOne.Shift
import CollatzDeltaOne.Positive.Trimmed.Optimized.Threshold
import CollatzDeltaOne.Positive.Trimmed.Optimized.Budget
import CollatzDeltaOne.GoodPaths.Core
import CollatzDeltaOne.Positive.Cubic.Spine.Fiber
import CollatzDeltaOne.Positive.TowardOne.Linear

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

/-! Add independent inverse branches at their actual harmonic prices.
At each node either stop with a finite estimate, or refine to its
children. Taking the maximum avoids double counting their descendants.
-/

def harmonic (u y : ℕ) : ℝ := ∑ n ∈ GoodPaths.fiber u y, (n:ℝ)⁻¹

private theorem harmonic_add (s u y : ℕ) :
    harmonic (s+u) y = ∑ z ∈ GoodPaths.fiber s y, harmonic u z := by
  unfold harmonic
  rw [GoodPaths.fiber_add, sum_biUnion (GoodPaths.fiber_disjoint s u y)]

private theorem node_price (t y : ℕ) (hy : 0 < y) :
    value t y / (y:ℝ) ≤ harmonic t y := by
  have he : mass (univ : Finset (Word t)) y = Inverse.atNode t y := by
    refine Eq.trans ?_ (Cubic.word_sum t y hy)
    unfold mass
    refine sum_congr rfl ?_
    intro w _
    have hl : Legal y w ↔ Cubic.legal w y := Iff.rfl
    simp only [hl]
  refine (div_le_div_of_nonneg_right ((value_upper t y).trans_eq he)
    (Nat.cast_nonneg y)).trans ?_
  unfold Inverse.atNode harmonic GoodPaths.fiber
  rw [sum_div]
  refine sum_le_sum ?_
  intro n hn
  obtain ⟨hn',ho⟩ := GoodPaths.mem_fiber.mp hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn'
  have hq : (0:ℝ) < y := by exact_mod_cast hy
  have hh := Inverse.affine_le t n
  rw [ho] at hh
  rw [Inverse.factor, div_le_iff₀ hq, mul_comm ((n:ℝ)⁻¹), ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) hp, mul_comm (y:ℝ)]
  exact_mod_cast hh

def bank (T y : ℕ) : ℝ :=
  max 0 ((value T y - Effective.lossConstant / (T:ℝ)) / (y:ℝ))

theorem bank_le {T u y : ℕ} (ht : 50000 ≤ T) (hu : T ≤ u) (hy : 0 < y) :
    bank T y ≤ harmonic u y := by
  obtain ⟨hK,hs⟩ := Effective.uniform_loss
  have he := retain (T := T) (by omega) hK (fun t h => hs t (ht.trans h)) y u hu
  exact max_le (sum_nonneg fun n _ => inv_nonneg.mpr (Nat.cast_nonneg n))
    ((div_le_div_of_nonneg_right he (Nat.cast_nonneg y)).trans (node_price u y hy))

def score (T : ℕ) : ℕ → ℕ → ℝ
  | 0, y => bank T y
  | s+1, y => max (bank T y) (∑ z ∈ GoodPaths.fiber 1 y, score T s z)

theorem score_step (T s y : ℕ) : score T s y ≤ score T (s+1) y := by
  induction s generalizing y with
  | zero => rw [score, score]; exact le_max_left _ _
  | succ s ih =>
    simp only [score]
    exact max_le_max le_rfl (sum_le_sum fun z _ => ih z)

theorem score_le {T u y : ℕ} (ht : 50000 ≤ T) (s : ℕ) (hu : T+s ≤ u)
    (hy : 0 < y) : score T s y ≤ harmonic u y := by
  induction s generalizing u y with
  | zero => rw [score]; exact bank_le ht (by omega) hy
  | succ s ih =>
    rw [score]
    refine max_le (bank_le ht (by omega) hy) ?_
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ u by omega)
    rw [harmonic_add]
    exact sum_le_sum fun z hz => ih (by omega) (GoodPaths.mem_fiber.mp hz).1

theorem adaptive {δ : ℝ} (hd : Tendsto share atTop (𝓝 δ))
    {T : ℕ} (ht : 50000 ≤ T) (s : ℕ) : score T s 4 ≤ δ * drift := by
  obtain ⟨A,ha,_,_,hl⟩ := density_limit
  have he : δ * drift = A := ((div_eq_iff drift_pos.ne').mp
    (tendsto_nhds_unique hl hd)).symm
  rw [he]
  apply ge_of_tendsto ha
  filter_upwards [eventually_ge_atTop (T+s)] with u hu
  exact score_le ht s hu (by decide : 0 < (4:ℕ))

/-- A sufficient finite inequality for any proposed density level. -/
theorem certify {T s : ℕ} (ht : 50000 ≤ T) {q : ℝ} (h : q * drift ≤ score T s 4) :
    ∃ δ : ℝ, max bound q ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨_,_,δ,hl,hu,hd⟩ := main
  exact ⟨δ, max_le hl (le_of_mul_le_mul_right (h.trans (adaptive hd ht s)) drift_pos), hu, hd⟩

#print axioms score_step
#print axioms adaptive
#print axioms certify

/-- The linear cap lowers the required power in the starting depth. -/
theorem from_seventh {D : ℕ} (hD : 500 ≤ D) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (he : ∀ t : ℕ, 1 ≤ t → (t:ℝ)^9 * err t ≤ A * (2:ℝ)^t)
    (hg : ∀ n : ℕ, ((n:ℝ)+1)^9 * (99/100:ℝ)^n ≤ B)
    (hc : rateScale*A + rateScale*B ≤ 25*(D:ℝ)^7) :
    ∃ δ : ℝ, floorAt (digits (100*D)) ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  have ht : 50000 ≤ 100*D := Nat.mul_le_mul_left 100 hD
  have hs : 0 ≤ rateScale := by unfold rateScale; positivity
  exact compressed (le_trans (by decide : 2 ≤ (50000:ℕ)) ht)
    (K := tailCost D A B) (by unfold tailCost; positivity)
    (tail_paid hD hc) (linear_rate hD he hg)

#print axioms good_offset_bounded
#print axioms linear_rate
#print axioms from_seventh

/-! Specialize the order-nine tail without evaluating the large powers.
The carry and damping estimates are shared with Trimmed.Optimized. -/
section
open Trimmed.Optimized

def reducedRank : ℕ := digits (100 * 2^442702)
def reducedBound : ℝ := floorAt reducedRank

private theorem histogram_price :
    0 ≤ total (2^258197) ∧ ∀ t : ℕ, 1 ≤ t →
      (t:ℝ)^9 * err t ≤ total (2^258197) * (2:ℝ)^t := by
  refine Effective.joint_bound_from 9 (price (2^258197)) ?_
  exact Effective.coeff_bound_from 12 2960 (2^258197)
    (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))) quota (fun _ hr => carry hr)

private theorem convert_budget {a d : ℕ} (h : a*6 ≤ d*7) :
    25 * ((2:ℝ)^a)^6 ≤ 25 * (((2^d:ℕ):ℝ))^7 := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) (by norm_num)

private theorem smaller {d e : ℕ} (h : d < e) :
    floorAt (digits (100 * 2^e)) < floorAt (digits (100 * 2^d)) := by
  have hh : (2:ℕ)^d < 2^e := pow_lt_pow_right₀ (by decide) h
  have hq : digits (100 * 2^d) - 1 < digits (100 * 2^e) - 1 := by
    unfold digits
    omega
  have hp := Nat.mul_lt_mul_of_pos_left
    (pow_lt_pow_right₀ (by decide : 1 < (3:ℕ)) hq) (by decide : 0 < (2:ℕ))
  unfold floorAt
  apply div_lt_div_of_pos_right _ drift_pos
  exact one_div_lt_one_div_of_lt (by positivity)
    (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by norm_num) hp) (by norm_num))

private theorem five_hundred (n : ℕ) (hn : 9 ≤ n) : 500 ≤ (2:ℕ)^n :=
  (show 500 ≤ (2:ℕ)^9 by decide).trans (Nat.pow_le_pow_right (by decide) hn)

theorem seventh_power :
    floorAt (digits (100 * 2^516485)) < reducedBound ∧
    ∃ δ : ℝ, reducedBound ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨ha,he⟩ := histogram_price
  obtain ⟨hb,hg⟩ := Effective.geom_bound 9 (by norm_num : (0:ℝ) < 99/100) (by norm_num)
  have hd := five_hundred 442702 (by decide)
  exact ⟨smaller (by decide : (442702:ℕ) < 516485), from_seventh hd ha hb he hg
    (budget.trans (convert_budget (by decide : (516485:ℕ)*6 ≤ 442702*7)))⟩

end

/-- A rational floor independent of the logarithm in the drift. -/
def divisor (r : ℕ) : ℕ := 3 * 2^(2 * 3^(r-1))

private theorem strict_floor (r : ℕ) : 1 / (divisor r : ℝ) < floorAt r := by
  have hd : drift ≤ 1/6 := by
    unfold drift
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4/3)]
  unfold divisor floorAt
  push_cast
  generalize (2 * 3^(r-1) : ℕ) = p
  have hp : (0:ℝ) < 2^p := by positivity
  rw [lt_div_iff₀ drift_pos, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hd hp.le,hp]

theorem rational_limit :
    ∃ δ : ℝ, 1 / (divisor reducedRank : ℝ) < δ ∧ δ ≤ 1 ∧
      Tendsto (fun X : ℕ =>
        (DensityCounts.count (CollatzDensity.Predecessor 1) (X + 1) : ℝ) / (X : ℝ))
        atTop (𝓝 δ) := by
  obtain ⟨_,δ,hd,hu,ht⟩ := seventh_power
  exact ⟨δ, (strict_floor reducedRank).trans_le hd, hu, ht⟩

#print axioms seventh_power
#print axioms rational_limit

/-- Round the integer denominator up to a tower of twos. -/
private theorem round_divisor (d : ℕ) (hd : 10 ≤ d) :
    divisor (digits (100*d)) ≤ 2^(2^(128*d)) := by
  let r := digits (100*d)
  have he : 2 + 2*(r-1) ≤ 128*d := by unfold r digits; omega
  have hh : 3^(r-1) ≤ (2:ℕ)^(2*(r-1)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hx : 2 + 2*3^(r-1) ≤ (2:ℕ)^(128*d) := by
    have hp : 0 < (2:ℕ)^(2*(r-1)) := by positivity
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) he)
    rw [pow_add]
    omega
  change 3 * 2^(2*3^(r-1)) ≤ _
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) hx)
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (by decide : (3:ℕ) ≤ 2^2)

private theorem round_at (m : ℕ) (hm : 4 ≤ m) :
    1 / (2:ℝ)^(2^(2^(m+7) : ℕ) : ℕ) ≤ 1 / (divisor (digits (100*2^m)) : ℝ) := by
  have hd : 10 ≤ (2:ℕ)^m := (show 10 ≤ (2:ℕ)^4 by decide).trans
    (Nat.pow_le_pow_right (by decide) hm)
  have he : (2:ℕ)^(m+7) = 128*2^m := by rw [pow_add, Nat.mul_comm, show (2:ℕ)^7 = 128 by decide]
  rw [he]
  apply one_div_le_one_div_of_le
  · unfold divisor; positivity
  · exact_mod_cast round_divisor _ hd

-- Transport the index before substituting the numerical parameters.
-- Converting beneath the outer power can cause reduction of a huge exponent.
private theorem round_index (m n : ℕ) (hm : 4 ≤ m) (he : m+7 = n) :
    1 / (2:ℝ)^(2^(2^n : ℕ) : ℕ) ≤ 1 / (divisor (digits (100*2^m)) : ℝ) := by
  subst n
  exact round_at m hm

theorem tower_limit :
    ∃ δ : ℝ, 1 / (2:ℝ)^(2^(2^442709 : ℕ) : ℕ) < δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨δ,hl,hu,ht⟩ := rational_limit
  have h := round_index 442702 442709 (by decide) (by decide)
  exact ⟨δ, h.trans_lt hl, hu, ht⟩

#print axioms tower_limit

/-! Specialize the fixed window and compare to the prior optimized depth. -/

def windowRank : ℕ := digits (100 * 2^7440)

theorem window_gain :
    floorAt (digits (100 * 2^442678)) < floorAt windowRank ∧
    ∃ δ : ℝ, floorAt windowRank ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨ha,he⟩ := Window.short_histogram
  obtain ⟨hb,hg⟩ := Effective.geom_bound 9 (by norm_num : (0:ℝ) < 99/100) (by norm_num)
  have hd := five_hundred 7440 (by decide)
  refine ⟨smaller (by decide : (7440:ℕ) < 442678), from_seventh hd ha hb he hg ?_⟩
  exact (Trimmed.Optimized.budget_for 4294).trans
    (convert_budget (by decide : (4294*2+91:ℕ)*6 ≤ 7440*7))

theorem window_limit :
    ∃ δ : ℝ, 1 / (divisor windowRank : ℝ) < δ ∧ δ ≤ 1 ∧
      Tendsto (fun X : ℕ =>
        (DensityCounts.count (CollatzDensity.Predecessor 1) (X + 1) : ℝ) / (X : ℝ))
        atTop (𝓝 δ) := by
  obtain ⟨_,δ,hd,hu,ht⟩ := window_gain
  exact ⟨δ, (strict_floor windowRank).trans_le hd, hu, ht⟩

theorem window_tower :
    ∃ δ : ℝ, 1 / (2:ℝ)^(2^(2^7447 : ℕ) : ℕ) < δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨δ,hl,hu,ht⟩ := window_limit
  have h := round_index 7440 7447 (by decide) (by decide)
  exact ⟨δ, h.trans_lt hl, hu, ht⟩

private theorem decimal_lower {q N : ℕ} (hn : 0 < N) (hq : q ≤ 2*N) :
    1 / (10:ℝ)^((10:ℕ)^N) < floorAt q := by
  have hlt : q - 1 < 2*N := by omega
  have hp : (3:ℕ)^(q-1) + 1 ≤ (10:ℕ)^N := by
    apply Nat.succ_le_of_lt
    refine lt_of_lt_of_le (pow_lt_pow_right₀ (by decide : 1 < (3:ℕ)) hlt) ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hd : 16 * drift < 10 := by
    unfold drift
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4/3)]
  unfold floorAt
  rw [div_div]
  refine one_div_lt_one_div_of_lt (mul_pos (by positivity) drift_pos) ?_
  calc
    _ = ((2:ℝ)^2)^(3^(q-1)) * (16 * drift) := by
      rw [pow_mul (2:ℝ) 2, mul_comm 16, mul_assoc]
    _ < ((2:ℝ)^2)^(3^(q-1)) * 10 := mul_lt_mul_of_pos_left hd (by positivity)
    _ ≤ (10:ℝ)^(3^(q-1)) * 10 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)
    _ = (10:ℝ)^(3^(q-1)+1) := (pow_succ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hp

/-- The reciprocal of the three-level decimal tower with top exponent n. -/
def decimalBound (n : ℕ) : ℝ := 1 / (10:ℝ)^((10:ℕ)^((10:ℕ)^n))

private theorem decimal_of_digits (n : ℕ) (q : ℕ) (hq : q ≤ 2*10^n)
    (h : ∃ δ : ℝ, floorAt q ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ)) :
    ∃ δ : ℝ, decimalBound n < δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨δ, hl, hu, ht⟩ := h
  have hn : 0 < (10:ℕ)^n := by positivity
  exact ⟨δ, (decimal_lower hn hq).trans_le hl, hu, ht⟩


private theorem window_digits {a b : ℕ} (h : 31*a ≤ b) (ha : 20 ≤ a) :
    digits (100*a) ≤ 2*b := by
  unfold digits
  omega

private theorem small_decimal (m n : ℕ) (hm : 93*80 = m) (hn : 2+28*80 = n) :
    31*(2:ℕ)^m ≤ 10^n := by
  subst m
  subst n
  rw [pow_mul (2:ℕ) 93 80,pow_add (10:ℕ) 2,pow_mul (10:ℕ) 28 80]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)

private theorem digit_minimum (k : ℕ) (h : 5 ≤ k) : 20 ≤ (2:ℕ)^k :=
  (show 20 ≤ (2:ℕ)^5 by decide).trans (Nat.pow_le_pow_right (by decide) h)

theorem window_decimal :
    ∃ δ : ℝ, decimalBound 2242 < δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) :=
  decimal_of_digits 2242 windowRank
    (window_digits (small_decimal 7440 2242 (by decide) (by decide))
      (digit_minimum 7440 (by decide)))
    window_gain.2

#print axioms Window.spaced_mass
#print axioms Window.phase_fraction
#print axioms Window.phase_words
#print axioms Window.attenuation
#print axioms Window.short_histogram
#print axioms window_gain
#print axioms window_limit
#print axioms window_tower
#print axioms window_decimal

/-! Earlier exposure and a sixth of the remaining odd count in reserve. -/

def earlyWindowRank : ℕ := digits (100 * 2^4417)

-- Prove the congruence with a variable depth, so elaboration never
-- needs to reduce the ternary modulus at the chosen exponent.
private theorem from_tenth {D : ℕ} (hD : 500 ≤ D) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (he : ∀ t : ℕ, 1 ≤ t → (t:ℝ)^7 * err t ≤ A * (2:ℝ)^t)
    (hg : ∀ n : ℕ, ((n:ℝ)+1)^7 * (99/100:ℝ)^n ≤ B)
    (hc : rateScale*A + rateScale*B ≤ 25*(D:ℝ)^5) :
    ∃ δ : ℝ, floorAt (digits (100*D)) ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) :=
  Early.from_fifth (D := D) (q := digits (100*D))
    (fun {_ _} h => good_congr (t := 100*D) h) hD ha hb he hg hc

theorem early_window_gain :
    floorAt (digits (100 * 2^7069)) < floorAt earlyWindowRank ∧
    ∃ δ : ℝ, floorAt earlyWindowRank ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨ha,he⟩ := Early.fast_histogram
  obtain ⟨hb,hg⟩ := Effective.geom_bound 7 (by norm_num : (0:ℝ) < 99/100) (by norm_num)
  have hd := five_hundred 4417 (by decide)
  refine ⟨smaller (by decide : (4417:ℕ) < 7069), ?_⟩
  exact from_tenth hd ha hb he hg Early.fifth_budget

theorem early_window_limit :
    ∃ δ : ℝ, 1 / (divisor earlyWindowRank : ℝ) < δ ∧ δ ≤ 1 ∧
      Tendsto (fun X : ℕ =>
        (DensityCounts.count (CollatzDensity.Predecessor 1) (X + 1) : ℝ) / (X : ℝ))
        atTop (𝓝 δ) := by
  obtain ⟨_,δ,hd,hu,ht⟩ := early_window_gain
  exact ⟨δ, (strict_floor earlyWindowRank).trans_le hd, hu, ht⟩

theorem early_window_tower :
    ∃ δ : ℝ, 1 / (2:ℝ)^(2^(2^4424 : ℕ) : ℕ) < δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨δ,hl,hu,ht⟩ := early_window_limit
  have h := round_index 4417 4424 (by decide) (by decide)
  exact ⟨δ, h.trans_lt hl, hu, ht⟩

private theorem early_decimal_bits (m n : ℕ) (hm : 93*47+46 = m) (hn : 28*47+16 = n) :
    31*(2:ℕ)^m ≤ 10^n := by
  subst m
  subst n
  rw [pow_add (2:ℕ) (93*47),pow_add (10:ℕ) (28*47),pow_mul (2:ℕ) 93,
    pow_mul (10:ℕ) 28,mul_left_comm 31]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (by decide)

theorem early_window_decimal :
    ∃ δ : ℝ, decimalBound 1332 < δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) :=
  decimal_of_digits 1332 earlyWindowRank
    (window_digits (early_decimal_bits 4417 1332 (by decide) (by decide))
      (digit_minimum 4417 (by decide)))
    early_window_gain.2

#print axioms Early.irregular_card
#print axioms Early.fast_attenuation
#print axioms Early.fast_histogram
#print axioms early_window_gain
#print axioms early_window_limit
#print axioms early_window_tower
#print axioms early_window_decimal

private theorem median_improves {d e : ℕ} (h : d < e) :
    floorAt (digits (100 * 2^e)) < floorAt (Median.rank (100 * 2^d)) := by
  have hh : (2:ℕ)^d < 2^e := pow_lt_pow_right₀ (by decide) h
  have hq : Median.rank (100 * 2^d) - 1 < digits (100 * 2^e) - 1 := by
    unfold digits Median.rank
    omega
  have hp := Nat.mul_lt_mul_of_pos_left
    (pow_lt_pow_right₀ (by decide : 1 < (3:ℕ)) hq) (by decide : 0 < (2:ℕ))
  unfold floorAt
  apply div_lt_div_of_pos_right _ drift_pos
  exact one_div_lt_one_div_of_lt (by positivity)
    (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by norm_num) hp) (by norm_num))

def medianRank : ℕ := Median.rank (100 * 2^3681)

theorem median_gain :
    floorAt earlyWindowRank < floorAt medianRank ∧
    ∃ δ : ℝ, floorAt medianRank ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨ha,he⟩ := Average.histogram (R := 2^2172)
    (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))) Early.fast_attenuation
  obtain ⟨hb,hg⟩ := Effective.geom_bound 8 (by norm_num : (0:ℝ) < 99/100) (by norm_num)
  exact ⟨median_improves (by decide : (3681:ℕ) < 4417),
    Average.close (five_hundred 3681 (by decide)) ha hb he hg
      (Average.convert_cost 2172 3681 (by decide) (by decide) (by decide))⟩

#print axioms Square.joint_bound_from
#print axioms Median.median_survival
#print axioms Fan.suffix_sum
#print axioms median_gain

/-! Average over separated successors at every level of a shorter window. -/

private theorem shorter_median {d e : ℕ} (h : d < e) :
    floorAt (Median.rank (100 * 2^e)) < floorAt (Median.rank (100 * 2^d)) := by
  have hh : (2:ℕ)^d < 2^e := pow_lt_pow_right₀ (by decide) h
  have hq : Median.rank (100 * 2^d) - 1 < Median.rank (100 * 2^e) - 1 := by
    unfold Median.rank
    omega
  have hp := Nat.mul_lt_mul_of_pos_left
    (pow_lt_pow_right₀ (by decide : 1 < (3:ℕ)) hq) (by decide : 0 < (2:ℕ))
  unfold floorAt
  apply div_lt_div_of_pos_right _ drift_pos
  exact one_div_lt_one_div_of_lt (by positivity)
    (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by norm_num) hp) (by norm_num))

def narrowRank : ℕ := Median.rank (100 * 2^793)

theorem narrow_gain :
    floorAt medianRank < floorAt narrowRank ∧
    ∃ δ : ℝ, floorAt narrowRank ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨ha,he⟩ := Narrow.histogram (R := 2^452)
    (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))) Fan.attenuation
  obtain ⟨hb,hg⟩ := Effective.geom_bound 8 (by norm_num : (0:ℝ) < 99/100) (by norm_num)
  exact ⟨shorter_median (by decide : (793:ℕ) < 3681),
    Average.close (five_hundred 793 (by decide)) ha hb he hg
      (Narrow.convert_cost 452 793 (by decide) (by decide) (by decide))⟩

def fanRank : ℕ := Median.rank (100 * 2^740)

theorem fan_gain :
    floorAt narrowRank < floorAt fanRank ∧
    ∃ δ : ℝ, floorAt fanRank ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨ha,he⟩ := Shift.histogram
  obtain ⟨hb,hg⟩ := Effective.geom_bound 8 (by norm_num : (0:ℝ) < 99/100) (by norm_num)
  have hl : 3^128 ≤ (2:ℕ)^740 :=
    (show (3:ℕ)^128 ≤ 2^256 by decide).trans (Nat.pow_le_pow_right (by decide) (by decide))
  exact ⟨shorter_median (by decide : (740:ℕ) < 793),
    Shift.from_sixth (five_hundred 740 (by decide)) hl ha hb he hg Shift.sixth_budget⟩

theorem fan_limit :
    ∃ δ : ℝ, 1 / (divisor fanRank : ℝ) < δ ∧ δ ≤ 1 ∧
      Tendsto (fun X : ℕ =>
        (DensityCounts.count (CollatzDensity.Predecessor 1) (X + 1) : ℝ) / (X : ℝ))
        atTop (𝓝 δ) := by
  obtain ⟨_,δ,hd,hu,ht⟩ := fan_gain
  exact ⟨δ, (strict_floor fanRank).trans_le hd, hu, ht⟩

private theorem median_divisor (d : ℕ) :
    divisor (Median.rank (100*d)) ≤ divisor (digits (100*d)) := by
  have hh : Median.rank (100*d) - 1 ≤ digits (100*d) - 1 := by
    unfold Median.rank digits
    omega
  unfold divisor
  exact Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hh)))

private theorem median_reciprocal (d : ℕ) :
    1 / (divisor (digits (100*d)) : ℝ) ≤ 1 / (divisor (Median.rank (100*d)) : ℝ) := by
  refine one_div_le_one_div_of_le ?_ (Nat.cast_le.mpr (median_divisor d))
  unfold divisor
  positivity

private theorem fan_round (m n : ℕ) (hm : 4 ≤ m) (he : m+7 = n)
    (h : ∃ δ : ℝ, 1 / (divisor (Median.rank (100 * 2^m)) : ℝ) < δ ∧
      δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ)) :
    ∃ δ : ℝ, 1 / (2:ℝ)^(2^(2^n : ℕ) : ℕ) < δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨δ,hl,hu,ht⟩ := h
  have hh := (round_index m n hm he).trans (median_reciprocal (2^m))
  exact ⟨δ, hh.trans_lt hl, hu, ht⟩

theorem fan_tower :
    ∃ δ : ℝ, 1 / (2:ℝ)^(2^(2^747 : ℕ) : ℕ) < δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) :=
  fan_round 740 747 (by decide) (by decide) fan_limit

private theorem fan_decimal_bits (m n : ℕ) (hm : 93*7+89 = m) (hn : 28*7+29 = n) :
    25*(2:ℕ)^m ≤ 10^n := by
  subst m
  subst n
  rw [pow_add (2:ℕ) (93*7),pow_add (10:ℕ) (28*7),pow_mul (2:ℕ) 93,
    pow_mul (10:ℕ) 28,mul_left_comm 25]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (by decide)

private theorem half_digits {a b : ℕ} (h : 25*a ≤ b) :
    Median.rank (100*a) ≤ 2*b := by
  unfold Median.rank
  omega

theorem fan_decimal :
    ∃ δ : ℝ, decimalBound 225 < δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) :=
  decimal_of_digits 225 fanRank
    (half_digits (fan_decimal_bits 740 225 (by decide) (by decide))) fan_gain.2

/-- Natural density of the positive integers that reach 1, using the
successive moment estimates and the median rank. -/
theorem staged_density :
    ∃ δ : ℝ, 1 / (10:ℝ)^((10:ℕ)^((10:ℕ)^125)) < δ ∧ δ ≤ 1 ∧
      Tendsto (fun X : ℕ =>
        (DensityCounts.count (CollatzDensity.Predecessor 1) (X + 1) : ℝ) / (X : ℝ))
        atTop (𝓝 δ) :=
  CollatzDeltaOne.Positive.Windows.Staged.decimal

/-- Sharper estimate using parity-dependent spacing and a tight sixth-power cutoff. -/
theorem refined_density :
    ∃ δ : ℝ, 1 / (10:ℝ)^((10:ℕ)^((10:ℕ)^124)) < δ ∧ δ ≤ 1 ∧
      Tendsto (fun X : ℕ =>
        (DensityCounts.count (CollatzDensity.Predecessor 1) (X + 1) : ℝ) / (X : ℝ))
        atTop (𝓝 δ) :=
  CollatzDeltaOne.Positive.Windows.Refined.decimal

/-- The order-eight estimate and the concentration of both layer weights
give a smaller unconditional denominator for ordinary positive starts. -/
theorem central_density :
    ∃ δ : ℝ, 1 / (10:ℝ)^((10:ℕ)^((10:ℕ)^103)) < δ ∧ δ ≤ 1 ∧
      Tendsto (fun X : ℕ =>
        (DensityCounts.count (CollatzDensity.Predecessor 1) (X + 1) : ℝ) / (X : ℝ))
        atTop (𝓝 δ) :=
  CollatzDeltaOne.Positive.Windows.Central.decimal

#print axioms central_density
#print axioms refined_density
#print axioms staged_density
#print axioms Fan.fan_bound
#print axioms Fan.separate
#print axioms Fan.middle
#print axioms Fan.branches
#print axioms Narrow.coeff_early
#print axioms Square.joint_sharp_from
#print axioms Fan.attenuation
#print axioms narrow_gain
#print axioms Fan.later_sum
#print axioms Shift.histogram
#print axioms fan_gain
#print axioms fan_limit
#print axioms fan_tower
#print axioms fan_decimal

end CollatzDeltaOne.Positive.TowardOne
end
