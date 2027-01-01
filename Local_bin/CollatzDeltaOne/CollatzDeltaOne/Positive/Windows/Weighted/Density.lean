import CollatzDeltaOne.Positive.Windows.Weighted.Step

/-!
Average over a complete initial period, lifting each unit into the inverse
orbit. Short prefixes keep their initial averages. Longer prefixes are
bounded by the largest preceding average, and we telescope from that time.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Weighted
open CollatzDeltaOne.Positive.Effective
open Finset Filter Topology CollatzUniformPrefixBound
open scoped Classical Real
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000

def rank : ℕ := 60 * D + 3
def bound : ℝ := 2544000 / 1000000 * floorAt rank

private theorem legal_upper {m T : ℕ} (hm : m ≤ T) (w : Word m) :
    (∑ y ∈ range (3^T), if Legal y w then (3:ℝ)^wt w / 2^m else 0) ≤
      (3:ℝ)^T / 2^m := by
  let S := (range (3^T)).filter fun y => Legal y w
  let f (y : ℕ) := y / 3^wt w
  have hw : wt w ≤ T := (wt_le w).trans hm
  have hi : Set.InjOn f (↑S : Set ℕ) := by
    intro x hx y hy he
    change x / 3^wt w = y / 3^wt w at he
    have hu : 2^m*x ≡ offset w [MOD 3^wt w] := (mem_filter.mp (show x ∈ S from hx)).2
    have hv : 2^m*y ≡ offset w [MOD 3^wt w] := (mem_filter.mp (show y ∈ S from hy)).2
    have hc : Nat.Coprime (3^wt w) (2^m) :=
      ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
    have hr : x % 3^wt w = y % 3^wt w :=
      Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one (hu.trans hv.symm)
    calc
      _ = x % 3^wt w + 3^wt w * (x / 3^wt w) := (Nat.mod_add_div _ _).symm
      _ = y % 3^wt w + 3^wt w * (y / 3^wt w) := by rw [he, hr]
      _ = _ := Nat.mod_add_div _ _
  have hs : S.image f ⊆ range (3^(T-wt w)) := by
    intro q hq
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
    apply mem_range.mpr
    unfold f
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hw]
    exact mem_range.mp (mem_filter.mp hy).1
  have hcard := card_le_card hs
  rw [card_image_of_injOn hi, card_range] at hcard
  have hc : (S.card:ℝ) ≤ (3:ℝ)^(T-wt w) := by exact_mod_cast hcard
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  calc
    _ ≤ (3:ℝ)^(T-wt w) * (3^wt w / 2^m) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← mul_div_assoc, ← pow_add, Nat.sub_add_cancel hw]

private theorem mass_upper {m T : ℕ} (hm : m ≤ T) :
    (∑ y ∈ range (3^T), mass (good m) y) ≤ (3:ℝ)^T := by
  have hc : (good m).card ≤ 2^m := by
    refine (card_le_card (subset_univ (good m))).trans_eq ?_
    simp [Word, Fintype.card_fun]
  have hc' : ((good m).card:ℝ) ≤ 2^m := by exact_mod_cast hc
  unfold mass
  rw [sum_comm]
  calc
    _ ≤ ∑ _w ∈ good m, (3:ℝ)^T / 2^m := sum_le_sum (fun w _ => legal_upper hm w)
    _ = ((good m).card:ℝ) * (3^T / 2^m) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2:ℝ)^m * (3^T / 2^m) := mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = _ := by field_simp

private theorem payment {K : ℝ} (hK : 0 ≤ K) {t : ℕ} (ht : 0 < t) :
    K / ((t:ℝ)+1)^2 ≤ K / (t:ℝ) - K / ((t+1:ℕ):ℝ) := by
  have hp : (0:ℝ) < t := by exact_mod_cast ht
  rw [Nat.cast_succ]
  calc
    _ ≤ K / ((t:ℝ) * (t+1)) := by
      apply div_le_div_of_nonneg_left hK (by positivity)
      nlinarith
    _ = _ := by field_simp <;> ring

/-- Keep the averaging argument independent of the free suffix length. -/
def sample (stride t y : ℕ) : ℝ := cut (t - t/stride) (t/stride) y

theorem sample_lower (stride t y : ℕ) : mass (good t) y ≤ sample stride t y := by
  have hh := cut_lower (t - t/stride) (t/stride) y
  rw [Nat.add_sub_of_le (Nat.div_le_self t stride)] at hh
  exact hh

theorem sample_upper (stride t y : ℕ) :
    sample stride t y ≤ mass (univ : Finset (Word t)) y := by
  have hh := cut_upper (t - t/stride) (t/stride) y
  rw [Nat.add_sub_of_le (Nat.div_le_self t stride)] at hh
  exact hh

/-- Data used by the averaging argument. The first size condition
ensures that every short good word is legal on whole residue classes. -/
structure Estimate where
  start : ℕ
  rank : ℕ
  cost : ℕ → ℝ
  tail : ℕ → ℝ
  size : 3*start + 15 ≤ 5*rank
  large : 2 ≤ start
  nonneg : ∀ t, 0 ≤ cost t
  tail_nonneg : ∀ t, 0 ≤ tail t
  pay : ∀ t, start ≤ t → cost t ≤ tail t - tail (t+1)
  reserve : ∀ t, start ≤ t → tail t ≤ 91/1000
  stride : ℕ := 100
  rate : ∀ t y : ℕ, start ≤ t →
    sample stride t y ≤ sample stride (t+1) y +
      cost t * (mass (good (t-t/stride)) y + 1)

def standard : Estimate where
  start := start
  rank := rank
  cost := fun t => K / ((t:ℝ)+1)^2
  tail := fun t => K / (t:ℝ)
  size := by decide
  large := by decide
  nonneg := fun t => div_nonneg K_nonneg (sq_nonneg _)
  tail_nonneg := fun t => div_nonneg K_nonneg (Nat.cast_nonneg _)
  pay := fun t ht => payment K_nonneg ((by decide : 0 < start).trans_le ht)
  reserve := fun t ht => (div_le_div_of_nonneg_left K_nonneg
    (Nat.cast_pos.mpr (by decide : 0 < start)) (Nat.cast_le.mpr ht)).trans reserve_bound
  stride := 100
  rate := weighted_rate

section
variable (e : Estimate)

private theorem short_mass {m x y : ℕ} (hm : m ≤ e.start) (h : x ≡ y [MOD 3^e.rank]) :
    mass (good m) x = mass (good m) y := by
  unfold mass
  refine sum_congr rfl ?_
  intro w hw
  have hb : 5*wt w ≤ 3*m + 15 := good_bound (mem_filter.mp hw).2
  have hq : wt w ≤ e.rank := by
    have hsize := e.size
    omega
  have hh := (h.of_dvd (pow_dvd_pow (3:ℕ) hq)).mul_left (2^m)
  have he : Legal x w ↔ Legal y w :=
    ⟨fun hx => hh.symm.trans hx, fun hy => hh.trans hy⟩
  simp only [he]

private def V (z : ℕ → ℕ) (t : ℕ) : ℝ :=
  ∑ y ∈ range (3^e.start), sample e.stride t (z y)

private def M (z : ℕ → ℕ) (t : ℕ) : ℝ :=
  ∑ y ∈ range (3^e.start), mass (good t) (z y)

private theorem dominates (z : ℕ → ℕ) (t : ℕ) : M e z t ≤ V e z t :=
  sum_le_sum fun y _ => sample_lower e.stride _ _

private theorem early {z : ℕ → ℕ} (hz : ∀ y, z y ≡ y [MOD 3^e.rank])
    {t : ℕ} (ht : t ≤ e.start) :
    M e z t = ∑ y ∈ range (3^e.start), mass (good t) y :=
  sum_congr rfl fun y _ => short_mass e ht (hz y)

private theorem average_rate (z : ℕ → ℕ) {t : ℕ} (ht : e.start ≤ t) :
    V e z t ≤ V e z (t+1) + e.cost t * (M e z (t-t/e.stride) + (3:ℝ)^e.start) := by
  have hs := sum_le_sum (s := range (3^e.start)) (fun y _ => e.rate t (z y) ht)
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, card_range,
    nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat] at hs
  exact hs

private theorem retained {z : ℕ → ℕ} (hz : ∀ y, z y ≡ y [MOD 3^e.rank])
    {n : ℕ} (hn : e.start ≤ n) : (3:ℝ)^e.start * (318/1000) ≤ V e z n := by
  have hv : (3:ℝ)^e.start * (1/2) ≤ V e z e.start := by
    apply le_trans _ (dominates e z e.start)
    rw [early e hz le_rfl]
    exact mass_total e.start
  obtain ⟨r, hr, hmax⟩ := exists_max_image (Icc e.start n) (V e z)
    ⟨e.start, mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  obtain ⟨hr₁,hr₂⟩ := mem_Icc.mp hr
  let S := V e z r
  have hs : (3:ℝ)^e.start * (1/2) ≤ S := hv.trans (hmax e.start (mem_Icc.mpr ⟨le_rfl, hn⟩))
  have hs0 : 0 ≤ S := (show (0:ℝ) ≤ 3^e.start * (1/2) by positivity).trans hs
  have hm (m : ℕ) (h : m ≤ n) : M e z m ≤ 2*S := by
    by_cases h' : m ≤ e.start
    · rw [early e hz h']
      exact (mass_upper h').trans (by linarith only [hs])
    · exact (dominates e z m).trans ((hmax m (mem_Icc.mpr ⟨le_of_not_ge h', h⟩)).trans
        (by change S ≤ 2*S; linarith only [hs0]))
  have h4 : 0 ≤ 4*S := mul_nonneg (by norm_num) hs0
  have step (t : ℕ) (h₁ : r ≤ t) (h₂ : t ≤ n) :
      V e z t ≤ V e z (t+1) + (e.tail t - e.tail (t+1))*(4*S) := by
    refine (average_rate e z (hr₁.trans h₁)).trans (add_le_add le_rfl ?_)
    have ha : M e z (t-t/e.stride) + (3:ℝ)^e.start ≤ 4*S := by
      linarith only [hs, hm (t-t/e.stride) ((Nat.sub_le _ _).trans h₂)]
    exact (mul_le_mul_of_nonneg_left ha (e.nonneg t)).trans
      (mul_le_mul_of_nonneg_right (e.pay t (hr₁.trans h₁)) h4)
  have hp (t : ℕ) (ht : r ≤ t) (ht' : t ≤ n) :
      S - e.tail r * (4*S) ≤ V e z t - e.tail t * (4*S) := by
    induction t, ht using Nat.le_induction with
    | base => exact le_rfl
    | succ t h ih =>
      have htn := (Nat.le_succ t).trans ht'
      linarith only [ih htn, step t h htn]
  have hl := (hp n hr₂ le_rfl).trans (sub_le_self _ (mul_nonneg (e.tail_nonneg n) h4))
  have hkr := mul_le_mul_of_nonneg_right (e.reserve r hr₁) h4
  linarith only [hs, hl, hkr]

/-- The averaging argument only needs one representative of each unit
class. The representatives need not all be powers of two. -/
theorem Estimate.high_on {P : ℕ → Prop}
    (cover : ∀ y : ℕ, y % 3 ≠ 0 → ∃ z, z ≡ y [MOD 3^e.rank] ∧ P z)
    {n : ℕ} (hn : e.start ≤ n) :
    ∃ z, P z ∧ (318000/1000000:ℝ) ≤ sample e.stride n z := by
  have hex (y : ℕ) : ∃ z : ℕ, z ≡ y [MOD 3^e.rank] ∧ (z % 3 = 0 ∨ P z) := by
    by_cases hy : y % 3 = 0
    · exact ⟨y, (show y ≡ y [MOD 3^e.rank] by rfl), Or.inl hy⟩
    obtain ⟨z,he,hp⟩ := cover y hy
    exact ⟨z, he, Or.inr hp⟩
  choose z hz hu using hex
  have hs := retained e hz hn
  by_contra! h
  have hall (y : ℕ) : sample e.stride n (z y) < 318/1000 := by
    rcases hu y with hy | hpz
    · refine (sample_upper e.stride _ _).trans_lt ((mass_nonunit _ hy).trans_lt ?_)
      have hn' : 2 ≤ n := e.large.trans hn
      have hp : (2:ℝ)^2 ≤ 2^n := pow_le_pow_right₀ (by norm_num) hn'
      rw [div_lt_div_iff₀ (by positivity : 0 < (2:ℝ)^n) (by norm_num : (0:ℝ) < 1000)]
      linarith only [hp]
    · exact (h (z y) hpz).trans_eq (by norm_num)
  have ht : V e z n < ∑ _y ∈ range (3^e.start), (318/1000:ℝ) :=
    sum_lt_sum (fun y _ => (hall y).le)
      ⟨0,mem_range.mpr (by positivity : 0 < (3:ℕ)^e.start),hall 0⟩
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at ht
  exact (not_lt_of_ge hs) ht

end

theorem high_on {P : ℕ → Prop}
    (cover : ∀ y : ℕ, y % 3 ≠ 0 → ∃ z, z ≡ y [MOD 3^rank] ∧ P z)
    {n : ℕ} (hn : start ≤ n) :
    ∃ z, P z ∧ (318000/1000000:ℝ) ≤ value n z :=
  standard.high_on cover hn

private theorem high {n : ℕ} (hn : start ≤ n) :
    ∃ k : ℕ, k < 2*3^(rank-1) ∧ (318000/1000000:ℝ) ≤ value n (4*2^k) := by
  let P (z : ℕ) := ∃ k : ℕ, k < 2*3^(rank-1) ∧ z = 4*2^k
  have cover (y : ℕ) (hy : y % 3 ≠ 0) : ∃ z, z ≡ y [MOD 3^rank] ∧ P z := by
    obtain ⟨k,hk,he⟩ := reach_bounded hy rank
    exact ⟨4*2^k,he,k,hk,rfl⟩
  obtain ⟨z,⟨k,hk,rfl⟩,hv⟩ := high_on cover hn
  exact ⟨k,hk,hv⟩

theorem period_gain {k p : ℕ} (hk : k < p) :
    4 * (2544000 / 1000000 * (1 / (16 * (2:ℝ)^p))) ≤
      (318000 / 1000000) / (2:ℝ)^k := by
  have hh : (2:ℝ)^(k+1) ≤ 2^p := pow_le_pow_right₀ (by norm_num) hk
  rw [pow_succ] at hh
  rw [← mul_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hh]

theorem lower {δ : ℝ} (hd : Tendsto share atTop (𝓝 δ)) : bound ≤ δ := by
  obtain ⟨A,ha,_,_,hl⟩ := density_limit
  rw [tendsto_nhds_unique hd hl, bound, floorAt, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ drift_pos.le
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 4)
  apply Inverse.lower_of_frequent ha
  intro ε he
  refine frequently_atTop.2 ?_
  intro N
  let t := start + N
  obtain ⟨k,hk,hv⟩ := high (show start ≤ t from Nat.le_add_right _ _)
  refine ⟨k+t, (Nat.le_add_left N start).trans (Nat.le_add_left t k), ?_⟩
  refine (sub_le_self _ he.le).trans ((period_gain hk).trans ?_)
  rw [div_le_iff₀ (by positivity : 0 < (2:ℝ)^k), mul_comm (Inverse.weight _)]
  exact hv.trans ((value_upper _ _).trans (mass_le_weight _ k))

/-- Strict improvement over the previous adaptive bound. -/
theorem gain : Adaptive.bound < bound :=
  (mul_lt_mul_of_pos_left
    (CollatzDeltaOne.PrimeTransfer.Improved.floor_gain (r := rank) (s := Adaptive.rank) (by decide))
    (by norm_num : (0:ℝ) < 2127344/1000000)).trans_le
    (mul_le_mul_of_nonneg_right (by norm_num : (2127344:ℝ)/1000000 ≤ 2544000/1000000)
      (floorAt_pos rank).le)

theorem density : ∃ δ : ℝ, bound ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨δ,_,hu,hd⟩ := Adaptive.density
  exact ⟨δ, lower hd, hu, hd⟩

theorem digits_le : rank ≤ 2*10^25 := by decide

/-- Natural density of the positive starts reaching 1 under the ordinary map.
The count excludes the endpoint X+1. -/
theorem natural_density :
    ∃ δ : ℝ, 1 / (10:ℝ)^((10:ℕ)^((10:ℕ)^25)) < δ ∧ δ ≤ 1 ∧
      Tendsto (fun X : ℕ =>
        (DensityCounts.count (CollatzDensity.Predecessor 1) (X + 1) : ℝ) / (X : ℝ))
        atTop (𝓝 δ) := by
  obtain ⟨δ,hl,hu,hd⟩ := density
  have hf : floorAt rank ≤ bound := by
    exact le_mul_of_one_le_left (floorAt_pos rank).le (by norm_num : (1:ℝ) ≤ 2544000/1000000)
  exact Checked.decimal_of_digits 25 rank digits_le ⟨δ,hf.trans hl,hu,hd⟩

#print axioms gain
#print axioms density
#print axioms natural_density

end CollatzDeltaOne.Positive.Windows.Weighted
end
