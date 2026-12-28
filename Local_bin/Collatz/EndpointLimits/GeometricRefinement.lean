import RepresentativeDensity

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

namespace ConditionalClosure

open CollatzAP

namespace GeometricCount

/-- Number of odd inputs among the first k shortcut steps. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n =>
      if orbit k n % 2 = 0 then oddCount k n else oddCount k n + 1

/-- A finite sum with an exclusive cutoff, matching DensityCounts.count. -/
def prefixSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | X + 1 => prefixSum f X + f X

theorem prefix_sum_congr (f g : ℕ → ℕ) (h : ∀ n, f n = g n) (X : ℕ) :
    prefixSum f X = prefixSum g X := by
  induction X with
  | zero => rfl
  | succ X ih => simp only [prefixSum, ih, h X]

theorem prefix_sum_add (f : ℕ → ℕ) (X Y : ℕ) :
    prefixSum f (X + Y) = prefixSum f X + prefixSum (fun n => f (X + n)) Y := by
  induction Y with
  | zero => simp [prefixSum]
  | succ Y ih =>
    change prefixSum f (X + Y) + f (X + Y) =
      prefixSum f X + (prefixSum (fun n => f (X + n)) Y + f (X + Y))
    rw [ih, Nat.add_assoc]

theorem prefix_sum_add_functions (f g : ℕ → ℕ) (X : ℕ) :
    prefixSum (fun n => f n + g n) X = prefixSum f X + prefixSum g X := by
  induction X with
  | zero => rfl
  | succ X ih =>
    simp only [prefixSum, ih]
    omega

theorem prefix_sum_mul (c : ℕ) (f : ℕ → ℕ) (X : ℕ) :
    prefixSum (fun n => c * f n) X = c * prefixSum f X := by
  induction X with
  | zero => simp [prefixSum]
  | succ X ih =>
    simp only [prefixSum, ih, Nat.mul_add]

theorem prefix_sum_mono (f : ℕ → ℕ) {X Y : ℕ} (h : X ≤ Y) :
    prefixSum f X ≤ prefixSum f Y := by
  have hs := prefix_sum_add f X (Y - X)
  rw [show X + (Y - X) = Y by omega] at hs
  omega

theorem h_add_even (n t : ℕ) :
    H (n + 2 * t) = H n + (if n % 2 = 0 then t else 3 * t) := by
  have hm : (n + 2 * t) % 2 = n % 2 := by omega
  by_cases he : n % 2 = 0
  · simp only [H, hm, he, if_true]
    omega
  · simp only [H, hm, he, if_false]
    omega

/-- Exact affine transport along a dyadic residue class, including parity data. -/
theorem affine_lift (k n t : ℕ) :
    orbit k (n + 2 ^ k * t) = orbit k n + 3 ^ oddCount k n * t ∧
      oddCount k (n + 2 ^ k * t) = oddCount k n := by
  induction k generalizing n t with
  | zero => simp [orbit, oddCount]
  | succ k ih =>
    have he : n + 2 ^ (k + 1) * t = n + 2 ^ k * (2 * t) := by
      rw [pow_succ]
      ring
    have ho : orbit k (n + 2 ^ (k + 1) * t) =
        orbit k n + 2 * (3 ^ oddCount k n * t) := by
      rw [he, (ih n (2 * t)).1]
      ring
    have hc : oddCount k (n + 2 ^ (k + 1) * t) = oddCount k n := by
      rw [he]
      exact (ih n (2 * t)).2
    have hm : orbit k (n + 2 ^ (k + 1) * t) % 2 = orbit k n % 2 := by
      rw [ho]
      omega
    constructor
    · rw [orbit_succ, ho, h_add_even, orbit_succ]
      by_cases hp : orbit k n % 2 = 0
      · simp [oddCount, hp]
      · simp [oddCount, hp, pow_succ]
        <;> ring
    · simp only [oddCount, hm, hc]

def period (k : ℕ) : ℕ := 3 * 2 ^ k

def weight (k n : ℕ) : ℕ :=
  if n % 384 ∈ residues then 2 ^ oddCount k n else 0

def blockWeight (k : ℕ) : ℕ := prefixSum (weight k) (period k)

theorem period_pos (k : ℕ) : 0 < period k := by
  exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))

theorem period_succ (k : ℕ) : period (k + 1) = period k + period k := by
  unfold period
  rw [pow_succ]
  ring

theorem period_factor {k : ℕ} (hk : 7 ≤ k) :
    period k = 384 * 2 ^ (k - 7) := by
  have hp : 2 ^ k = 128 * 2 ^ (k - 7) := by
    calc
      2 ^ k = 2 ^ (7 + (k - 7)) := by congr 1 <;> omega
      _ = 128 * 2 ^ (k - 7) := by rw [pow_add]; norm_num
  simp only [period, hp]
  ring

theorem residue_period {k : ℕ} (hk : 7 ≤ k) (n : ℕ) :
    (n + period k) % 384 = n % 384 := by
  rw [period_factor hk]
  simp

theorem lift_period (k n : ℕ) :
    orbit k (n + period k) = orbit k n + 3 ^ oddCount k n * 3 ∧
      oddCount k (n + period k) = oddCount k n := by
  simpa only [period, Nat.mul_comm] using affine_lift k n 3

theorem weight_periodic {k : ℕ} (hk : 7 ≤ k) (n : ℕ) :
    weight k (n + period k) = weight k n := by
  simp only [weight, residue_period hk n, (lift_period k n).2]

/-- The two binary extensions have opposite next parity and weights w and 2w. -/
theorem weight_pair {k : ℕ} (hk : 7 ≤ k) (n : ℕ) :
    weight (k + 1) n + weight (k + 1) (n + period k) = 3 * weight k n := by
  have ho := (lift_period k n).1
  have hc := (lift_period k n).2
  have hodd : (3 ^ oddCount k n * 3) % 2 = 1 := by
    simp [Nat.mul_mod, Nat.pow_mod]
  have hm : orbit k (n + period k) % 2 = (orbit k n % 2 + 1) % 2 := by
    rw [ho, Nat.add_mod, hodd]
  by_cases hr : n % 384 ∈ residues
  · by_cases he : orbit k n % 2 = 0
    · have hn : orbit k (n + period k) % 2 ≠ 0 := by omega
      simp only [weight, residue_period hk n, hr, if_true, oddCount,
        he, hn, if_false, hc, pow_succ]
      omega
    · have hz : orbit k (n + period k) % 2 = 0 := by omega
      simp only [weight, residue_period hk n, hr, if_true, oddCount,
        he, hz, if_false, hc, pow_succ]
      omega
  · simp [weight, residue_period hk n, hr]

theorem block_weight_succ {k : ℕ} (hk : 7 ≤ k) :
    blockWeight (k + 1) = 3 * blockWeight k := by
  unfold blockWeight
  rw [period_succ, prefix_sum_add]
  have hswap : prefixSum (fun n => weight (k + 1) (period k + n)) (period k) =
      prefixSum (fun n => weight (k + 1) (n + period k)) (period k) := by
    apply prefix_sum_congr
    intro n
    exact congrArg (weight (k + 1)) (Nat.add_comm (period k) n)
  rw [hswap, ← prefix_sum_add_functions]
  calc
    prefixSum (fun n => weight (k + 1) n + weight (k + 1) (n + period k))
        (period k) = prefixSum (fun n => 3 * weight k n) (period k) := by
      apply prefix_sum_congr
      intro n
      exact weight_pair hk n
    _ = 3 * prefixSum (weight k) (period k) := prefix_sum_mul _ _ _

/-- The only finite residue computation used by the general estimate. -/
theorem block_weight_eight : blockWeight 8 = 3648 := by decide +kernel

theorem block_weight_formula (t : ℕ) :
    blockWeight (8 + t) = 3648 * 3 ^ t := by
  induction t with
  | zero => simpa using block_weight_eight
  | succ t ih =>
    rw [show 8 + (t + 1) = (8 + t) + 1 by omega,
      block_weight_succ (by omega), ih, pow_succ]
    ring

theorem block_weight_moment {k : ℕ} (hk : 8 ≤ k) :
    6561 * blockWeight k = 3648 * 3 ^ k := by
  have he : k = 8 + (k - 8) := by omega
  calc
    6561 * blockWeight k = 6561 * blockWeight (8 + (k - 8)) := by rw [← he]
    _ = 6561 * (3648 * 3 ^ (k - 8)) := by rw [block_weight_formula]
    _ = 3648 * 3 ^ (8 + (k - 8)) := by rw [pow_add]; norm_num <;> ring
    _ = 3648 * 3 ^ k := by rw [← he]

theorem periodic_multiple (f : ℕ → ℕ) (P : ℕ)
    (h : ∀ n, f (n + P) = f n) (q n : ℕ) : f (n + P * q) = f n := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show n + P * (q + 1) = (n + P * q) + P by ring, h, ih]

theorem prefix_full_blocks (f : ℕ → ℕ) (P : ℕ)
    (h : ∀ n, f (n + P) = f n) (q : ℕ) :
    prefixSum f (P * q) = q * prefixSum f P := by
  induction q with
  | zero => simp [prefixSum]
  | succ q ih =>
    rw [show P * (q + 1) = P * q + P by ring, prefix_sum_add, ih]
    have hs : prefixSum (fun n => f (P * q + n)) P = prefixSum f P := by
      apply prefix_sum_congr
      intro n
      rw [Nat.add_comm]
      exact periodic_multiple f P h q n
    rw [hs]
    ring

theorem prefix_periodic_bound (f : ℕ → ℕ) (P : ℕ) (hP : 0 < P)
    (h : ∀ n, f (n + P) = f n) (X : ℕ) :
    prefixSum f X ≤ (X / P + 1) * prefixSum f P := by
  have hrem := Nat.mod_lt X hP
  have hdiv := Nat.mod_add_div X P
  have hcut : X ≤ P * (X / P + 1) := by nlinarith
  calc
    prefixSum f X ≤ prefixSum f (P * (X / P + 1)) := prefix_sum_mono f hcut
    _ = (X / P + 1) * prefixSum f P := prefix_full_blocks f P h _

theorem h_le_double (n : ℕ) : H n ≤ 2 * n := by
  unfold H
  split <;> omega

theorem orbit_le_pow_mul (k n : ℕ) : orbit k n ≤ 2 ^ k * n := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      orbit (k + 1) n ≤ 2 * orbit k n := h_le_double _
      _ ≤ 2 * (2 ^ k * n) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) * n := by rw [pow_succ]; ring

theorem contracting_slope {j : ℕ} (hj : 1 ≤ j) :
    3 ^ (5 * j) < 2 ^ (8 * j) := by
  have h : (243 : ℕ) ^ j < 256 ^ j :=
    Nat.pow_lt_pow_left (by decide) (by omega)
  simpa only [pow_mul, show (3 : ℕ) ^ 5 = 243 by decide,
    show (2 : ℕ) ^ 8 = 256 by decide] using h

def exceptionCutoff (j : ℕ) : ℕ :=
  let P := 2 ^ (8 * j)
  P * (P * P + 1)

/-- Below the odd-step threshold every residue class eventually descends.
The explicit cutoff absorbs all affine intercepts simultaneously. -/
theorem survivor_many_odd {j n : ℕ} (hj : 1 ≤ j)
    (hn : exceptionCutoff j ≤ n) (hd : D j n) :
    5 * j + 1 ≤ oddCount (8 * j) n := by
  by_contra hmany
  have hsmall : oddCount (8 * j) n ≤ 5 * j := by omega
  let P := 2 ^ (8 * j)
  let r := n % P
  let t := n / P
  have hP : 0 < P := Nat.pow_pos (by decide)
  have hr : r < P := Nat.mod_lt n hP
  have he : n = r + P * t := (Nat.mod_add_div n P).symm
  have hlift := affine_lift (8 * j) r t
  change orbit (8 * j) (r + P * t) =
      orbit (8 * j) r + 3 ^ oddCount (8 * j) r * t ∧
    oddCount (8 * j) (r + P * t) = oddCount (8 * j) r at hlift
  rw [← he] at hlift
  have ha : oddCount (8 * j) r ≤ 5 * j := by
    rw [← hlift.2]
    exact hsmall
  have hslope : 3 ^ oddCount (8 * j) r < P :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) ha) (contracting_slope hj)
  have hb : orbit (8 * j) r < P * P :=
    lt_of_le_of_lt (orbit_le_pow_mul (8 * j) r)
      (Nat.mul_lt_mul_of_pos_left hr hP)
  have ht : P * P + 1 ≤ t := by
    apply (Nat.le_div_iff_mul_le hP).mpr
    change P * (P * P + 1) ≤ n at hn
    simpa only [Nat.mul_comm] using hn
  have hsurvive := hd.2 (8 * j) (Nat.le_refl _)
  rw [hlift.1] at hsurvive
  have hproduct := Nat.mul_le_mul_right t
    (show 3 ^ oddCount (8 * j) r + 1 ≤ P by omega)
  have htbound : t ≤ orbit (8 * j) r := by nlinarith
  omega

theorem survivor_weight {j n : ℕ} (hj : 1 ≤ j)
    (hn : exceptionCutoff j ≤ n) (hd : D j n) :
    2 ^ (5 * j + 1) ≤ weight (8 * j) n := by
  have hr : n % 384 ∈ residues := hd.1.2
  rw [weight, if_pos hr]
  exact Nat.pow_le_pow_right (by decide) (survivor_many_odd hj hn hd)

/-- Finite exceptions contribute only L * B to the weighted count. -/
theorem count_le_weight (p : ℕ → Prop) (f : ℕ → ℕ) (B L : ℕ)
    (h : ∀ n, B ≤ n → p n → L ≤ f n) (X : ℕ) :
    L * DensityCounts.count p X ≤ L * B + prefixSum f X := by
  classical
  induction X with
  | zero => simp [DensityCounts.count, DensityCounts.members, prefixSum]
  | succ X ih =>
    by_cases hB : B ≤ X
    · have hcount : DensityCounts.count p (X + 1) =
          DensityCounts.count p X + (if p X then 1 else 0) := by
        by_cases hp : p X <;>
          simp [DensityCounts.count, DensityCounts.members, List.range_succ,
            List.filter_append, hp]
      rw [hcount, prefixSum]
      by_cases hp : p X
      · have hw := h X hB hp
        simp only [hp, if_true, Nat.mul_add, Nat.mul_one]
        omega
      · simp only [hp, if_false, Nat.add_zero]
        omega
    · have hc : DensityCounts.count p (X + 1) ≤ B :=
        le_trans (DensityCounts.count_le p (X + 1)) (by omega)
      have hm := Nat.mul_le_mul_left L hc
      omega

theorem scaled_count_bound (p : ℕ → Prop) (f : ℕ → ℕ) (B L P : ℕ)
    (hP : 0 < P) (hperiod : ∀ n, f (n + P) = f n)
    (hweight : ∀ n, B ≤ n → p n → L ≤ f n) (X : ℕ) :
    (P * L) * DensityCounts.count p X ≤
      prefixSum f P * X + (P * L * B + P * prefixSum f P) := by
  have hc := count_le_weight p f B L hweight X
  have hw := prefix_periodic_bound f P hP hperiod X
  have hcount : L * DensityCounts.count p X ≤
      L * B + (X / P + 1) * prefixSum f P := by omega
  calc
    (P * L) * DensityCounts.count p X = P * (L * DensityCounts.count p X) := by ring
    _ ≤ P * (L * B + (X / P + 1) * prefixSum f P) := Nat.mul_le_mul_left P hcount
    _ = prefixSum f P * ((X / P) * P) + (P * L * B + P * prefixSum f P) := by ring
    _ ≤ prefixSum f P * X + (P * L * B + P * prefixSum f P) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.div_mul_le_self X P)) _

/-- Convert a uniform affine counting bound into the exact upper-density API. -/
theorem upper_density_of_scaled_count (p : ℕ → Prop) (Q S R : ℕ) (hQ : 0 < Q)
    (h : ∀ X, Q * DensityCounts.count p X ≤ S * X + R) :
    UpperDensityAtMost p ((S : ℝ) / (Q : ℝ)) := by
  intro ε hε
  have hQr : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hden : (0 : ℝ) < (Q : ℝ) * ε := mul_pos hQr hε
  obtain ⟨X₀, hX₀⟩ := exists_nat_gt ((R : ℝ) / ((Q : ℝ) * ε))
  refine ⟨X₀, ?_⟩
  intro X hX hpos
  have hXr : (0 : ℝ) < X := Nat.cast_pos.mpr hpos
  have herr : (R : ℝ) / ((Q : ℝ) * ε) < X :=
    lt_of_lt_of_le hX₀ (Nat.cast_le.mpr hX)
  have he := (div_lt_iff₀ hden).mp herr
  have hc : (Q : ℝ) * (DensityCounts.count p X : ℝ) ≤ (S : ℝ) * X + R := by
    exact_mod_cast h X
  have hs : (S : ℝ) / Q * Q = S := div_mul_cancel₀ _ (ne_of_gt hQr)
  have hsX := congrArg (fun z : ℝ => z * (X : ℝ)) hs
  have hscaled : (Q : ℝ) * (DensityCounts.count p X : ℝ) ≤
      (Q : ℝ) * (((S : ℝ) / Q + ε) * X) := by nlinarith
  unfold naturalFrequency
  apply (div_le_iff₀ hXr).mpr
  exact le_of_mul_le_mul_left hscaled hQr

theorem period_threshold (j : ℕ) :
    period (8 * j) * 2 ^ (5 * j + 1) = 6 * 8192 ^ j := by
  unfold period
  calc
    (3 * 2 ^ (8 * j)) * 2 ^ (5 * j + 1) =
        6 * (2 ^ (8 * j) * 2 ^ (5 * j)) := by rw [pow_succ]; ring
    _ = 6 * 2 ^ (8 * j + 5 * j) := by rw [pow_add]
    _ = 6 * 2 ^ (13 * j) := by rw [show 8 * j + 5 * j = 13 * j by omega]
    _ = 6 * 8192 ^ j := by rw [pow_mul]; norm_num

theorem budget_identity {j : ℕ} (hj : 1 ≤ j) :
    (blockWeight (8 * j) : ℝ) /
      ((period (8 * j) * 2 ^ (5 * j + 1) : ℕ) : ℝ) = geometricBudget j := by
  have hsNat := block_weight_moment (k := 8 * j) (by omega)
  have hp : (3 : ℕ) ^ (8 * j) = 6561 ^ j := by rw [pow_mul]; norm_num
  rw [hp] at hsNat
  have hs : (6561 : ℝ) * (blockWeight (8 * j) : ℝ) = 3648 * (6561 : ℝ) ^ j := by
    exact_mod_cast hsNat
  have hs' : (blockWeight (8 * j) : ℝ) = (3648 / 6561 : ℝ) * (6561 : ℝ) ^ j := by
    nlinarith
  rw [period_threshold]
  push_cast
  rw [hs']
  calc
    ((3648 / 6561 : ℝ) * (6561 : ℝ) ^ j) / (6 * (8192 : ℝ) ^ j) =
        ((3648 / 6561 : ℝ) / 6) * ((6561 : ℝ) ^ j / (8192 : ℝ) ^ j) :=
      mul_div_mul_comm (3648 / 6561 : ℝ) ((6561 : ℝ) ^ j) 6 ((8192 : ℝ) ^ j)
    _ = geometricBudget j := by
      unfold geometricBudget
      rw [div_pow]
      norm_num

end GeometricCount

/-- The original geometric input is now supplied by a proof with no project premises. -/
theorem geometric_refinement_bound : GeometricRefinementBound := by
  intro j hj
  have hk : 7 ≤ 8 * j := by omega
  let P := GeometricCount.period (8 * j)
  let L := 2 ^ (5 * j + 1)
  let B := GeometricCount.exceptionCutoff j
  let S := GeometricCount.blockWeight (8 * j)
  have hP : 0 < P := GeometricCount.period_pos _
  have hL : 0 < L := Nat.pow_pos (by decide)
  have hcount : ∀ X, (P * L) * DensityCounts.count (D j) X ≤
      S * X + (P * L * B + P * S) := by
    intro X
    exact GeometricCount.scaled_count_bound (D j) (GeometricCount.weight (8 * j))
      B L P hP (GeometricCount.weight_periodic hk)
      (fun n hn hd => GeometricCount.survivor_weight hj hn hd) X
  have hd := GeometricCount.upper_density_of_scaled_count (D j) (P * L) S
    (P * L * B + P * S) (Nat.mul_pos hP hL) hcount
  change UpperDensityAtMost (D j)
    ((GeometricCount.blockWeight (8 * j) : ℝ) /
      ((GeometricCount.period (8 * j) * 2 ^ (5 * j + 1) : ℕ) : ℝ)) at hd
  rw [GeometricCount.budget_identity hj] at hd
  exact hd

theorem dinf_natural_density_zero : NaturalDensityZero DInf :=
  geometric_refinement_implies_null_limit geometric_refinement_bound

end ConditionalClosure
