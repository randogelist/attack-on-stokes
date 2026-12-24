import Mathlib.Tactic
namespace IsingMatching
theorem PC31_CONTRACTION_ITERATE (u : ℕ → ℝ) (L : ℕ) (c : ℝ)
    (hc : 0 ≤ c) (h : ∀ n, u (n + L) ≤ c * u n) (r k : ℕ) :
    u (r + k * L) ≤ c ^ k * u r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    calc
      u (r + k * L + L) ≤ c * u (r + k * L) := h _
      _ ≤ c * (c ^ k * u r) := mul_le_mul_of_nonneg_left ih hc
      _ = c ^ (k + 1) * u r := by rw [pow_succ]; ring

theorem PC31_GEOMETRIC_MAJORANT (c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (k : ℕ) : c^k * (1 + (k : ℝ)*(1-c)) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have h : c * (1 + ((k : ℝ)+1)*(1-c)) ≤ 1 + (k : ℝ)*(1-c) := by
      have hn := mul_nonneg (show 0 ≤ (k : ℝ)+1 by positivity) (sq_nonneg (1-c))
      nlinarith
    calc
      _ = c^k * (c*(1+((k : ℝ)+1)*(1-c))) := by ring
      _ ≤ c^k*(1+(k : ℝ)*(1-c)) := mul_le_mul_of_nonneg_left h (pow_nonneg hc _)
      _ ≤ 1 := ih

theorem PC31_RADIUS_BOUND (R L : ℕ) (hL : 0 < L) :
    R + 1 ≤ 2 * L * (R / L / 2 + 1) := by
  have hr := Nat.mod_lt R hL
  have hd := Nat.mod_add_div R L
  have hq : R / L + 1 ≤ 2 * (R / L / 2 + 1) := by omega
  calc
    R + 1 ≤ L * (R / L + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    _ ≤ L * (2 * (R / L / 2 + 1)) := Nat.mul_le_mul_left L hq
    _ = _ := by ring

theorem PC31_CONTRACTION_RADIUS (u : ℕ → ℝ) (L : ℕ) (c : ℝ)
    (hc : 0 ≤ c) (hstep : ∀ n, u (n+L) ≤ c*u n)
    (hu : ∀ n, u n ≤ 1) (R : ℕ) : u R ≤ c^(R/L) := by
  have h := PC31_CONTRACTION_ITERATE u L c hc hstep (R % L) (R / L)
  rw [Nat.mul_comm (R / L) L, Nat.mod_add_div] at h
  exact h.trans (by simpa using mul_le_mul_of_nonneg_left (hu (R%L)) (pow_nonneg hc (R/L)))

theorem PC31_WEIGHTED_DECAY (u : ℕ → ℝ) (L : ℕ) (c : ℝ)
    (hL : 0 < L) (hc : 0 ≤ c) (hc1 : c < 1)
    (hu : ∀ n, u n ≤ 1) (hstep : ∀ n, u (n+L) ≤ c*u n)
    (R : ℕ) : (1-c)^2 * ((R : ℝ)+1)^2 * u R ≤ 4*(L : ℝ)^2 := by
  let k := R / L / 2
  have hz : 0 ≤ c^k := pow_nonneg hc _
  have hq : 2*k ≤ R/L := by dsimp [k]; omega
  have hU : u R ≤ (c^k)^2 := by
    calc
      u R ≤ c^(R/L) := PC31_CONTRACTION_RADIUS u L c hc hstep hu R
      _ ≤ c^(2*k) := pow_le_pow_of_le_one hc hc1.le hq
      _ = (c^k)^2 := by rw [mul_comm, pow_mul]
  have hR : (R : ℝ)+1 ≤ 2*(L : ℝ)*((k : ℝ)+1) := by
    exact_mod_cast PC31_RADIUS_BOUND R L hL
  have hM := PC31_GEOMETRIC_MAJORANT c hc hc1.le k
  have hB : (1-c)*((k : ℝ)+1)*c^k ≤ 1 := by
    calc
      _ ≤ (1+(k : ℝ)*(1-c))*c^k :=
        mul_le_mul_of_nonneg_right (by nlinarith) hz
      _ ≤ 1 := by simpa [mul_comm] using hM
  have hA : 0 ≤ (1-c)*((R : ℝ)+1) := mul_nonneg (by linarith) (by positivity)
  have hC : (1-c)*((R : ℝ)+1)*c^k ≤ 2*(L : ℝ) := by
    calc
      _ ≤ (1-c)*(2*(L : ℝ)*((k : ℝ)+1))*c^k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (by linarith)) hz
      _ = 2*(L : ℝ)*((1-c)*((k : ℝ)+1)*c^k) := by ring
      _ ≤ 2*(L : ℝ) := by
        simpa using mul_le_mul_of_nonneg_left hB (show 0 ≤ 2*(L : ℝ) by positivity)
  calc
    _ ≤ (1-c)^2*((R : ℝ)+1)^2*(c^k)^2 :=
      mul_le_mul_of_nonneg_left hU (by positivity)
    _ = ((1-c)*((R : ℝ)+1)*c^k)^2 := by ring
    _ ≤ (2*(L : ℝ))^2 := pow_le_pow_left₀ (mul_nonneg hA hz) hC 2
    _ = _ := by ring

theorem PC31_QUADRATIC_DECAY (u : ℕ → ℝ) (L : ℕ) (c : ℝ)
    (hL : 0 < L) (hc : 0 ≤ c) (hc1 : c < 1)
    (hu : ∀ n, u n ≤ 1) (hstep : ∀ n, u (n+L) ≤ c*u n) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, u R ≤ K / ((R : ℝ)+1)^2 := by
  have hd : 0 < 1-c := sub_pos.mpr hc1
  have hLr : 0 < (L : ℝ) := by exact_mod_cast hL
  refine ⟨4*(L : ℝ)^2/(1-c)^2, by positivity, ?_⟩
  intro R
  apply (le_div_iff₀ (by positivity)).2
  apply (le_div_iff₀ (by positivity)).2
  calc
    u R * ((R : ℝ)+1)^2 * (1-c)^2 =
      (1-c)^2 * ((R : ℝ)+1)^2 * u R := by ring
    _ ≤ 4*(L : ℝ)^2 := PC31_WEIGHTED_DECAY u L c hL hc hc1 hu hstep R

end IsingMatching

namespace IsingMatching
theorem PC31_CONTRACTION_INF_ZERO (u : ℕ → ℝ) (L : ℕ) (c : ℝ)
    (hL : 0 < L) (hc : 0 ≤ c) (hc1 : c < 1)
    (hu : ∀ n, u n ≤ 1) (hn : ∀ n, 0 ≤ u n)
    (hstep : ∀ n, u (n+L) ≤ c*u n) :
    (⨅ n, u n) = 0 := by
  have hb : BddBelow (Set.range u) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hn n⟩
  apply le_antisymm _ (le_ciInf hn)
  by_contra h
  have hp : 0 < ⨅ n, u n := lt_of_not_ge h
  obtain ⟨K, hK, hdec⟩ := PC31_QUADRATIC_DECAY u L c hL hc hc1 hu hstep
  obtain ⟨N, hN⟩ := exists_nat_gt (K / (⨅ n, u n))
  have hN0 : 0 ≤ (N : ℝ) := by positivity
  have hmul := (div_lt_iff₀ hp).mp hN
  have hmul' : K < (⨅ n, u n) * (N : ℝ) := by nlinarith [hmul]
  have hle := (ciInf_le hb N).trans (hdec N)
  have hh := (le_div_iff₀ (show 0 < ((N : ℝ)+1)^2 by positivity)).mp hle
  have hs : (N : ℝ) ≤ ((N : ℝ)+1)^2 := by nlinarith
  exact (not_lt_of_ge (le_trans (mul_le_mul_of_nonneg_left hs hp.le) hh)) hmul'
end IsingMatching
