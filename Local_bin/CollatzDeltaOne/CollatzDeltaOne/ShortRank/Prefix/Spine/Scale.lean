import CollatzDeltaOne.ShortRank.Prefix.Spine.Finite

/-!
The variable cutoff exponent is n+k. The fixed factor 2^k cancels
before the number of captured starts enters the comparison.
-/
namespace CollatzDeltaOne.ShortRank.Prefix
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 600000

/-- An arbitrarily small loss is necessary to allow equality at d. -/
def FloorTest (d : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, ∃ T : ℕ,
    d - ε ≤ ((captured (2^n) T).card : ℝ) / ((2^n : ℕ) : ℝ)

theorem floor_iff {d δ : ℝ} (ht : Tendsto share atTop (𝓝 δ)) :
    FloorTest d ↔ d ≤ δ := by
  have hp := dyadic_limit ht
  constructor
  · intro test
    by_contra! h
    obtain ⟨b,hb,hbd⟩ := exists_between h
    obtain ⟨n,⟨T,hw⟩,hn⟩ :=
      ((test (d-b) (sub_pos.mpr hbd)).and_eventually (hp.eventually (gt_mem_nhds hb))).exists
    rw [sub_sub_cancel] at hw
    have hc : ((captured (2^n) T).card : ℝ) / ((2^n : ℕ) : ℝ) ≤ portion (2^n) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (captured_le (2^n) T))
        (Nat.cast_nonneg (2^n : ℕ))
    exact (not_lt_of_ge (hw.trans hc)) hn
  · intro hd ε he
    have hlt := (sub_lt_self d he).trans_le hd
    apply Filter.Eventually.frequently
    filter_upwards [hp.eventually (lt_mem_nhds hlt)] with n hn
    obtain ⟨T,hT⟩ := captured_eq (2^n)
    refine ⟨T,?_⟩
    rw [hT]
    exact le_of_lt hn

def ScaledTest (k : ℕ) (u v : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, ∃ T : ℕ,
    (u - ε) * (2 : ℝ)^n ≤ v * ((captured (2^(n+k)) T).card : ℝ)

private theorem scale_at (u v ε : ℝ) (k n c : ℕ) (hv : 0 < v) :
    u / (v * 2^k) - ε / (v * 2^k) ≤ (c : ℝ) / ((2^(n+k) : ℕ) : ℝ) ↔
      (u - ε) * 2^n ≤ v * (c : ℝ) := by
  have hk : (0 : ℝ) < 2^k := pow_pos zero_lt_two k
  have hn : (0 : ℝ) < 2^n := pow_pos zero_lt_two n
  rw [← sub_div, Nat.cast_pow, Nat.cast_ofNat, pow_add,
    div_le_div_iff₀ (mul_pos hv hk) (mul_pos hn hk),
    ← mul_assoc (u-ε), ← mul_assoc (c : ℝ), mul_comm (c : ℝ) v]
  exact ⟨fun h => le_of_mul_le_mul_right h hk,
    fun h => mul_le_mul_of_nonneg_right h hk.le⟩

theorem scale_iff (k : ℕ) (u v : ℝ) (hv : 0 < v) :
    FloorTest (u / (v * 2^k)) ↔ ScaledTest k u v := by
  have hp : 0 < v * 2^k := mul_pos hv (pow_pos zero_lt_two k)
  constructor
  · intro test ε he
    apply frequently_atTop.2
    intro N
    obtain ⟨m,hm,T,ht⟩ :=
      frequently_atTop.1 (test (ε / (v * 2^k)) (div_pos he hp)) (N+k)
    have hmk := (Nat.le_add_left k N).trans hm
    have heq : m = m-k+k := (Nat.sub_add_cancel hmk).symm
    rw [heq] at hm ht
    exact ⟨m-k,Nat.le_of_add_le_add_right hm,T,(scale_at u v ε k (m-k) _ hv).mp ht⟩
  · intro test ε he
    apply frequently_atTop.2
    intro N
    obtain ⟨n,hn,T,ht⟩ :=
      frequently_atTop.1 (test ((v * 2^k) * ε) (mul_pos hp he)) N
    refine ⟨n+k,hn.trans (Nat.le_add_right n k),T,?_⟩
    have hh := (scale_at u v ((v * 2^k) * ε) k n _ hv).mpr ht
    have hε : (v * 2^k) * ε / (v * 2^k) = ε :=
      (div_eq_iff hp.ne').mpr (mul_comm _ _)
    rw [hε] at hh
    exact hh

/-- Cancel the full 2^q in (2l)^q at symbolic exponents. -/
private theorem reduce_weight (e q l : ℕ) (hp : 0 < l) (hc : (l:ℝ) = 3^e) :
    ((2 * (l:ℝ))^q) / (4:ℝ)^(q*l) =
      (3:ℝ)^(e*q) / 2^(2*(q*l)-q) := by
  have he : q ≤ 2*(q*l) := (Nat.le_mul_of_pos_right q hp).trans
    (Nat.le_mul_of_pos_left _ Nat.zero_lt_two)
  have hd : (4:ℝ)^(q*l) = 2^q * 2^(2*(q*l)-q) := by
    rw [← pow_add, Nat.add_sub_of_le he, pow_mul (2:ℝ) 2 (q*l),
      show (2:ℝ)^2 = 4 by norm_num]
  rw [hd, mul_pow, hc, ← pow_mul (3:ℝ) e q,
    mul_div_mul_left _ _ (pow_pos (zero_lt_two : (0:ℝ) < 2) q).ne']

private theorem reduce_constant (x y : ℝ) (k : ℕ) :
    99 / (2000*x) * (y / 2^k) = 99*y / (125*x * 2^(k+4)) := by
  have he : 2000*x * 2^k = 125*x * 2^(k+4) := by
    rw [pow_add]
    ring
  rw [div_mul_div_comm, he]

-- Keep identical outer definitions on both sides of specialization.
-- In particular, comparing a named shift to a closed sum can force the
-- kernel to reduce the product q*l inside natural-number subtraction.
private def shiftAt (q l : ℕ) : ℕ := 2*(q*l)-q+4
private noncomputable def numeratorAt (b : ℕ) : ℝ := 99 * 3^b
private noncomputable def scaleAt (x : ℝ) : ℝ := 125*x

private theorem reduce_floor (e q l b : ℕ) (x : ℝ)
    (hp : 0 < l) (hc : (l:ℝ) = 3^e) (hb : e*q = b) :
    99 / (2000*x) * (((2 * (l:ℝ))^q) / (4:ℝ)^(q*l)) =
      numeratorAt b / (scaleAt x * 2^(shiftAt q l)) := by
  unfold numeratorAt scaleAt shiftAt
  rw [reduce_weight e q l hp hc, hb, reduce_constant]

noncomputable def floorShift : ℕ := shiftAt Q L
noncomputable def floorNumerator : ℝ := numeratorAt (2^74)
noncomputable def floorScale : ℝ := scaleAt (Real.log (4/3))

theorem floorScale_pos : 0 < floorScale :=
  mul_pos (by norm_num : (0:ℝ) < 125) (Real.log_pos (by norm_num : (1:ℝ) < 4/3))

private theorem cast_length (e : ℕ) :
    ((3^e : ℕ) : ℝ) = (3:ℝ)^e := by
  rw [Nat.cast_pow, Nat.cast_ofNat]

private theorem length_cast : (L:ℝ) = (3:ℝ)^(2^34 : ℕ) :=
  cast_length (2^34)

private theorem length_pos : 0 < L :=
  pow_pos (by decide : 0 < (3:ℕ)) (2^34 : ℕ)

private theorem exponent_eq : (2:ℕ)^34 * Q = (2:ℕ)^74 :=
  (pow_add (2:ℕ) 34 40).symm

theorem reduced_lower : lower = floorNumerator / (floorScale * 2^floorShift) :=
  lower_formula.trans
    (reduce_floor (2^34) Q L (2^74) (Real.log (4/3)) length_pos length_cast exponent_eq)

end CollatzDeltaOne.ShortRank.Prefix
