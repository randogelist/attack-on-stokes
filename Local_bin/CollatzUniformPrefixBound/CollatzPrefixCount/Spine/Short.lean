import CollatzPrefixCount.Spine.Records
import CollatzPrefixCount.Spine.Minimum

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ConditionalClosure.Reciprocal20

open CollatzAP Real
open scoped BigOperators

def scale (Y : ℕ) : ℝ := (Y : ℝ) ^ ((1 : ℝ) / 100000)
def gamma20 : ℝ := 5001 / 100000

theorem scale_one {Y : ℕ} (hY : 1 ≤ Y) : 1 ≤ scale Y :=
  Real.one_le_rpow (by exact_mod_cast hY) (by norm_num)

theorem scale_pos {Y : ℕ} (hY : 1 ≤ Y) : 0 < scale Y :=
  zero_lt_one.trans_le (scale_one hY)

theorem scale_identity {Y : ℕ} (hY : 1 ≤ Y) :
    (scale Y ^ (5001 : ℕ))⁻¹ = (Y : ℝ) ^ (-gamma20) := by
  have hn : 0 ≤ (Y : ℝ) := Nat.cast_nonneg Y
  have he : ((1 : ℝ) / 100000) * ((5001 : ℕ) : ℝ) = gamma20 := by
    norm_num [gamma20]
  unfold scale
  rw [← Real.rpow_mul_natCast hn, he, Real.rpow_neg hn]

/-- The factor from the cubic time budget loses exactly 3/100000.
The shell exponent therefore leaves the full required prefix exponent. -/
theorem shell_scale_identity {Y : ℕ} (hy : 0 < (Y : ℝ)) :
    scale Y ^ 3 * (Y : ℝ) ^ (-(5004 / 100000 : ℝ)) = (Y : ℝ) ^ (-gamma20) := by
  have he : (1 / 100000 : ℝ) * ((3 : ℕ) : ℝ) + -(5004 / 100000 : ℝ) =
      -gamma20 := by norm_num [gamma20]
  unfold scale
  rw [← Real.rpow_mul_natCast hy.le, ← Real.rpow_add hy, he]

theorem prefix_le (p : ℕ → Prop) (X : ℕ) : prefixCount p X ≤ X := by
  classical
  unfold prefixCount
  exact (Finset.card_filter_le _ _).trans (by simp [Nat.card_Icc])

/-- Only one finite time, the binary logarithm, is tested at each y. -/
def slowSites (K Y X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc Y X).filter (slow K)

def SlowMass (K : ℕ) (C : ℝ) : Prop :=
  ∀ Y X : ℕ, 1 ≤ Y →
    (∑ y ∈ slowSites K Y X, (y : ℝ)⁻¹) ≤ C * (Y : ℝ) ^ (-(5004 / 100000 : ℝ))

def ShortTail (A : ℝ) : Prop :=
  ∀ Y X : ℕ, 1 ≤ Y → (X : ℝ) ≤ 2 * exp (scale Y) →
    (prefixCount (OrbitTail Y) X : ℝ) ≤ A * (Y : ℝ) ^ (-gamma20) * X

/-- All starts are charged to actual records. Each record costs at most
the cube of the time budget times the sample length divided by its value. -/
theorem finite_short_count {K Y X T : ℕ} (hK : 0 < K) (hTY : T ≤ Y)
    (ht : X ^ K < 2 ^ (T + 1)) :
    (prefixCount (OrbitTail Y) X : ℝ) ≤
      ((T : ℝ) + 1)^3 * X * ∑ y ∈ slowSites K Y X, (y : ℝ)⁻¹ := by
  classical
  let S := (Finset.Icc 1 X).filter (OrbitTail Y)
  refine record_cover_count (X := X) (T := T) S (slowSites K Y X) ?_ ?_
  · intro y hy
    obtain ⟨hl, hh⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hy).1
    exact ⟨by omega, by omega, hh⟩
  · intro n hn
    obtain ⟨hm, horb⟩ := Finset.mem_filter.mp hn
    have hu := (Finset.mem_Icc.mp hm).2
    obtain ⟨t, htt, hs, hr⟩ := slow_record hK horb hu ht
    have hny : orbit t n ≤ n := hr 0 (Nat.zero_le _)
    exact ⟨hu, orbit t n, Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨horb.2 t, hny.trans hu⟩, hs⟩, t, htt, rfl, hr⟩

def timeFactor (K : ℕ) : ℝ := K * (log 2 + 1) / log 2 + 1

theorem timeFactor_pos (K : ℕ) : 0 < timeFactor K := by
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  unfold timeFactor
  positivity

theorem short_clock (K X : ℕ) {d : ℝ} (hd : 1 ≤ d) (hX : 0 < X)
    (hx : (X : ℝ) ≤ 2 * exp d) :
    ∃ T : ℕ, X ^ K < 2 ^ (T + 1) ∧ (T : ℝ) + 1 ≤ timeFactor K * d := by
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  have hxp : 0 < (X : ℝ) := Nat.cast_pos.mpr hX
  have hu : log (X : ℝ) ≤ (log 2 + 1) * d := by
    have h := Real.log_le_log hxp hx
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h
    rw [add_mul, one_mul]
    exact h.trans (add_le_add (by simpa using mul_le_mul_of_nonneg_left hd hl.le) le_rfl)
  let r := (K : ℝ) * (log 2 + 1) / log 2 * d
  have hp : 0 ≤ r := by
    have hd0 := zero_le_one.trans hd
    unfold r
    positivity
  refine ⟨⌊r⌋₊, ?_, ?_⟩
  · have hh : (K : ℝ) * log (X : ℝ) < ((⌊r⌋₊ : ℝ) + 1) * log 2 := by
      calc
        _ ≤ (K : ℝ) * ((log 2 + 1) * d) :=
          mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg K)
        _ = r * log 2 := by unfold r; field_simp <;> ring
        _ < _ := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one r) hl
    have he : (X : ℝ) ^ K < (2 : ℝ) ^ (⌊r⌋₊ + 1) := by
      apply (Real.log_lt_log_iff (pow_pos hxp _) (by positivity)).mp
      rw [Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_one]
      exact hh
    exact_mod_cast he
  · have hf := Nat.floor_le hp
    dsimp only [r, timeFactor] at hf ⊢
    rw [add_mul, one_mul]
    exact add_le_add hf hd

theorem slow_mass_short {K : ℕ} {C : ℝ} (hK : 0 < K) (hC : 0 ≤ C)
    (hm : SlowMass K C) :
    ShortTail (timeFactor K + timeFactor K ^ 3 * C) := by
  intro Y X hY hX
  have hy : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hyp : 0 < (Y : ℝ) := zero_lt_one.trans_le hy
  have hd := scale_pos hY
  have hf := timeFactor_pos K
  have hq : 0 ≤ (Y : ℝ) ^ (-gamma20) := (Real.rpow_pos_of_pos hyp _).le
  by_cases hx : X = 0
  · have hz := prefix_le (OrbitTail Y) X
    rw [hx] at hz ⊢
    simp [Nat.eq_zero_of_le_zero hz]
  obtain ⟨T, ht, hT⟩ := short_clock K X (scale_one hY) (Nat.pos_of_ne_zero hx) hX
  rcases le_total T Y with hs | hs
  · have hbudget := (shell_scale_identity hyp).le
    calc
      _ ≤ _ := finite_short_count hK hs ht
      _ ≤ (timeFactor K * scale Y)^3 * X *
            (C * (Y : ℝ) ^ (-(5004 / 100000 : ℝ))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hT 3) (Nat.cast_nonneg X)) (hm Y X hY)
          (Finset.sum_nonneg fun y _ => inv_nonneg.mpr (Nat.cast_nonneg y)) (by positivity)
      _ = (timeFactor K ^ 3 * C * X) *
            (scale Y ^ 3 * (Y : ℝ) ^ (-(5004 / 100000 : ℝ))) := by
        rw [mul_pow (timeFactor K) (scale Y) 3]
        ac_rfl
      _ ≤ (timeFactor K ^ 3 * C * X) * (Y : ℝ) ^ (-gamma20) :=
        mul_le_mul_of_nonneg_left hbudget (by positivity)
      _ ≤ _ := by
        rw [add_mul, add_mul, mul_right_comm (timeFactor K ^ 3 * C) (X : ℝ)]
        exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg hf.le hq) (Nat.cast_nonneg X))
  · have hy' : (Y : ℝ) ≤ timeFactor K * scale Y :=
      (Nat.cast_le.mpr hs : (Y : ℝ) ≤ T).trans ((le_add_of_nonneg_right zero_le_one).trans hT)
    have hsmall : (Y : ℝ) ^ gamma20 ≤ timeFactor K := by
      refine le_of_mul_le_mul_right ?_ hd
      unfold scale at hy' ⊢
      rw [← Real.rpow_add hyp]
      refine le_trans ?_ hy'
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le hy
          (show gamma20 + (1 : ℝ) / 100000 ≤ 1 by norm_num [gamma20]))
    have hone : 1 ≤ timeFactor K * (Y : ℝ) ^ (-gamma20) := by
      rw [Real.rpow_neg hyp.le, ← div_eq_mul_inv]
      exact (one_le_div₀ (Real.rpow_pos_of_pos hyp _)).mpr hsmall
    have hle : (prefixCount (OrbitTail Y) X : ℝ) ≤ (X : ℝ) :=
      Nat.cast_le.mpr (prefix_le _ _)
    refine hle.trans ?_
    have hbig := hone.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (show 0 ≤ timeFactor K ^ 3 * C by positivity)) hq)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hbig (Nat.cast_nonneg X : (0 : ℝ) ≤ X)

end ConditionalClosure.Reciprocal20
end
