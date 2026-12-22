import RRHerglotzFrontier.Spine.E10RationalCertificate
import URHConditional.Spine.S01.Spine.Stability
import URHConditional.Spine.S01.Spine.Descent

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace URHConditional.RRHerglotzFrontier

open S01Core

theorem digit_close (L : Input) (m r : ℕ) (hr : 2 ≤ r) (hrm : r ≤ m) :
    |(digitQ L.code m r : ℝ) - L.a r| ≤ (err m : ℝ) := by
  have hm : 0 < m := by omega
  unfold digitQ err
  push_cast
  rw [show (L.code.digit m r : ℝ) / (m : ℝ)^4 - L.a r =
    ((L.code.digit m r : ℝ) - (m : ℝ)^4 * L.a r) / (m : ℝ)^4 by
      field_simp <;> ring, abs_div, abs_of_pos (by positivity : 0 < (m : ℝ)^4)]
  exact div_le_div_of_nonneg_right (L.rounding m r hr hrm) (by positivity)

theorem controlled (L : Input) : Controlled L.code L.d := by
  refine ⟨L.pos, ?_, ?_⟩
  · intro m r hr hrm
    have h := (abs_sub_abs_le_abs_sub (digitQ L.code m r : ℝ) (L.a r)).trans
      (digit_close L m r hr hrm)
    have h' : |(digitQ L.code m r : ℝ)| ≤ (L.d : ℝ) * r + (err m : ℝ) := by
      linarith only [h, L.growth r hr]
    exact_mod_cast h'
  · intro m n r hr hrm hmn
    have h : |(digitQ L.code m r : ℝ) - (digitQ L.code n r : ℝ)| ≤
        (err m : ℝ) + (err n : ℝ) := by
      refine (abs_sub_le _ (L.a r) _).trans (add_le_add (digit_close L m r hr hrm) ?_)
      rw [abs_sub_comm]
      exact digit_close L n r hr (hrm.trans hmn)
    exact_mod_cast h

theorem grid_positive (L : Input) (n i j : ℕ) (hn : 2 ≤ n) :
    0 < grid L.code n i j :=
  S01Core.grid_pos (controlled L) L.biasBound n i j hn

/- Adapted from the finite rounding argument in S01.Spine.Stability. -/
def partialQ (c : Code) (m i k : ℕ) : ℚ :=
  ∑ r ∈ Finset.Icc 2 k, digitQ c m r / (r : ℚ)^(6+i)

def rawSample (c : Code) (m i : ℕ) : ℚ :=
  (c.bias : ℚ) * harmonic (6+i) + (c.pole : ℚ) / (5+(i : ℚ)) - partialQ c m i m

private theorem floor_gap (a b : ℤ) (hb : 0 < b) :
    0 ≤ (a : ℚ) / b - ((a / b : ℤ) : ℚ) ∧
    (a : ℚ) / b - ((a / b : ℤ) : ℚ) ≤ 1 := by
  have he : (↑(a % b) : ℚ) + (b : ℚ) * ↑(a / b) = (a : ℚ) := by
    exact_mod_cast Int.emod_add_mul_ediv a b
  have h0 : (0 : ℚ) ≤ ↑(a % b) := by exact_mod_cast Int.emod_nonneg a hb.ne'
  have h1 : (↑(a % b) : ℚ) < b := by exact_mod_cast Int.emod_lt_of_pos a hb
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  constructor
  · rw [sub_nonneg, le_div_iff₀ hb']
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hb']
    linarith

theorem raw_rounding (c : Code) (m i : ℕ) (hm : 2 ≤ m) :
    |sample c m i - rawSample c m i| ≤ 1 / (m : ℚ)^3 := by
  let A := (m : ℚ)^4 * c.bias * harmonic (6+i)
  let B := (m : ℚ)^4 * c.pole / (5+(i : ℚ))
  let t (r : ℕ) := (c.digit m r : ℚ) / (r : ℚ)^(6+i)
  let u (r : ℕ) := c.digit m r / (r : ℤ)^(6+i)
  let J := Finset.Icc 2 m
  have hq : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have mp : (0 : ℚ) < m := by linarith
  have ht (r : ℕ) (hr : r ∈ J) : 0 ≤ t r - (u r : ℚ) ∧ t r - (u r : ℚ) ≤ 1 := by
    have hrp : 0 < r := lt_of_lt_of_le (by decide : 0 < 2) (Finset.mem_Icc.mp hr).1
    have h := floor_gap (c.digit m r) ((r : ℤ)^(6+i)) (by positivity)
    push_cast at h
    exact h
  have htl : 0 ≤ ∑ r ∈ J, (t r - (u r : ℚ)) :=
    Finset.sum_nonneg fun r hr => (ht r hr).1
  have htu : (∑ r ∈ J, (t r - (u r : ℚ))) ≤ (m : ℚ) := by
    have hcard : J.card ≤ m := by
      dsimp [J]
      rw [Nat.card_Icc]
      omega
    calc
      _ ≤ ∑ _r ∈ J, (1 : ℚ) := Finset.sum_le_sum fun r hr => (ht r hr).2
      _ = (J.card : ℚ) := by simp
      _ ≤ (m : ℚ) := by exact_mod_cast hcard
  have e : sample c m i - rawSample c m i =
      ((⌊A⌋ : ℚ) - A + ((⌊B⌋ : ℚ) - B) +
        ∑ r ∈ J, (t r - (u r : ℚ))) / (m : ℚ)^4 := by
    have hpart : partialQ c m i m = (∑ r ∈ J, t r) / (m : ℚ)^4 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp [digitQ, t]
      ring
    rw [Finset.sum_sub_distrib]
    unfold sample word rawSample
    rw [hpart]
    push_cast
    dsimp only [J, u, A, B]
    field_simp
    <;> ring
  rw [e, abs_div, abs_of_pos (pow_pos mp 4)]
  have hh : 1 / (m : ℚ)^3 = (m : ℚ) / (m : ℚ)^4 := by field_simp
  rw [hh]
  apply div_le_div_of_nonneg_right _ (pow_pos mp 4).le
  rw [abs_le]
  constructor <;> linarith [Int.floor_le A, Int.lt_floor_add_one A, Int.floor_le B,
    Int.lt_floor_add_one B]

/- Integer clearing keeps the positive natural denominator. -/
theorem clear_vector_nat {d : ℕ} (v : Fin d → ℚ) :
    ∃ (a : ℕ) (z : Fin d → ℤ), 0 < a ∧ ∀ i, (z i : ℚ) = (a : ℚ) * v i := by
  let N := ∏ i : Fin d, (v i).den
  have hp : 0 < N := Finset.prod_pos fun i _ => (v i).den_pos
  have hs (i : Fin d) : ∃ t : ℤ, (t : ℚ) = (N : ℚ) * v i := by
    have hd : (v i).den ∣ N :=
      Finset.dvd_prod_of_mem (fun j : Fin d => (v j).den) (Finset.mem_univ i)
    obtain ⟨k, hk⟩ := hd
    have hn : (0 : ℚ) < ((v i).den : ℚ) := by exact_mod_cast (v i).den_pos
    have he : ((v i).num : ℚ) = v i * ((v i).den : ℚ) :=
      (div_eq_iff hn.ne').mp (Rat.num_div_den (v i))
    refine ⟨(k : ℤ) * (v i).num, ?_⟩
    rw [hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, he]
    ring
  choose z hz using hs
  exact ⟨N, z, hp, hz⟩

theorem mixed_of_negative (L : Input) {m : ℕ} (u : Fin m → ℤ) (M : ℕ)
    (hM : 2 ≤ M) (h : extendedScore L.code u M < 0) : Mixed u := by
  constructor
  · by_contra! hn
    refine (not_le_of_gt h) (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => ?_)
    have hi : (u i : ℚ) ≤ 0 := by exact_mod_cast hn i
    have hj : (u j : ℚ) ≤ 0 := by exact_mod_cast hn j
    exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg hi (grid_positive L M i.val j.val hM).le) hj
  · by_contra! hn
    refine (not_le_of_gt h) (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => ?_)
    have hi : 0 ≤ (u i : ℚ) := by exact_mod_cast hn i
    have hj : 0 ≤ (u j : ℚ) := by exact_mod_cast hn j
    exact mul_nonneg (mul_nonneg hi (grid_positive L M i.val j.val hM).le) hj

theorem rejects (c : Code) {m : ℕ} (u : Fin m → ℤ) (M : ℕ)
    (hm : m ≤ M) (h : extendedScore c u M < 0) : ¬ Pass c M := by
  intro hp
  exact (not_le_of_gt h) (S01Core.block_nonneg hp hm (fun i => (u i : ℚ)))

end URHConditional.RRHerglotzFrontier
end
