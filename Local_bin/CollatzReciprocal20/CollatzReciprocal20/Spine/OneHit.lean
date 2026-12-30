import CollatzReciprocal20.Spine.Quota

/-! No path avoids all large phases once the rank is large.
A shortfall with quota one forces a full run of zero carries. -/

namespace CollatzRS20
open Finset
set_option maxHeartbeats 8000000
variable {D : ℕ} [NeZero D]

def centered (D a : ℕ) (x : ℕ × ℕ) : ℤ :=
  let v := phaseResidue D a x
  if 2*v ≤ D then (v:ℤ) else (v:ℤ) - D

theorem centered_cast (a : ℕ) (x : ℕ × ℕ) :
    (↑(centered D a x) : ZMod D) = -((↑(x.2 * 2^(2*(x.1-1))) : ZMod D) * (a : ZMod D)) := by
  dsimp only [centered]
  split <;> simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_self, sub_zero,
    phaseResidue, ZMod.natCast_zmod_val]

theorem centered_small (a : ℕ) (x : ℕ × ℕ) (hx : middleHit D a x = 0) :
    14 * (centered D a x).natAbs < D := by
  have hv : phaseResidue D a x < D := by unfold phaseResidue; exact ZMod.val_lt _
  unfold middleHit at hx
  dsimp only [centered]
  split_ifs at * <;> omega

/-- Exact, signed, carry-free equation at two consecutive small phases. -/
theorem centered_step (a d c : ℕ) (b : Fin 3)
    (h₁ : middleHit D a (d+2,c) = 0)
    (h₂ : middleHit D a (d+1,c*3^b.val) = 0) :
    4 * centered D a (d+1,c*3^b.val) = (3:ℤ)^b.val * centered D a (d+2,c) := by
  let y := centered D a (d+1,c*3^b.val)
  let x := centered D a (d+2,c)
  have he : (D : ℤ) ∣ 4*y - 3^b.val*x := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    dsimp only [x,y]
    rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_pow, centered_cast, centered_cast]
    try dsimp only
    rw [show 2*(d+2-1) = 2*d+2 by omega, show 2*(d+1-1) = 2*d by omega,
      pow_add (2:ℕ) (2*d) 2]
    push_cast
    ring
  have hx : 14*x.natAbs < D := centered_small a _ h₁
  have hy : 14*y.natAbs < D := centered_small a _ h₂
  have hb : (3:ℤ)^b.val = 1 ∨ (3:ℤ)^b.val = 3 ∨ (3:ℤ)^b.val = 9 := by
    fin_cases b <;> decide
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs he
  rcases hb with hh | hh | hh <;> rw [hh] <;> omega

theorem shortfall_zero (D a d : ℕ) (x : ℕ × ℕ) : shortfall D a d 0 x = 0 := by
  induction d generalizing x with
  | zero => simp [shortfall]
  | succ d ih => simp [shortfall, ih]

private theorem initial_small (a d c : ℕ) (hm : shortfall D a (d+1) 1 (d+1,c) ≠ 0) :
    middleHit D a (d+1,c) = 0 := by
  by_contra h
  have hh : 1 - middleHit D a (d+1,c) = 0 := by omega
  apply hm
  rw [shortfall]
  simp only [hh, shortfall_zero, mul_zero, sum_const_zero]

theorem zero_run_divides (a d c : ℕ) (hm : shortfall D a (d+1) 1 (d+1,c) ≠ 0) :
    4^d ∣ (centered D a (d+1,c)).natAbs := by
  induction d generalizing c with
  | zero => simp
  | succ d ih =>
    have h₁ := initial_small a (d+1) c hm
    have hex : ∃ b : Fin 3, shortfall D a (d+1) 1 (d+1,c*3^b.val) ≠ 0 := by
      by_contra! h
      apply hm
      rw [shortfall, h₁, Nat.sub_zero]
      refine sum_eq_zero ?_
      intro b _
      change _ * shortfall D a (d+1) 1 (d+1,c*3^b.val) = 0
      rw [h, mul_zero]
    obtain ⟨b,hb⟩ := hex
    have he := congrArg Int.natAbs (centered_step a d c b h₁ (initial_small a d _ hb))
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow] at he
    have hp : Nat.Coprime (4^(d+1)) (3^b.val) :=
      ((show Nat.Coprime 4 3 by decide).pow_left _).pow_right _
    apply hp.dvd_of_dvd_mul_left
    change 4 * (centered D a (d+1,c*3^b.val)).natAbs =
        3^b.val * (centered D a (d+2,c)).natAbs at he
    rw [← he, pow_succ' 4 d]
    exact Nat.mul_dvd_mul_left 4 (ih _ hb)

private theorem initial_nonzero (r a d : ℕ) (ha : ¬3 ∣ a) :
    centered (3*3^r) a (d+1,1) ≠ 0 := by
  intro hz
  have he := centered_cast (D := 3*3^r) a (d+1,1)
  rw [hz, Int.cast_zero, eq_comm, neg_eq_zero, ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff] at he
  have hdiv := dvd_trans (show 3 ∣ 3*3^r from dvd_mul_right _ _) he
  change 3 ∣ 1 * 2^(2*(d+1-1)) * a at hdiv
  rw [one_mul] at hdiv
  rcases (show Nat.Prime 3 by decide).dvd_mul.mp hdiv with h | h
  · exact (by decide : ¬ 3 ∣ 2) ((show Nat.Prime 3 by decide).dvd_of_dvd_pow h)
  · exact ha h

private theorem length_dominates (r : ℕ) (hr : 18 ≤ r) :
    3 * 3^r ≤ 4^(9*r/10) := by
  rw [← pow_succ' 3 r]
  have he : 4*(r+1) ≤ (9*r/10)*5 := by omega
  have hp : ((3:ℕ)^(r+1))^5 ≤ (4^(9*r/10))^5 := by
    calc
      _ = (3^5)^(r+1) := by rw [← pow_mul, ← pow_mul, Nat.mul_comm (r+1)]
      _ ≤ (4^4)^(r+1) := Nat.pow_le_pow_left (by decide) _
      _ ≤ _ := by
        rw [← pow_mul, ← pow_mul]
        exact Nat.pow_le_pow_right (by decide) he
  by_contra! h
  have hlt : ((4:ℕ)^(9*r/10))^5 < (3^(r+1))^5 := by
    calc
      _ = ((4:ℕ)^(9*r/10))^4 * 4^(9*r/10) := pow_succ _ 4
      _ < ((4:ℕ)^(9*r/10))^4 * 3^(r+1) := Nat.mul_lt_mul_of_pos_left h (by positivity)
      _ ≤ (3^(r+1))^4 * 3^(r+1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h.le _)
      _ = _ := (pow_succ _ 4).symm
  exact (not_lt_of_ge hp) hlt

/-- Uniform deterministic first hit. This proves the quota-one case of
the integer scarcity assertion. Higher quotas require a separate argument. -/
theorem shortCount_one (r a : ℕ) (hr : 18 ≤ r) (ha : ¬3 ∣ a) :
    shortCount r a 1 = 0 := by
  let d := 9*r/10-1
  have hd : 9*r/10 = d+1 := by dsimp [d]; omega
  by_contra hx
  unfold shortCount at hx
  rw [hd] at hx
  have he := zero_run_divides a d 1 hx
  have hn := initial_nonzero r a d ha
  have hp : 0 < (centered (3*3^r) a (d+1,1)).natAbs := by omega
  have hh := Nat.le_of_dvd hp he
  have hs := centered_small a _ (initial_small a d 1 hx)
  have hl := length_dominates r hr
  rw [hd, pow_succ 4 d] at hl
  omega

end CollatzRS20
