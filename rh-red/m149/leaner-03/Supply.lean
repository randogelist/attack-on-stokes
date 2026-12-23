import KernelBound
import KernelMoment
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section
namespace M149.Anchored
open MeasureTheory Real GPArithmetic.M40.RR Set DirichletCharacter
open scoped Classical

open M149Samples
variable {q : ℕ} [NeZero q]

def elementary (a : ℝ) (y : ℝ) :=
  y^2/2 + y*log y + (a-7/2)*(y-1) - 1/2

theorem elementary_test (a : ℝ) (n : ℕ) :
    let s := sN n
    test (row (elementary a)) n ((poles s + a - 3/2)/(s*(s+1))) := by
  intro s
  have h1 := test.pow n 1
  have h2 := test.pow n 2
  have h3 := test.pow n 3
  apply ((((h1.scale (1/2)).sub (test.log n)).add ((h2.sub h3).scale (a-7/2))).sub
    (h3.scale (1/2))).change
  · intro x _
    simp only [row,elementary,Real.log_inv]
    rcases eq_or_ne x 0 with rfl|hx
    · norm_num
    field_simp
    ring
  · have hs : 1 < s := by unfold s sN; linarith [Nat.cast_nonneg (α := ℝ) n]
    norm_num only [Nat.cast_ofNat,Nat.cast_one]
    rw [show (n:ℝ)+1+1 = s-1 by unfold s sN; ring,
        show (n:ℝ)+2+1 = s by unfold s sN; ring]
    have hm : 0 < s-1 := by linarith
    have hp : 0 < s := by linarith
    change 1/2 * (1/(s-1)) - -1/s^2 + (a-7/2)*(1/s - 1/(s+1)) - 1/2 * (1/(s+1)) = _
    unfold poles
    field_simp
    ring

def profile (q : ℕ) [NeZero q] :=
  arithmetic q (2*arch q 2) (level q 1) (level q 2) (D (evens q) (odds q))

def reading (q : ℕ) [NeZero q] (s : ℝ) :=
  level q s/(s*(s+1)) + level q 1/s - level q 2/(s+1)

theorem arithmetic_test (h : DirichletLZerosOnLine) (q : ℕ) [NeZero q] (k : ℕ) :
    test (row (profile q)) (2*k+1) (reading q (sN (2*k+1))) := by
  let n := 2*k+1
  let s := sN n
  have hs : 1 < s := by unfold s sN; linarith [Nat.cast_nonneg (α := ℝ) n]
  have ha := elementary_test (arch q 2) n
  have hb : test (row (D (evens q) (odds q))) n
      ((arch q s - poles s - (arch q 2 - 3/2))/(s*(s+1))) := D_test q k
  have hc := (test.pow n 2).scale (level q 1)
  have hd := (test.pow n 3).scale (level q 2)
  apply ((((ha.add hb).add hc).sub hd).sub (prime_test q n)).change
  · intro x hx
    simp only [row,profile,arithmetic,correction,elementary]
    rcases eq_or_ne x 0 with rfl|hx'
    · norm_num
    field_simp
    ring
  · change _ = reading q s
    unfold reading
    rw [level_arch h q hs]
    norm_num only [Nat.cast_ofNat]
    rw [show (n:ℝ)+2+1 = sN n by unfold sN; ring]
    unfold s sN
    ring

theorem supply_of_grh (h : DirichletLZerosOnLine) : Supply := by
  intro q hq
  letI : NeZero q := ⟨by omega⟩
  have hd := anchor_bounds h hq
  have ha (k : ℕ) : test (compact (profile q)) k (2*reading q (sN (2*k+1))) :=
    (arithmetic_test h q k).sqrt
  have hb (k : ℕ) : test (compact (Z q)) k (2*reading q (sN (2*k+1))) :=
    (spectral_test h q (2*k+1)).sqrt
  refine ⟨⟨2*arch q 2, level q 1, level q 2, D (evens q) (odds q), Z q, hd.1,
     hd.2, first_bound h q, ?_, Z_bound h q, (ha 0).1, (hb 0).1,
     fun n => (ha n).2.trans (hb n).2.symm⟩⟩
  intro y hy
  have ht := D_bound (evens_nonneg q) (odds_nonneg q) hy
  rwa [show evens q + odds q = (q.totient : ℝ) by unfold evens; ring] at ht

theorem grid_of_grh (h : DirichletLZerosOnLine) : GridFormula :=
  grid (supply_of_grh h)

#print axioms arithmetic_test
#print axioms supply_of_grh
#print axioms grid_of_grh
end M149.Anchored
end
