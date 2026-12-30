import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Spine.Mask
import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Spine.Scale

/-!
For the comparison at ranks r and t, reduction from 3^(t-a) to 3^(r-a)
has kernel the shifts by multiples of 3^(r-a), with a = floor(.805r).
Averaging a density on that kernel gives the coarser density with its
own normalizing factor. The surviving conductors are powers of three
strictly above the coarse modulus.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
open Finset CollatzDeltaOne.Positive.Single.Steering
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000

section Levels
variable {m d : ℕ} [NeZero m] [NeZero d]

private def levelMap (hd : d ∣ m) : Fin m →+ Fin d where
  toFun z := ⟨z.val % d, Nat.mod_lt _ (NeZero.pos d)⟩
  map_zero' := by
    apply Fin.ext
    change 0 % d = 0
    exact Nat.zero_mod _
  map_add' x y := by
    apply Fin.ext
    change ((x.val + y.val) % m) % d = (x.val % d + y.val % d) % d
    rw [Nat.mod_mod_of_dvd _ hd, ← Nat.add_mod]

private theorem level_onto (hd : d ∣ m) : Function.Surjective (levelMap hd) := by
  intro x
  refine ⟨⟨x.val,x.isLt.trans_le (Nat.le_of_dvd (NeZero.pos m) hd)⟩,?_⟩
  exact Fin.ext (Nat.mod_eq_of_lt x.isLt)

open scoped Fin.NatCast in
private theorem char_nat (χ : AddChar (Fin m) ℂ) (n : ℕ) :
    χ (n : Fin m) = (χ 1)^n := by
  induction n with
  | zero => rw [Nat.cast_zero, AddChar.map_zero_eq_one, pow_zero]
  | succ n ih => rw [Nat.cast_succ, AddChar.map_add_eq_mul, ih, pow_succ]

theorem character_at (hm : 0 < m) (χ : AddChar (Fin m) ℂ) (n : ℕ) :
    χ ⟨n % m, Nat.mod_lt _ hm⟩ = (χ 1)^n :=
  char_nat χ n

open scoped Fin.NatCast in
private theorem char_period (χ : AddChar (Fin m) ℂ) : (χ 1)^m = 1 := by
  rw [← char_nat, Fin.natCast_self, AddChar.map_zero_eq_one]

open scoped Fin.NatCast in
private theorem passes_level_iff (hd : d ∣ m) (χ : AddChar (Fin m) ℂ) :
    passes (levelMap hd).ker χ ↔ (χ 1)^d ≠ 1 := by
  rw [passes_iff]
  constructor
  · rintro ⟨u,hu⟩ he
    apply hu
    have hu₀ : levelMap hd (u : Fin m) = 0 := u.property
    have hdiv : d ∣ (u : Fin m).val :=
      Nat.dvd_of_mod_eq_zero (congrArg Fin.val hu₀)
    obtain ⟨k,hk⟩ := hdiv
    have hu' : (u : Fin m) = ((d*k : ℕ) : Fin m) := by
      apply Fin.ext
      rw [Fin.val_natCast, ← hk, Nat.mod_eq_of_lt (u : Fin m).isLt]
    rw [hu', char_nat, pow_mul, he, one_pow]
  · intro hn
    have hu : (d : Fin m) ∈ (levelMap hd).ker := by
      change levelMap hd (d : Fin m) = 0
      apply Fin.ext
      change (d % m) % d = 0
      rw [Nat.mod_mod_of_dvd _ hd, Nat.mod_self]
    refine ⟨⟨(d : Fin m),hu⟩,?_⟩
    change χ (d : Fin m) ≠ 1
    rwa [char_nat]

private theorem fiber_sum (f : Fin m →+ Fin d) (p : Fin m → ℝ) (z : Fin m) :
    (∑ u : f.ker, p (z - (u : Fin m))) =
      ∑ y : Fin m, if f y = f z then p y else 0 := by
  let e : f.ker ≃ {y : Fin m // f y = f z} := {
    toFun := fun u => ⟨z - (u : Fin m), by
      rw [map_sub, show f (u : Fin m) = 0 from u.property, sub_zero]⟩
    invFun := fun y => ⟨z - y.val, by
      change f (z - y.val) = 0
      rw [map_sub,y.property,sub_self]⟩
    left_inv := fun u => Subtype.ext (sub_sub_cancel z (u : Fin m))
    right_inv := fun y => Subtype.ext (sub_sub_cancel z y.val)
  }
  rw [← Finset.sum_filter, Finset.sum_subtype (p := fun y => f y = f z)
    (univ.filter fun y => f y = f z) (by simp) p]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

private theorem fiber_card (f : Fin m →+ Fin d) (hs : Function.Surjective f) :
    (Fintype.card f.ker : ℝ) * (d : ℝ) = m := by
  have h (x : Fin d) : (Fintype.card f.ker : ℝ) =
      ∑ y : Fin m, if f y = x then (1:ℝ) else 0 := by
    obtain ⟨z,rfl⟩ := hs x
    rw [← fiber_sum f (fun _ => 1) z]
    simp
  calc
    _ = ∑ _x : Fin d, (Fintype.card f.ker : ℝ) := by simp [mul_comm]
    _ = ∑ x : Fin d, ∑ y : Fin m, if f y = x then (1:ℝ) else 0 :=
      sum_congr rfl fun x _ => h x
    _ = _ := by rw [sum_comm]; simp

theorem fiber_average (f : Fin m →+ Fin d) (hs : Function.Surjective f)
    (p : Fin m → ℝ) (z : Fin m) :
    subgroupMean f.ker (fun y => (m:ℝ) * p y) z =
      (d:ℝ) * ∑ y : Fin m, if f y = f z then p y else 0 := by
  have hcard : (Fintype.card f.ker : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change (Fintype.card f.ker : ℝ)⁻¹ *
    (∑ u : f.ker, (m:ℝ) * p (z - (u : Fin m))) = _
  rw [← mul_sum, fiber_sum, ← mul_assoc, ← fiber_card f hs, inv_mul_cancel_left₀ hcard]

end Levels

private theorem cutDiv {r t : ℕ} (h : r ≤ t) :
    (3:ℕ)^(remaining r r) ∣ 3^(remaining r t) :=
  pow_dvd_pow 3 (Nat.sub_le_sub_right h _)

def cutMap (r t : ℕ) (h : r ≤ t) :
    Fin (3^(remaining r t)) →+ Fin (3^(remaining r r)) :=
  levelMap (cutDiv h)

theorem cutMap_val (r t : ℕ) (h : r ≤ t) (z : Fin (3^(remaining r t))) :
    (cutMap r t h z).val = z.val % (3^(remaining r r)) := rfl

def cutSubgroup (r t : ℕ) (h : r ≤ t) : AddSubgroup (Fin (3^(remaining r t))) :=
  (cutMap r t h).ker

theorem passes_cut_iff (r t : ℕ) (h : r ≤ t)
    (χ : AddChar (Fin (3^(remaining r t))) ℂ) :
    passes (cutSubgroup r t h) χ ↔ (χ 1)^(3^(remaining r r) : ℕ) ≠ 1 :=
  passes_level_iff (cutDiv h) χ

theorem cut_conductor {r t : ℕ} (h : r ≤ t)
    (χ : AddChar (Fin (3^(remaining r t))) ℂ) (hp : passes (cutSubgroup r t h) χ) :
    ∃ j : ℕ, remaining r r < j ∧ j ≤ remaining r t ∧ orderOf (χ 1) = 3^j := by
  obtain ⟨j,hj,he⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp
    (orderOf_dvd_of_pow_eq_one (char_period χ))
  refine ⟨j,?_,hj,he⟩
  by_contra! hle
  apply (passes_cut_iff r t h χ).mp hp
  apply orderOf_dvd_iff_pow_eq_one.mp
  rw [he]
  exact pow_dvd_pow 3 hle

private theorem exp_seven_halves : (65/2:ℝ) ≤ Real.exp (7/2) := by
  have h : (271/100:ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have he : (Real.exp (7/2))^2 = (Real.exp 1)^7 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1 <;> norm_num
  have hs : (65/2:ℝ)^2 ≤ (Real.exp (7/2))^2 := by
    rw [he]
    exact (show (65/2:ℝ)^2 ≤ (271/100:ℝ)^7 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) h 7)
  exact le_of_not_gt fun h' => hs.not_gt (pow_lt_pow_left₀ h' (Real.exp_pos _).le (by decide))

/-- In the retained count range the conductor left after multiplying by
3^b has exponent at least 0.031 r. This converts the NC111 scale into
the reserve used by NC113. It does not assume a bound on a transform. -/
theorem nc111_scale {r t b : ℕ} (hr : Real.exp shifted ≤ (r:ℝ)) (hlt : r ≤ t)
    (htr : 100*t ≤ 101*r) (hb : 5*b ≤ 4*remaining r t)
    (χ : AddChar (Fin (3^(remaining r t))) ℂ) (hp : passes (cutSubgroup r t hlt) χ) :
    ∃ j : ℕ, orderOf (χ 1) = 3^j ∧ b < j ∧
      Real.exp (-((Real.log (j-b : ℕ))^2 - 100)/14) < Real.exp (-Reserve.a (Real.log r)) := by
  obtain ⟨j,hj,_,he⟩ := cut_conductor hlt χ hp
  have hm : 31*r ≤ 1000*(j-b) := by
    unfold remaining at hj hb
    omega
  have hr₀ : 0 < (r:ℝ) := (Real.exp_pos _).trans_le hr
  have hm' : 31*(r:ℝ) ≤ 1000*((j-b : ℕ):ℝ) := by exact_mod_cast hm
  have hu : 0 < ((j-b : ℕ):ℝ) := by linarith only [hm',hr₀]
  have hbj : b < j := by
    have hh : 0 < j-b := by exact_mod_cast hu
    omega
  refine ⟨j,he,hbj,?_⟩
  have hlo : 0 ≤ Real.log r - 7/2 := by
    have hl := (Real.le_log_iff_exp_le hr₀).mpr hr
    unfold shifted at hl
    linarith only [hl,Reserve.x₀_bounds.1]
  have hlog : Real.log r - 7/2 < Real.log (j-b : ℕ) := by
    apply (Real.lt_log_iff_exp_lt hu).mpr
    rw [Real.exp_sub,Real.exp_log hr₀]
    apply (div_lt_iff₀ (Real.exp_pos _)).mpr
    linarith only [hm',hr₀,mul_le_mul_of_nonneg_left exp_seven_halves hu.le]
  apply Real.exp_lt_exp.mpr
  unfold Reserve.a
  linarith only [pow_lt_pow_left₀ hlog hlo (by decide : (2:ℕ) ≠ 0)]

theorem cut_average (r t : ℕ) (h : r ≤ t) (p : Fin (3^(remaining r t)) → ℝ)
    (z : Fin (3^(remaining r t))) :
    subgroupMean (cutSubgroup r t h) (fun y => ((3^(remaining r t) : ℕ) : ℝ) * p y) z =
      ((3^(remaining r r) : ℕ) : ℝ) *
        ∑ y, if cutMap r t h y = cutMap r t h z then p y else 0 :=
  fiber_average (cutMap r t h) (level_onto (cutDiv h)) p z

#print axioms cut_conductor
#print axioms nc111_scale
#print axioms cut_average
end CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
end
