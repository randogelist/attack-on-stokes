import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.DiskBoxOps
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.DiskTerms

/-!
# Integer enclosures for approximated Dirichlet terms

For y = k/d the logarithm series uses the single rational argument
(k − d)/(k + d). The finite sums and powers below use the recursive
operations on boxes. Their coverage accounts for integer rounding.
-/

noncomputable section
namespace BKQ

private def boxByNat (u : DBox) (d : ℕ) : DBox :=
  u.mul (DBox.rat 1 0 (d : ℤ))

private theorem boxByNat_covers {u : DBox} {z : ℂ} (hz : u.Covers z)
    (d : ℕ) (hd : 0 < d) : (boxByNat u d).Covers (z / (d : ℂ)) := by
  have hr := DBox.real_covers 1 (d : ℤ) (by exact_mod_cast hd)
  simpa only [boxByNat, Int.cast_one, Int.cast_natCast, div_eq_mul_inv, one_mul] using
    hz.mul hr

private def boxLogRatio (k d : ℕ) : DBox :=
  DBox.rat ((k : ℤ) - (d : ℤ)) 0 ((k : ℤ) + (d : ℤ))

private theorem boxLogRatio_covers (k d : ℕ) (hd : 0 < d) :
    (boxLogRatio k d).Covers
      (((((k : ℝ) / d - 1) / ((k : ℝ) / d + 1)) : ℝ) : ℂ) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [div_sub_one hd', div_add_one hd', div_div_div_cancel_right₀ hd']
  have hr := DBox.real_covers ((k : ℤ) - (d : ℤ)) ((k : ℤ) + (d : ℤ)) (by omega)
  simpa only [boxLogRatio, Int.cast_sub, Int.cast_add, Int.cast_natCast, Complex.ofReal_div,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_natCast] using hr

private def boxLogBlock (k d : ℕ) : DBox :=
  (DBox.rat 2 0 1).mul (DBox.sum
    (fun i => boxByNat ((boxLogRatio k d).pow (2*i+1)) (2*i+1)) 40)

private theorem boxLogBlock_covers (k d : ℕ) (hd : 0 < d) :
    (boxLogBlock k d).Covers (emLogBlock ((k : ℝ) / d) : ℂ) := by
  have ht : (DBox.rat 2 0 1).Covers 2 := by
    simpa only [Int.cast_ofNat] using DBox.int_covers 2
  have hr := boxLogRatio_covers k d hd
  unfold boxLogBlock emLogBlock
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum]
  refine ht.mul (DBox.sum_covers _ _ 40 ?_)
  intro i _
  have he := boxByNat_covers (hr.pow (2*i+1)) (2*i+1) (by omega)
  simpa only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one,
    Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, Complex.ofReal_natCast] using he

private def boxLogApprox (k : ℕ) : DBox :=
  (boxLogBlock k (2 ^ emLogShift k)).add
    ((DBox.rat (emLogShift k : ℤ) 0 1).mul (boxLogBlock 2 1))

private theorem boxLogApprox_covers (k : ℕ) :
    (boxLogApprox k).Covers (emLogApprox k : ℂ) := by
  unfold boxLogApprox emLogApprox
  rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast]
  refine DBox.Covers.add ?_ (DBox.Covers.mul ?_ ?_)
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      boxLogBlock_covers k (2 ^ emLogShift k) (by positivity)
  · simpa only [Int.cast_natCast] using DBox.int_covers (emLogShift k : ℤ)
  · simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using
      boxLogBlock_covers 2 1 (by decide)

private def boxExpBlock (u : DBox) : DBox :=
  DBox.sum (fun m => boxByNat (u.pow m) m.factorial) 37

private theorem boxExpBlock_covers {u : DBox} {z : ℂ} (hz : u.Covers z) :
    (boxExpBlock u).Covers (emExpBlock z) := by
  unfold boxExpBlock emExpBlock
  refine DBox.sum_covers _ _ 37 ?_
  intro m _
  exact boxByNat_covers (hz.pow m) m.factorial (Nat.factorial_pos m)

/-- Box for the i-th unnormalized derivative with the approximated
logarithm and the scaled exponential polynomial. -/
def boxRaw (a : DBox) (k i : ℕ) : DBox :=
  let l := boxLogApprox k
  let b := boxByNat (a.neg.mul l) 64
  (l.neg.pow i).mul ((boxExpBlock b).pow 64)

theorem boxRaw_covers (u : DBox) (a : ℂ) (ha : u.Covers a) (k i : ℕ)
    (hl : 1 ≤ k) (hu : k ≤ 16) : (boxRaw u k i).Covers (emApproxRaw a k i) := by
  -- The index bounds enter the analytic error estimate separately.
  clear hl hu
  have hlog := boxLogApprox_covers k
  have hb : (boxByNat (u.neg.mul (boxLogApprox k)) 64).Covers
      (-a * (emLogApprox k : ℂ) / 64) := by
    simpa only [Nat.cast_ofNat] using boxByNat_covers (ha.neg.mul hlog) 64 (by decide)
  exact (hlog.neg.pow i).mul ((boxExpBlock_covers hb).pow 64)

end BKQ
end
