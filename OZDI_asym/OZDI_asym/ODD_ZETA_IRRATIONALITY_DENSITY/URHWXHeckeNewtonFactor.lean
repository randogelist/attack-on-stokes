import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeNewton

/-!
# WX-01. The trace sequence of a single prime ideal

One factor 1 - a X^f contributes only at positive multiples of the
residue degree f. Its first contribution is f a, even if a = 0.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX01.Newton

open PowerSeries

def traceSeq (b : ℕ → ℂ) (p m : ℕ) : ℂ := (m : ℂ) * b (p ^ m)

def ray (f : ℕ) (a : ℂ) (m : ℕ) : ℂ :=
  if f ∣ m ∧ 0 < m then (f : ℂ) * a ^ (m / f) else 0

@[simp] theorem ray_zero (f : ℕ) (a : ℂ) : ray f a 0 = 0 := by simp [ray]

theorem ray_before {m f : ℕ} (a : ℂ) (hm : m < f) : ray f a m = 0 := by
  unfold ray
  apply if_neg
  rintro ⟨hd, hp⟩
  exact (not_le_of_gt hm) (Nat.le_of_dvd hp hd)

theorem ray_first {f : ℕ} (a : ℂ) (hf : 0 < f) : ray f a f = (f : ℂ) * a := by
  rw [ray, if_pos ⟨dvd_refl _, hf⟩, Nat.div_self hf, pow_one]

theorem ray_shift {m f : ℕ} (a : ℂ) (hf : 0 < f) (hm : 0 < m) :
    ray f a (m + f) = a * ray f a m := by
  by_cases hd : f ∣ m
  · have hq : (m + f) / f = m / f + 1 := by
      obtain ⟨k, rfl⟩ := hd
      rw [← Nat.mul_succ, Nat.mul_div_cancel_left _ hf, Nat.mul_div_cancel_left _ hf]
    rw [ray, if_pos ⟨Nat.dvd_add_self_right.mpr hd, by omega⟩,
      ray, if_pos ⟨hd, hm⟩, hq, pow_succ]
    ring
  · rw [ray, if_neg (fun h => hd (Nat.dvd_add_self_right.mp h.1)),
      ray, if_neg (fun h => hd h.1), mul_zero]

/-- The factor 1 - a X^f satisfies the formal logarithmic derivative
identity coefficient by coefficient, also when a vanishes. -/
theorem ray_denominator {f : ℕ} (hf : 0 < f) (a : ℂ) :
    Denominator (ray f a) f (1 - C a * X ^ f) where
  zero := ray_zero _ _
  normalized := by
    rw [map_sub, coeff_zero_one, coeff_C_mul_X_pow, if_neg hf.ne, sub_zero]
  finite := by
    intro n hn
    rw [map_sub, coeff_one, coeff_C_mul_X_pow, if_neg (hf.trans hn).ne', if_neg hn.ne',
      sub_zero]
  equation := by
    apply PowerSeries.ext
    intro n
    rw [slope, sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_X_pow_mul',
      coeff_mk, map_sub, coeff_one, coeff_C_mul_X_pow]
    rcases lt_or_ge n f with hlt | hle
    · rw [if_neg (not_le_of_gt hlt), ray_before a hlt, if_neg hlt.ne]
      by_cases hn : n = 0 <;> simp [hn]
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + f := ⟨n - f, (Nat.sub_add_cancel hle).symm⟩
      rw [if_pos hle, Nat.add_sub_cancel, coeff_mk]
      rcases eq_or_ne j 0 with rfl | hj
      · rw [zero_add, ray_first a hf, ray_zero, if_neg hf.ne', if_pos rfl]
        ring
      · rw [ray_shift a hf (Nat.pos_of_ne_zero hj), if_neg (by omega : j + f ≠ 0),
          if_neg (by omega : j + f ≠ f)]
        ring

theorem ray_degree {f : ℕ} (hf : 0 < f) (a : ℂ) : Degree (ray f a) f :=
  ⟨_, ray_denominator hf a⟩

/-- With only a degree bound the last trace cannot be dropped. Both
examples have unit parameters and the same positive residue degree. -/
theorem sharp {d : ℕ} (hd : 0 < d) :
    ∃ t u : ℕ → ℂ, Degree t d ∧ Degree u d ∧
      (∀ m : ℕ, m < d → t m = u m) ∧ t d ≠ u d := by
  refine ⟨ray d 1, ray d (-1), ray_degree hd _, ray_degree hd _, fun m hm => ?_, ?_⟩
  · rw [ray_before _ hm, ray_before _ hm]
  · rw [ray_first _ hd, ray_first _ hd]
    exact fun he => (by norm_num : (1 : ℂ) ≠ -1)
      (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd.ne') he)

#print axioms ray_denominator
#print axioms sharp

end Secondgen.Admission.OddURH.WX01.Newton

end
