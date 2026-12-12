import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.EMPolynomial

/-!
# A primitive on a single Euler–Maclaurin interval

The shift N stays fixed during differentiation.  Each added summand
cancels the preceding derivative and leaves one term of higher order.
-/

noncomputable section
namespace BKQ

def emPrim (w : ℂ) (N m : ℕ) (x : ℝ) : ℂ :=
  (x : ℂ)^(1 - w) / (w-1) +
    ∑ r ∈ Finset.range m, (emPoly (r+1)).eval ((x : ℂ) - (N : ℂ)) *
      emRising w r * (x : ℂ)^(-w - (r : ℂ))

private theorem emPrim_cpow_deriv (a : ℂ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (y : ℂ)^a) (a * (x : ℂ)^(a - 1)) x := by
  have h : (x : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hx
  exact (Complex.hasStrictDerivAt_cpow_const (c := a) h).hasDerivAt.comp_ofReal

private theorem emPrim_poly_deriv (N m : ℕ) (hm : m < 12) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (emPoly (m+1)).eval ((y : ℂ) - (N : ℂ)))
      ((emPoly m).eval ((x : ℂ) - (N : ℂ))) x := by
  have hlin : HasDerivAt (fun z : ℂ => z - (N : ℂ)) 1 (x : ℂ) :=
    (hasDerivAt_id' (x : ℂ)).sub_const (N : ℂ)
  have hp := ((emPoly (m+1)).hasDerivAt ((x : ℂ) - (N : ℂ))).comp (x : ℂ) hlin
  rw [emPoly_deriv m hm, mul_one] at hp
  exact hp.comp_ofReal

theorem emPrim_deriv (w : ℂ) (hw : w ≠ 1) (N m : ℕ) (hm : m ≤ 12)
    (x : ℝ) (hx : 0 < x) :
    HasDerivAt (emPrim w N m)
      (-((emPoly m).eval ((x : ℂ) - (N : ℂ)) * emRising w m *
        (x : ℂ)^(-w - (m : ℂ)))) x := by
  induction m with
  | zero =>
    have hz : emPrim w N 0 = fun y : ℝ => (y : ℂ)^(1 - w) / (w-1) := by
      funext y
      simp [emPrim]
    rw [hz]
    simp only [emPoly_zero, Polynomial.eval_one, show emRising w 0 = 1 by simp [emRising],
      Nat.cast_zero, sub_zero, one_mul]
    refine ((emPrim_cpow_deriv (1 - w) x hx).div_const (w-1)).congr_deriv ?_
    rw [show (1 - w) - 1 = -w by ring]
    apply (div_eq_iff (sub_ne_zero.mpr hw)).mpr
    ring
  | succ m ih =>
    have hlt : m < 12 := hm
    have hs : emPrim w N (m+1) = fun y : ℝ => emPrim w N m y +
        (emPoly (m+1)).eval ((y : ℂ) - (N : ℂ)) * emRising w m *
          (y : ℂ)^(-w - (m : ℂ)) := by
      funext y
      simp only [emPrim, Finset.sum_range_succ, add_assoc]
    have hr : emRising w (m+1) = emRising w m * (w + (m : ℂ)) := by
      simp only [emRising, Finset.prod_range_succ]
    have hp := (emPrim_poly_deriv N m hlt x).mul_const (emRising w m)
    have ht := hp.mul (emPrim_cpow_deriv (-w - (m : ℂ)) x hx)
    rw [hs]
    refine ((ih hlt.le).add ht).congr_deriv ?_
    rw [hr, Nat.cast_succ, show -w - (m : ℂ) - 1 = -w - ((m : ℂ) + 1) by ring]
    ring

end BKQ
end
