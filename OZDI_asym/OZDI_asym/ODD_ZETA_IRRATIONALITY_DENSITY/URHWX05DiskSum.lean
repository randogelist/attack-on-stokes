import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Factor

/-!
# WX-05. The finite sum and its reflected remainder

On the disk centered at 1/2 the reflected marks form a permutation
preserving their actual orders. The two exterior evaluation points
therefore see opposite real parts of the residual logarithmic derivative.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter TheEndOfRH
open scoped Topology ComplexConjugate

variable {H : StripLFamily} {m : H.Object}

def poleTerm (s : Mark H m) (z : ℂ) : ℂ :=
  (multiplicity H m s : ℂ) * (z - s.val)⁻¹

theorem poleTerm_re (s : Mark H m) (j : ℕ) :
    (poleTerm s (shift (oddAnchor j : ℂ))).re = fullTerm H m j s := by
  simp only [poleTerm, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
    sub_zero, Complex.inv_re, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    fullTerm, point, shift, Complex.ofReal_re, Complex.ofReal_im]
  ring_nf

theorem rootProduct_logDeriv {S : Finset (Mark H m)} {z : ℂ}
    (h : ∀ s ∈ S, z ≠ s.val) :
    logDeriv (rootProduct S) z = ∑ s ∈ S, poleTerm s z := by
  let f (s : Mark H m) (w : ℂ) := (w - s.val)^multiplicity H m s
  have hn : ∀ s ∈ S, f s z ≠ 0 :=
    fun s hs => pow_ne_zero _ (sub_ne_zero.mpr (h s hs))
  have hd : ∀ s ∈ S, DifferentiableAt ℂ (f s) z := by
    intro s _
    unfold f
    fun_prop
  refine (logDeriv_prod hn hd).trans (Finset.sum_congr rfl ?_)
  intro s _
  have hx : DifferentiableAt ℂ (fun w : ℂ => w - s.val) z := by fun_prop
  unfold f
  rw [logDeriv_fun_pow hx, poleTerm, logDeriv_apply, deriv_sub_const, deriv_id'', one_div]

namespace Completion

variable (C : Completion H m)

theorem partner_order (s : Mark H m) :
    multiplicity H m (C.partner s) = multiplicity H m s := by
  obtain ⟨g, hg, hn, he⟩ := extract_one C.diff (C.order_eq s)
  let n := multiplicity H m s
  let u := fun z => C.ω * (-1 : ℂ)^n * reflectedValue g z
  have hu : Differentiable ℂ u := (reflected_diff hg).const_mul _
  have hne : u (mirror s.val) ≠ 0 := by
    unfold u reflectedValue
    rw [mirror_twice]
    exact mul_ne_zero (mul_ne_zero C.nonzero (pow_ne_zero _ (by norm_num))) (by simpa using hn)
  have ho : analyticOrderAt C.J (mirror s.val) = (n : ℕ∞) := by
    refine (C.diff.analyticAt _).analyticOrderAt_eq_natCast.mpr
      ⟨u, hu.analyticAt _, hne, Eventually.of_forall fun z => ?_⟩
    have hm := mirror_sub z (mirror s.val)
    rw [mirror_twice] at hm
    have hj : C.J z = C.ω * conj (C.J (mirror z)) := congrFun C.equation_global z
    rw [hj, he (mirror z), hm, map_mul, map_pow, map_neg, Complex.conj_conj, smul_eq_mul]
    change C.ω * ((-(z - mirror s.val))^n * reflectedValue g z) = _
    rw [neg_eq_neg_one_mul, mul_pow]
    unfold u
    ring
  apply Nat.cast_injective (R := ℕ∞)
  rw [← C.order_eq (C.partner s)]
  exact ho

theorem partner_term (s : Mark H m) (z : ℂ) :
    poleTerm (C.partner s) (mirror z) = -conj (poleTerm s z) := by
  rw [poleTerm, C.partner_order, poleTerm]
  change (multiplicity H m s : ℂ) * (mirror z - mirror s.val)⁻¹ = _
  rw [mirror_sub, inv_neg, mul_neg, map_mul, map_natCast, map_inv₀]

def remainder (R : ℝ) (z : ℂ) : ℂ :=
  logDeriv C.J z - ∑ s ∈ C.disk R, poleTerm s z

theorem remainder_mirror (R : ℝ) (z : ℂ) :
    C.remainder R (mirror z) = -conj (C.remainder R z) := by
  have hm : ∀ s ∈ C.disk R, C.partner s ∈ C.disk R :=
    fun s => (C.partner_mem R s).mpr
  have hp : (∑ s ∈ C.disk R, -conj (poleTerm s z)) =
      ∑ s ∈ C.disk R, poleTerm s (mirror z) :=
    Finset.sum_nbij' C.partner C.partner hm hm
      (fun s _ => C.partner_twice s) (fun s _ => C.partner_twice s)
      (fun s _ => (C.partner_term s z).symm)
  rw [remainder, C.logDeriv_mirror, ← hp, Finset.sum_neg_distrib,
    remainder, map_sub, map_sum]
  ring

theorem remainder_anchor (R : ℝ) (j : ℕ) :
    (C.remainder R (shift (oddAnchor j : ℂ))).re =
      C.full j - ∑ s ∈ C.disk R, fullTerm H m j s := by
  simp only [remainder, Complex.sub_re, Complex.re_sum, poleTerm_re, full, logDeriv_apply]

theorem remainder_eq {R : ℝ} {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (he : ∀ w, C.J w = rootProduct (C.disk R) w * g w)
    {z : ℂ} (hz : C.J z ≠ 0) : C.remainder R z = logDeriv g z := by
  have h : ∀ s ∈ C.disk R, z ≠ s.val := by
    intro s _ heq
    exact hz (heq.symm ▸ (C.zero_iff s.val).mpr s.property)
  have hn : g z ≠ 0 := by
    intro hh
    exact hz (by rw [he z, hh, mul_zero])
  have hj : C.J = fun w => rootProduct (C.disk R) w * g w := funext he
  rw [remainder, hj, logDeriv_mul z (rootProduct_ne h) hn (rootProduct_diff _ z) (hg z),
    rootProduct_logDeriv h, add_sub_cancel_left]

end Completion

end Secondgen.Admission.OddURH.WX05

end
