import AngularMaster.QQRHGeometry

set_option autoImplicit false
noncomputable section
namespace RHMaster

def AllSlopeQQRH : Prop :=
  ∀ m : ℝ, 0 < m → AngularMaster.QQRH m

def CofinalSlopeQQRH : Prop :=
  ∀ M : ℝ, 0 < M → ∃ m : ℝ, M ≤ m ∧ AngularMaster.QQRH m

theorem qqrh_mono {m n : ℝ} (hmn : m ≤ n)
    (hn : AngularMaster.QQRH n) : AngularMaster.QQRH m := by
  intro s hs0 hs1 hwedge
  exact hn s hs0 hs1
    (lt_of_lt_of_le hwedge (mul_le_mul_of_nonneg_right hmn (abs_nonneg _)))

theorem allSlopeQQRH_of_cofinal (h : CofinalSlopeQQRH) : AllSlopeQQRH := by
  intro M hM
  obtain ⟨m, hMm, hm⟩ := h M hM
  exact qqrh_mono hMm hm

theorem cofinalSlopeQQRH_of_all (h : AllSlopeQQRH) : CofinalSlopeQQRH := by
  intro M hM
  exact ⟨M, le_rfl, h M hM⟩

theorem rh_of_allSlopeQQRH (h : AllSlopeQQRH) : _root_.RiemannHypothesis := by
  apply AngularMaster.native_RH_iff_xi_zeros_critical.mpr
  intro s hs
  by_contra hline
  have hstrip := AngularMaster.xi_zero_mem_critical_strip hs
  have hz := AngularMaster.nontrivialZero_of_xi_zero hs
  have hd : 0 < |s.re - 1 / 2| := abs_pos.mpr (sub_ne_zero.mpr hline)
  let m : ℝ := (|s.im| + 1) / |s.re - 1 / 2|
  have hm : 0 < m := div_pos (by linarith [abs_nonneg s.im]) hd
  have hwedge : |s.im| < m * |s.re - 1 / 2| := by
    dsimp [m]
    rw [div_mul_cancel₀ _ (ne_of_gt hd)]
    linarith
  exact h m hm s hstrip.1 hstrip.2 hwedge hz.1

theorem allSlopeQQRH_of_xiZerosCritical (h : AngularMaster.XiZerosCritical) : AllSlopeQQRH := by
  intro m _hm s hs0 hs1 hwedge hzeta
  have hxi := AWPIRH.xi_zero_of_nontrivialZero
    (AngularMaster.nontrivialZero_of_strip_zero hs0 hs1 hzeta)
  rw [h s hxi, sub_self, abs_zero, mul_zero] at hwedge
  exact (not_lt_of_ge (abs_nonneg s.im)) hwedge

theorem allSlopeQQRH_of_rh (hRH : _root_.RiemannHypothesis) : AllSlopeQQRH :=
  allSlopeQQRH_of_xiZerosCritical (AngularMaster.native_RH_iff_xi_zeros_critical.mp hRH)

theorem rh_iff_allSlopeQQRH : _root_.RiemannHypothesis ↔ AllSlopeQQRH :=
  ⟨allSlopeQQRH_of_rh, rh_of_allSlopeQQRH⟩

theorem rh_iff_cofinalSlopeQQRH : _root_.RiemannHypothesis ↔ CofinalSlopeQQRH :=
  ⟨fun h => cofinalSlopeQQRH_of_all (allSlopeQQRH_of_rh h),
    fun h => rh_of_allSlopeQQRH (allSlopeQQRH_of_cofinal h)⟩

end RHMaster
