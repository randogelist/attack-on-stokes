import AttackOnTPC.RHTPC.ReverseProof.Spine.PoleRates
import AttackOnTPC.RHTPC.ReverseProof.Spine.PoleScale
import AttackOnTPC.RHTPC.ReverseProof.Spine.PoleGeometry
import AttackOnTPC.RHTPC.ReverseProof.Spine.DiskPoles

/-!
# One local analytic identity suffices for the two global Mellin rates

Write b = a + 2, s = a + iτ and J(w) = w(w+1) M(w).
If H(z) = J(s-rz), the normalized row is the coefficient sequence of
H'(z). This choice treats the real and shifted centers by the
same meromorphic identity. No desired growth estimate enters that identity.
-/

set_option autoImplicit false
noncomputable section
open Filter

namespace AttackOnTPC.RHTPC

def poleCenter (t : ℕ) : ℝ := ((t : ℝ)+2)^2

def verticalCenter (t : ℕ) (τ : ℝ) : ℂ :=
  (poleCenter t : ℂ) + (τ : ℂ) * Complex.I

def normalizedRow (t : ℕ) (τ r : ℝ) : ℕ → ℂ :=
  derivativeRow (verticalCenter t τ) r
    (rescaledCoeff (r / mellinScale t) (packetCoeff (mellinScale t) τ))

/-- Intermediate analytic statement derived from the local pole data.
The disk is contained strictly in Re w > 1/2. All poles, including
ones closer than the distinguished zero, are retained. -/
def MellinDiskIdentity : Prop :=
  ∀ (t : ℕ), 0 < t → ∀ (τ r : ℝ), 0 < r → r < poleCenter t - 1/2 →
    HasDiskPoles (normalizedRow t τ r) (verticalCenter t τ) r

theorem mellinRates_of_disk (h : MellinDiskIdentity) : MellinRates := by
  intro hf
  obtain ⟨ρ₀,h₀⟩ := rightZeros_nonempty hf
  obtain ⟨t,ht,hg⟩ := exists_pole_scale h₀.1 (rightZeros_re_le ρ₀ h₀)
  let a := poleCenter t
  let b := mellinScale t
  have ha : 1 < a := by
    unfold a poleCenter
    nlinarith [Nat.cast_nonneg (α := ℝ) t]
  have hb : 0 < b := by unfold b mellinScale; positivity
  have hab : b = a + 2 := rfl
  obtain ⟨ρ,R,hρ,hβ,hr,hR,hR',hz⟩ := exists_pole_geometry
    (Z := rightZeros) ha h₀ h₀.1 rightZeros_re_le rightZeros_im_ne
    (fun q _ => rightZeros_finite a q)
  let r := a - ρ.re
  have hr' : r < a - 1/2 := hR.trans hR'
  have hg' : 5/2 < (t:ℝ)^2 * Real.log (b/r) := by
    have hd : r ≤ a - ρ₀.re := sub_le_sub_left hβ a
    have hdiv := div_le_div_of_nonneg_left hb.le hr hd
    exact hg.trans_le (mul_le_mul_of_nonneg_left
      (Real.log_le_log (div_pos hb (hr.trans_le hd)) hdiv) (sq_nonneg _))
  obtain ⟨L,G,hL,hRL,hLG,hG,hlog⟩ :=
    exists_rate_gap (t := t) (r := r) hr hR hg'
  have he : verticalCenter t 0 = (a:ℂ) := by simp [verticalCenter,a]
  have hreal := h t ht 0 R (hr.trans hR) hR'
  unfold normalizedRow at hreal
  rw [he] at hreal
  have hnorm : R < ‖(a:ℂ)‖ := by
    refine lt_of_lt_of_le ?_ (Complex.re_le_norm _)
    rw [Complex.ofReal_re]
    linarith only [hR']
  have hnorm' : R < ‖(a:ℂ)+1‖ := by
    refine lt_of_lt_of_le ?_ (Complex.re_le_norm _)
    rw [Complex.add_re,Complex.ofReal_re,Complex.one_re]
    linarith only [hR']
  obtain ⟨D,hD,hbound⟩ := real_row_bound (hr.trans hR) hb hnorm hnorm' hRL
    (hreal.regular hz)
  have hshift := (h t ht ρ.im r hr hr').polar hr hρ (shifted_pole_coordinate a ρ)
  have hq1 : r / b < 1 := (div_lt_one hb).mpr (by linarith only [hr',hab])
  have hg0 := zero_lt_one.trans (hL.trans_lt hLG)
  have hqg : r / b * G < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one hb, mul_comm]
    exact (lt_div_iff₀ hr).mp hG
  refine ⟨t,ρ.im,L,G,D,ht,hL,hLG,hD,hlog,hbound,?_⟩
  exact pole_row_growth (s := verticalCenter t ρ.im)
    (u := packetCoeff b ρ.im) hr (div_pos hr hb) hq1 hg0 hqg hshift

theorem deficitTest_of_disk (h : MellinDiskIdentity) : DeficitTest :=
  deficitTest_of_rates (mellinRates_of_disk h)

end AttackOnTPC.RHTPC
