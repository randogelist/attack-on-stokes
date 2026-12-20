import AttackOnTPC.RHTPC.ReverseProof.Spine.MellinDisk
import AttackOnTPC.RHTPC.ReverseProof.Spine.LocalPoles
import AttackOnTPC.RHTPC.ReverseProof.Spine.MellinDifference

/-!
# Rescaling one meromorphic derivative

D represents J' on Re w > 1, continued to Re w > 1/2. At a pole take
the value of its regular part. This convention is possible because Lean
uses zero for division by zero. No global branch of J is required.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace AttackOnTPC.RHTPC

/-- A local expansion at unit scale. No assumption on coefficients
far out in the Taylor series is made. -/
def PacketGerms (D : ℂ → ℂ) : Prop :=
  ∀ (t : ℕ), 0 < t → ∀ τ : ℝ, ∀ᶠ z : ℂ in 𝓝 0,
    HasSum (fun n : ℕ => z^n * normalizedRow t τ 1 n)
      (-D (verticalCenter t τ - z))

/-- The polar part of J' is supported precisely at zeros in the open
right half-strip. The residue at a zero is minus its multiplicity. -/
def ZetaPoleData (D : ℂ → ℂ) : Prop :=
  ∃ M : ℂ → ℂ, ∀ w : ℂ, 1/2 < w.re →
    (w ∉ rightZeros → AnalyticAt ℂ D w) ∧
    (w ∈ rightZeros → M w ≠ 0 ∧
      AnalyticAt ℂ (fun u => D u - M w / (u-w)) w)

/-- Intermediate local formulation, derived in LogRemainder. -/
def MellinGermIdentity : Prop :=
  ∃ D : ℂ → ℂ, PacketGerms D ∧ ZetaPoleData D

theorem normalizedRow_scale (t : ℕ) (τ r : ℝ) (n : ℕ) :
    normalizedRow t τ r n = (r:ℂ)^(n+1) * normalizedRow t τ 1 n := by
  cases n with
  | zero =>
    simp only [normalizedRow, derivativeRow, rescaledCoeff, Complex.ofReal_div,
      Complex.ofReal_one, pow_zero, pow_one]
    ring
  | succ k =>
    simp only [normalizedRow, derivativeRow, poleRow, linStep, rescaledCoeff,
      Complex.ofReal_div, Complex.ofReal_one, div_pow, one_pow, Nat.succ_eq_add_one,
      pow_succ]
    ring

private theorem scaled_germ {D : ℂ → ℂ} (h : PacketGerms D)
    {t : ℕ} (ht : 0 < t) (τ r : ℝ) :
    ∀ᶠ z : ℂ in 𝓝 0, HasSum (fun n : ℕ => z ^ n * normalizedRow t τ r n)
      (-(r:ℂ) * D (verticalCenter t τ - (r:ℂ)*z)) := by
  have htend : Tendsto (fun z : ℂ => (r:ℂ)*z) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using
      (show Continuous (fun z : ℂ => (r:ℂ)*z) by fun_prop).tendsto 0
  filter_upwards [htend.eventually (h t ht τ)] with z hz
  have hs := hz.mul_left (r:ℂ)
  rw [mul_neg, ← neg_mul] at hs
  refine hs.congr_fun ?_
  intro n
  rw [normalizedRow_scale t τ r n, pow_succ (r:ℂ), mul_pow]
  ring

private theorem principal_change {z r : ℂ} (hz : z ≠ 0) (hr : r ≠ 0)
    (s m w : ℂ) :
    -r * (m / ((s - r*w) - (s - r*z))) = (-m * z⁻¹) / (1 - z⁻¹*w) := by
  by_cases hw : w = z
  · simp [hw,hz]
  have h1 : (s - r*w) - (s - r*z) ≠ 0 := by
    rw [show (s - r*w) - (s - r*z) = r*(z-w) by ring]
    exact mul_ne_zero hr (sub_ne_zero.mpr (Ne.symm hw))
  have h2 : 1 - z⁻¹*w ≠ 0 := by
    rw [show 1 - z⁻¹*w = z⁻¹*(z-w) by rw [mul_sub, inv_mul_cancel₀ hz]]
    exact mul_ne_zero (inv_ne_zero hz) (sub_ne_zero.mpr (Ne.symm hw))
  apply (eq_div_iff h2).mpr
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_eq_iff h1]
  field_simp
  <;> ring

theorem disk_of_germ (h : MellinGermIdentity) : MellinDiskIdentity := by
  obtain ⟨D,hg,M,hD⟩ := h
  intro t ht τ r hr hr'
  let s := verticalCenter t τ
  let φ : ℂ → ℂ := fun z => s - (r:ℂ)*z
  have hs : s.re = poleCenter t := by simp [s,verticalCenter]
  have hs' : 1 < s.re := by
    rw [hs]
    unfold poleCenter
    nlinarith [Nat.cast_nonneg (α := ℝ) t]
  have hφ (z : ℂ) : AnalyticAt ℂ φ z := by unfold φ; fun_prop
  have ha (z : ℂ) : AnalyticAt ℂ (fun _ : ℂ => -(r:ℂ)) z := analyticAt_const
  have hloc : LocalPoles (normalizedRow t τ r) s r := by
    refine ⟨fun z => -(r:ℂ) * D (φ z), fun p => -M (φ p⁻¹) * p,
      scaled_germ hg ht τ r, ?_⟩
    intro z hz
    obtain ⟨hreg,hpole⟩ := hD (φ z) hz
    constructor
    · intro hnot
      exact (ha z).mul ((hreg hnot).comp (hφ z))
    · intro hzero
      have hz0 : z ≠ 0 := by
        intro he
        have hle := rightZeros_re_le _ hzero
        rw [he,mul_zero,sub_zero] at hle
        exact hs'.not_ge hle
      obtain ⟨hm,hlocal⟩ := hpole hzero
      rw [inv_inv]
      refine ⟨mul_ne_zero (neg_ne_zero.mpr hm) (inv_ne_zero hz0), ?_⟩
      have heq : (fun w : ℂ => -(r:ℂ) * D (φ w) -
          (-M (φ z) * z⁻¹) / (1 - z⁻¹*w)) =
          (fun w : ℂ => -(r:ℂ) * (D (φ w) - M (φ z) / (φ w - φ z))) := by
        funext w
        rw [mul_sub, ← principal_change hz0 (Complex.ofReal_ne_zero.mpr hr.ne') s]
      rw [heq]
      exact (ha z).mul (hlocal.comp (hφ z))
  exact hloc.disk hs' hr (by rw [hs]; exact hr')

theorem mellinRates_of_germ (h : MellinGermIdentity) : MellinRates :=
  mellinRates_of_disk (disk_of_germ h)

end AttackOnTPC.RHTPC
