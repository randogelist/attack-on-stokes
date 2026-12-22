import URHConditional.Spine.S01.SignStarts.Spine.Baseline
import URHConditional.Spine.S01.SignStarts.Spine.Dilation
import URHConditional.Spine.S01.SignStarts.Spine.Pole
import URHConditional.Spine.S01.SignStarts.Spine.Runs
import URHConditional.Spine.S01.SignStarts.Spine.Rounding
import URHConditional.Spine.S01.SignStarts.Spine.Diagonal

/-! A finite budget on the actual word, valid for any Euler data. -/
set_option autoImplicit false
noncomputable section
namespace URHConditional.S01Core.SignStarts

variable {m : ℕ}

structure Plan where
  order : ℕ → ℕ
  poleK : ℕ
  split : ℝ
  order_le : ∀ r, order r ≤ 10
  poleLo : 2 ≤ poleK
  poleHi : poleK ≤ 10
  split_ge : 1 ≤ split

def charge (c : ℕ → ℝ) (p : Plan) (r : ℕ) : ℝ :=
  c (p.order r) / (Real.sqrt r)^(p.order r + 1)

def penalty (c : ℕ → ℝ) (p : Plan) : ℝ :=
  2 * (p.split - 1) + 2 * c p.poleK / (((p.poleK : ℝ) - 1) * p.split^(p.poleK-1))

def bill (g : ℕ → ℝ) (N : ℕ) (c : ℕ → ℝ) (p : Plan) : ℝ :=
  ∑ r ∈ Finset.Icc 2 N, g r * charge c p r

def Affordable (e : EulerData) (N : ℕ) (c : ℕ → ℝ) (p : Plan) : Prop :=
  bill (fun r => |e.coeff r|) N c p + (e.pole : ℝ) * penalty c p ≤
    611 / 1000 * (e.bias : ℝ)

def Controls (w : Fin m → ℤ) (N : ℕ) (c : ℕ → ℝ) (p : Plan) : Prop :=
  (0 ≤ c p.poleK ∧ moment w p.poleK ≤ (c p.poleK)^2 * mass w) ∧
  ∀ r ∈ Finset.Icc 2 N, 0 ≤ c (p.order r) ∧
    moment w (p.order r) ≤ (c (p.order r))^2 * mass w

def Certified (e : EulerData) (N : ℕ) (w : Fin m → ℤ) : Prop :=
  ∃ (c : ℕ → ℝ) (p : Plan), Controls w N c p ∧ Affordable e N c p

def MomentEstimate (w : Fin m → ℤ) : Prop :=
  ∀ k : ℕ, k ≤ 10 → moment w k ≤ (cost k (starts w))^2 * mass w

def MomentLaw : Prop := ∀ (m : ℕ) (w : Fin m → ℤ), MomentEstimate w

def initial (h k : ℕ) : ℝ := cost k (Finset.range h)
def Uniform (e : EulerData) (N h : ℕ) : Prop := ∃ p, Affordable e N (initial h) p

theorem controls_of_majorant {w : Fin m → ℤ} {N : ℕ} {c : ℕ → ℝ} {p : Plan}
    (he : MomentEstimate w)
    (dom : ∀ k, k ≤ 10 → cost k (starts w) ≤ c k) : Controls w N c p := by
  have aux (k : ℕ) (hk : k ≤ 10) :
      0 ≤ c k ∧ moment w k ≤ (c k)^2 * mass w := by
    have hn := cost_nonneg k (starts w) hk
    have hd := dom k hk
    exact ⟨hn.trans hd, (he k hk).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hd 2) (mass_nonneg w))⟩
  exact ⟨aux _ p.poleHi, fun r _ => aux _ (p.order_le r)⟩

theorem certified_of_runs {e : EulerData} {N h : ℕ} {w : Fin m → ℤ}
    (he : MomentEstimate w) (hs : (starts w).card ≤ h) (hu : Uniform e N h) :
    Certified e N w := by
  obtain ⟨p, hp⟩ := hu
  exact ⟨initial h, p, controls_of_majorant he
    (fun k hk => cost_le_initial (starts w) k h hk hs), hp⟩

theorem ideal_nonneg_of_certified {e : EulerData} {N : ℕ} {w : Fin m → ℤ}
    (h : Certified e N w) : 0 ≤ formR (ideal e N) w := by
  obtain ⟨c, p, hc, hpay⟩ := h
  have hb := mass_nonneg w
  have hp : |formR poleRow w| ≤ penalty c p * mass w :=
    pole_bound w p.poleK p.poleLo (c p.poleK) p.split p.split_ge
      (integrand_bound w p.poleK p.poleLo p.poleHi (c p.poleK) hc.1.1 hb hc.1.2)
  have hs : (∑ r ∈ Finset.Icc 2 N, e.coeff r * formR (powerRow r) w) ≤
      bill (fun r => |e.coeff r|) N c p * mass w := by
    unfold bill
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun r hr => ?_
    have hpow : |formR (powerRow r) w| ≤ charge c p r * mass w :=
      power_bound w (p.order r) r (p.order_le r) (Finset.mem_Icc.mp hr).1
        (c (p.order r)) (hc.2 r hr).1 hb (hc.2 r hr).2
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
  have hh := mul_le_mul_of_nonneg_left (harmonic_lower w)
    (show (0 : ℝ) ≤ e.bias by positivity)
  have hpol := mul_le_mul_of_nonneg_left (abs_le.mp hp).1
    (show (0 : ℝ) ≤ e.pole by positivity)
  unfold Affordable at hpay
  have hcap := mul_le_mul_of_nonneg_right hpay hb
  rw [form_ideal]
  linarith only [hh, hpol, hs, hcap]

theorem block_of_certified {e : EulerData} {N : ℕ} {w : Fin m → ℤ}
    (hN : 2 ≤ N) (hm : m ≤ N) (h : Certified e N w) :
    0 ≤ block e.toCode N (fun i => (w i : ℚ)) :=
  block_of_ideal e w hN hm (fun i => sample_error e N i hN)
    (ideal_nonneg_of_certified h)

end URHConditional.S01Core.SignStarts
end
