import Ramanujanse.T3Liouville.Spine.Operator
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Order.OrderClosed

/-! A lower estimate from polynomial approximation and the upper estimate
by integrating the directional derivative with both signs. -/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology
namespace T3Liouville

namespace System

variable {X I : Type} (D : System X I)

/-- Approximate one window value at x and its generator on the entire
energy ball. The terminal rate may depend on the chosen time window. -/
def Jet (ν : ℝ) (n : ℕ) (R : ℝ) (x : X) (A : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ p : Poly I, 4 ≤ p.order ∧
    |p.eval (D.read x) - A| ≤ ε ∧
    ∀ y, D.ball0 n R y → ∃ r : ℝ, 0 ≤ r ∧ r ≤ D.rate ν n y ∧
      |D.L n p y - (r - D.rate ν n y)| ≤ ε * D.rate ν n y

theorem le_of_jet {ν R A C : ℝ} {n : ℕ} {x : X}
    (hC : 0 ≤ C) (h : D.BoundAt ν n R x C) (ha : D.Jet ν n R x A) :
    A ≤ C := by
  apply le_of_not_gt
  intro hgt
  let ε := (A - C) / (C + 2)
  have he : 0 < ε := div_pos (sub_pos.mpr hgt) (by linarith)
  have hid : ε * (C + 2) = A - C :=
    div_mul_cancel₀ _ (by linarith : C + 2 ≠ 0)
  obtain ⟨p, hp, hx, hr⟩ := ha ε he
  have hc : D.Controls ν n R p (1 + ε) := by
    intro y hy
    obtain ⟨r, hr0, hru, herr⟩ := hr y hy
    apply abs_le.mpr
    constructor <;> linarith only [hr0, hru, (abs_le.mp herr).1, (abs_le.mp herr).2]
  have hv := D.bound_rescale h hp (by linarith : 0 < 1 + ε) hc
  linarith only [he, hid, (abs_le.mp hx).1, (abs_le.mp hv).2]

end System

/-- Only compact payments up to finite times have to be bounded. -/
theorem signed_endpoint {f g : ℝ → ℝ} {C : ℝ}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hzero : g 0 = 0) (hdecay : Tendsto f atTop (𝓝 0))
    (hcap : ∀ t, 0 ≤ t → g t ≤ C)
    (hd : ∀ t, 0 < t → ∃ r q : ℝ, HasDerivAt f r t ∧ HasDerivAt g q t ∧ r ≤ q) :
    -C ≤ f 0 := by
  have hm : AntitoneOn (fun s => f s - g s) (Ici (0 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (hf.sub hg) ?_ ?_
    · rw [interior_Ici]
      intro t ht
      obtain ⟨r, q, hr, hq, _⟩ := hd t ht
      exact (hr.sub hq).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      obtain ⟨r, q, hr, hq, hle⟩ := hd t ht
      exact (hr.sub hq).deriv.trans_le (sub_nonpos.mpr hle)
  have hlim : (0 : ℝ) ≤ f 0 + C := by
    apply le_of_tendsto hdecay
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hh : f t - g t ≤ f 0 - g 0 := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
    linarith only [hh, hzero, hcap t ht]
  linarith only [hlim]

theorem absolute_endpoint {f g : ℝ → ℝ} {C : ℝ}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hzero : g 0 = 0) (hdecay : Tendsto f atTop (𝓝 0))
    (hcap : ∀ t, 0 ≤ t → g t ≤ C)
    (hd : ∀ t, 0 < t → ∃ r q : ℝ, HasDerivAt f r t ∧ HasDerivAt g q t ∧ |r| ≤ q) :
    |f 0| ≤ C := by
  apply abs_le.mpr
  constructor
  · apply signed_endpoint hf hg hzero hdecay hcap
    intro t ht
    obtain ⟨r, q, hr, hq, hle⟩ := hd t ht
    exact ⟨r, q, hr, hq, (abs_le.mp hle).2⟩
  · have hh : Tendsto (fun s => -f s) atTop (𝓝 0) := by
      simpa only [neg_zero] using hdecay.neg
    have hneg : -C ≤ -f 0 := by
      apply signed_endpoint (f := fun s => -f s) hf.neg hg hzero hh hcap
      intro t ht
      obtain ⟨r, q, hr, hq, hle⟩ := hd t ht
      exact ⟨-r, q, hr.neg, hq, by linarith only [(abs_le.mp hle).1]⟩
    exact neg_le_neg_iff.mp hneg

end T3Liouville
end
