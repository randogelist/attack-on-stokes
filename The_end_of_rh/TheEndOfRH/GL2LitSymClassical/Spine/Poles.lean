import TheEndOfRH.GL2LitSymClassical.Spine.Anchor

/-! A simple pole + an actual logarithmic Euler expansion give the
two native Abel means. Adapted from GL2_RankinSelbergInputs revision 2. -/

set_option autoImplicit false
noncomputable section

namespace R07GL2.LitSym

open Filter GrandRHGL12.Arithmetic GL2Mismatch
open scoped Topology NumberField Classical

universe u
variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type*}

def logScale (s : ℝ) : ℝ := Real.log (1 / (s - 1))

theorem logScale_tendsto : Tendsto logScale (𝓝[>] (1 : ℝ)) atTop := by
  have h₁ : Tendsto (fun s : ℝ => s) (𝓝[>] (1 : ℝ)) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h₂ : Tendsto (fun s : ℝ => s - 1) (𝓝[>] (1 : ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [sub_self] using (h₁.sub (tendsto_const_nhds (x := (1 : ℝ))))
    · have he : ∀ᶠ s in 𝓝[>] (1 : ℝ), 1 < s := self_mem_nhdsWithin
      filter_upwards [he] with s hs
      exact sub_pos.mpr hs
  change Tendsto (fun s : ℝ => Real.log (1 / (s - 1))) (𝓝[>] (1 : ℝ)) atTop
  simpa only [Function.comp_def, one_div] using
    Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h₂)

/-- Divide the raw Euler logarithm by its exact native normalization.
The remainder can have any finite real limit. -/
theorem abel_of_log_germ (N r : ι → ℕ) (f : ι → ℝ) (d c : ℝ) (R : ℝ → ℝ)
    (hs : ∀ᶠ s in 𝓝[>] (1 : ℝ),
      HasSum (fun i => 1 / ((r i : ℝ) * (N i : ℝ) ^ s) * f i)
        (d * logScale s + R s))
    (hr : Tendsto R (𝓝[>] (1 : ℝ)) (𝓝 c)) :
    Mean (𝓝[>] (1 : ℝ)) (abel N r) f d := by
  refine ⟨fun s => d + R s / logScale s, ?_, ?_⟩
  · filter_upwards [hs, logScale_tendsto.eventually_gt_atTop 0] with s hh hp
    have ha := hh.mul_right (logScale s)⁻¹
    have hval : (d * logScale s + R s) * (logScale s)⁻¹ =
        d + R s / logScale s := by
      rw [add_mul, mul_assoc, mul_inv_cancel₀ hp.ne', mul_one, div_eq_mul_inv]
    rw [hval] at ha
    refine ha.congr_fun ?_
    intro i
    unfold abel logScale
    simp only [div_eq_mul_inv, mul_inv]
    ring
  · simpa only [add_zero] using
      (tendsto_const_nhds (x := d)).add (hr.div_atTop logScale_tendsto)

/-- The incomplete Dedekind zeta function or the incomplete GL₂ self-pair.
This definition uses the unnormalized function and residue at one. -/
def EulerPole (S : Finset (PrimePlace K)) (f : Row S → ℝ) : Prop :=
  ∃ (L : ℝ → ℝ) (c : ℝ), 0 < c ∧
    Tendsto (fun s => (s-1) * L s) (𝓝[>] (1 : ℝ)) (𝓝 c) ∧
    ∀ᶠ s in 𝓝[>] (1 : ℝ), HasSum (fun i : Row S =>
      1 / ((power S i : ℝ) * (GL2Mismatch.size S i : ℝ)^s) * f i) (Real.log (L s))

theorem EulerPole.mean {S : Finset (PrimePlace K)} {f : Row S → ℝ}
    (h : EulerPole S f) :
    Mean (𝓝[>] (1 : ℝ)) (dirichletWeights S) f 1 := by
  obtain ⟨L, c, hc, hr, hsum⟩ := h
  have ht : Tendsto (fun s => Real.log ((s-1) * L s)) (𝓝[>] (1 : ℝ)) (𝓝 (Real.log c)) :=
    hr.log hc.ne'
  refine abel_of_log_germ (GL2Mismatch.size S) (power S) f 1 (Real.log c)
    (fun s => Real.log ((s-1) * L s)) ?_ ht
  have hpos : ∀ᶠ s in 𝓝[>] (1 : ℝ), 1 < s := self_mem_nhdsWithin
  filter_upwards [hpos, hsum, hr.eventually (lt_mem_nhds hc)] with s hs he hp
  have hd : 0 < s - 1 := sub_pos.mpr hs
  have hl : L s ≠ 0 := by
    intro hz
    change 0 < (s-1)*L s at hp
    rw [hz, mul_zero] at hp
    exact (lt_irrefl _ hp)
  have heq : 1 * logScale s + Real.log ((s-1)*L s) = Real.log (L s) := by
    rw [one_mul, logScale, one_div, Real.log_inv, Real.log_mul hd.ne' hl]
    ring
  rw [heq]
  exact he

def TwoEulerPoles (K : Type u) [Field K] [NumberField K] : Prop :=
  ∀ (π : CuspTwo K) (S : Finset (PrimePlace K)), (representative π).bad ⊆ S →
    EulerPole S (fun _ => 1) ∧ EulerPole S (traceRow π S)

theorem TwoEulerPoles.means (h : TwoEulerPoles K) : AbelSelfPair K := by
  intro π S hs
  exact ⟨(h π S hs).1.mean, (h π S hs).2.mean⟩

end R07GL2.LitSym
end
