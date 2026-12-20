import AttackOnTPC.RHTPC.Spine.EulerCompare
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-!
# The inverse zeta product at the right of one

The finite product is real. Embed it into the complex Euler product,
invert there using nonvanishing, and take real parts. At the pole,
invert the entire residue expression before taking its real part.
-/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

namespace AttackOnTPC.RHTPC

private theorem euler_primesBelow (K : ℕ) :
    Nat.primesBelow (K + 1) = (Finset.Icc 2 K).filter Nat.Prime := by
  ext p
  simp only [Nat.primesBelow, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨hp, hprime⟩
    exact ⟨⟨hprime.two_le, by omega⟩, hprime⟩
  · rintro ⟨⟨_, hp⟩, hprime⟩
    exact ⟨by omega, hprime⟩

private theorem zetaInvProd_complex (K : ℕ) (s : ℝ) :
    (zetaInvProd K s : ℂ) =
      (∏ p ∈ Nat.primesBelow (K + 1), (1 - (p : ℂ) ^ (-((1 + s : ℝ) : ℂ)))⁻¹)⁻¹ := by
  rw [zetaInvProd, Complex.ofReal_prod, euler_primesBelow, Finset.prod_inv_distrib, inv_inv]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_cpow (Nat.cast_nonneg p),
    Complex.ofReal_neg, Complex.ofReal_natCast]

private theorem zetaInvProd_at_pos (s : ℝ) (hs : 0 < s) :
    Tendsto (fun K => zetaInvProd K s) atTop
      (𝓝 ((riemannZeta ((1 + s : ℝ) : ℂ))⁻¹).re) := by
  have harg : 1 < ((1 + s : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    linarith only [hs]
  have hshift : Tendsto (fun K : ℕ => K + 1) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop n] with K hK
    omega
  have hp := ((riemannZeta_eulerProduct harg).comp hshift).inv₀
    (riemannZeta_ne_zero_of_one_lt_re harg)
  refine ((Complex.continuous_re.tendsto _).comp hp).congr fun K => ?_
  change ((∏ p ∈ Nat.primesBelow (K + 1),
    (1 - (p : ℂ) ^ (-((1 + s : ℝ) : ℂ)))⁻¹)⁻¹).re = zetaInvProd K s
  rw [← zetaInvProd_complex, Complex.ofReal_re]

private theorem zeta_right_shift :
    Tendsto (fun s : ℝ => ((1 + s : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] (1 : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Continuous (fun s : ℝ => ((1 + s : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.add continuous_id)
    have ht : Tendsto (fun s : ℝ => ((1 + s : ℝ) : ℂ)) (𝓝[>] 0)
        (𝓝 ((1 + 0 : ℝ) : ℂ)) := (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [add_zero, Complex.ofReal_one] using ht
  · filter_upwards [self_mem_nhdsWithin] with s hs
    change 0 < s at hs
    change ((1 + s : ℝ) : ℂ) ≠ 1
    intro he
    have hre := congrArg Complex.re he
    rw [Complex.ofReal_re, Complex.one_re] at hre
    linarith only [hs, hre]

/-- The pointwise limit is the real part of the reciprocal of ζ(1+s).
Its right-hand first-order coefficient at zero is exactly one. -/
theorem zetaInvProd_limit : ∃ Z : ℝ → ℝ,
    (∀ s : ℝ, 0 < s → Tendsto (fun K => zetaInvProd K s) atTop (𝓝 (Z s))) ∧
    Tendsto (fun s => Z s / s) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  refine ⟨fun s => ((riemannZeta ((1 + s : ℝ) : ℂ))⁻¹).re, zetaInvProd_at_pos, ?_⟩
  have hr := (riemannZeta_residue_one.comp zeta_right_shift).inv₀ (one_ne_zero : (1 : ℂ) ≠ 0)
  rw [inv_one] at hr
  have ht := (Complex.continuous_re.tendsto _).comp hr
  rw [Complex.one_re] at ht
  refine ht.congr fun s => ?_
  change (((((1 + s : ℝ) : ℂ) - 1) * riemannZeta ((1 + s : ℝ) : ℂ))⁻¹).re =
    ((riemannZeta ((1 + s : ℝ) : ℂ))⁻¹).re / s
  have hsub : ((1 + s : ℝ) : ℂ) - 1 = (s : ℂ) := by
    rw [Complex.ofReal_add, Complex.ofReal_one]
    ring
  rw [hsub, mul_inv_rev, ← div_eq_mul_inv, Complex.div_ofReal_re]

end AttackOnTPC.RHTPC
