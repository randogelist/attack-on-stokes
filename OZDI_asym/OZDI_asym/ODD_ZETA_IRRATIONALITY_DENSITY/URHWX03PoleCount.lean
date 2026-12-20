import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03SplitModel

/-!
# WX-03. The total pole order of a successful list

A finite nonzero leading limit on the real ray suffices. For inputs
of orders zero or one the sum counts occurrences, including repeats.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03

open NumberField TheEndOfRH Filter
open scoped Topology

def LeadingOrder (V : ℂ → ℂ) (n : ℕ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun r : ℝ => ((r : ℂ) - 1) ^ n * V r)
    (𝓝[>] (1 : ℝ)) (𝓝 c)

namespace LeadingOrder

variable {V : ℂ → ℂ} {m n : ℕ}

private theorem not_lt (hm : LeadingOrder V m) (hn : LeadingOrder V n) : ¬ m < n := by
  intro h
  obtain ⟨c, _, hc⟩ := hm
  obtain ⟨d, hd, he⟩ := hn
  have hr : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  have hz : Tendsto (fun r : ℝ => ((r : ℂ) - 1) ^ (n - m))
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    simpa only [sub_self, zero_pow (Nat.sub_pos_of_lt h).ne'] using
      (hr.sub_const 1).pow (n - m)
  apply hd
  have h0 := hz.mul hc
  rw [zero_mul] at h0
  refine tendsto_nhds_unique he (h0.congr' (Eventually.of_forall fun r => ?_))
  change ((r : ℂ) - 1) ^ (n - m) * (((r : ℂ) - 1) ^ m * V r) = ((r : ℂ) - 1) ^ n * V r
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h.le]

theorem unique (hm : LeadingOrder V m) (hn : LeadingOrder V n) : m = n :=
  le_antisymm (le_of_not_gt (hn.not_lt hm)) (le_of_not_gt (hm.not_lt hn))

theorem product {k : ℕ} (a : Fin k → ℂ → ℂ) (d : Fin k → ℕ)
    (h : ∀ i, LeadingOrder (a i) (d i)) :
    LeadingOrder (fun s => ∏ i, a i s) (∑ i, d i) := by
  choose c hc ht using h
  refine ⟨∏ i, c i, Finset.prod_ne_zero_iff.mpr (fun i _ => hc i), ?_⟩
  have hp := tendsto_finsetProd (a := c)
    (f := fun i (r : ℝ) => ((r : ℂ) - 1) ^ d i * a i r) Finset.univ (fun i _ => ht i)
  simpa only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] using hp

theorem field (K : Type) [Field K] [NumberField K]
    (h : ∀ s : ℂ, 1 < s.re → V s = dedekindZeta K s) : LeadingOrder V 1 := by
  refine ⟨dedekindZeta_residue K, Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K), ?_⟩
  have hz : Tendsto (fun r : ℝ => ((r : ℂ) - 1) * dedekindZeta K r)
      (𝓝[>] (1 : ℝ)) (𝓝 (dedekindZeta_residue K : ℂ)) := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_one] using
      tendsto_sub_one_mul_dedekindZeta_nhdsGT K
  refine hz.congr' (eventually_nhdsWithin_of_forall fun r hr => ?_)
  change ((r : ℂ) - 1) * dedekindZeta K r = ((r : ℂ) - 1) ^ 1 * V r
  rw [pow_one, h r (show 1 < r from hr)]

end LeadingOrder

theorem EulerModel.pole_sum {H : StripLFamily} (M : EulerModel H) {k : ℕ}
    (f : Fin k → H.Object) (d : H.Object → ℕ)
    (hd : ∀ L, LeadingOrder (M.row L).value (d L))
    {B : Type} [Field B] [NumberField B] (h : M.Hits B f) :
    (∑ i, d (f i)) = 1 := by
  obtain ⟨F, he⟩ := h
  have ht := LeadingOrder.product (fun i => (M.row (f i)).value) (fun i => d (f i))
    (fun i => hd (f i))
  exact ht.unique (LeadingOrder.field F ((M.total f).continuation F he).euler_agreement)

end Secondgen.Admission.OddURH.WX03

end
