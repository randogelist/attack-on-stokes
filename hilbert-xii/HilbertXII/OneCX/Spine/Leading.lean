import HilbertXII.Spine.Samples

/-! D22. Recover the full-group sample limit from the local leading terms
of the factors. Analytic orders and coefficients for actual Hecke functions
are left to the arithmetic specialization. -/

noncomputable section
namespace HilbertXII.RayIdentification

open Filter
open scoped Topology

variable {ι H V : Type*} [CommGroup ι] [Fintype ι] [Group H]

/-- Supply local factorizations at the prescribed order, with the single
measured scalar as the square of the product of leading coefficients. -/
structure LeadingData (L : Family ι H V) (s : ℕ) (Z : ℝ) where
  regular : ι → ℂ → ℂ
  continuous : ∀ i, ContinuousAt (regular i) 0
  nonzero : ∀ i, regular i 0 ≠ 0
  factor : ∀ i, ∀ᶠ z in 𝓝[≠] (0 : ℂ), L.L i z = z ^ s * regular i z
  value : (Z : ℂ) = (∏ i, regular i 0) ^ 2

variable {L : Family ι H V} {s : ℕ} {Z : ℝ} (B : LeadingData L s Z)

theorem LeadingData.factor_limit (i : ι) :
    Tendsto (fun j : ℕ => (j : ℂ) ^ s * L.L i (point j)) atTop
      (𝓝 (B.regular i 0)) := by
  have hp : Tendsto point atTop (𝓝 (0 : ℂ)) :=
    point_tendsto.mono_right nhdsWithin_le_nhds
  have ht : Tendsto (fun j => B.regular i (point j)) atTop (𝓝 (B.regular i 0)) :=
    (B.continuous i).tendsto.comp hp
  refine ht.congr' ?_
  filter_upwards [point_tendsto.eventually (B.factor i), eventually_gt_atTop (0 : ℕ)]
    with j hj hj0
  have hn : (j : ℂ) ≠ 0 := by exact_mod_cast hj0.ne'
  have he : point j = (j : ℂ)⁻¹ := by simp [point]
  rw [hj, ← mul_assoc, ← mul_pow, he, mul_inv_cancel₀ hn, one_pow, one_mul]

theorem LeadingData.full_limit (B : LeadingData L s Z) :
    Tendsto (fun j => L.sample s j ⊤) atTop (𝓝 Z) := by
  classical
  have hm : members (⊤ : Subgroup ι) = Finset.univ := by
    ext i
    simp
  have hp : halfPower (⊤ : Subgroup ι) = 1 := by
    rw [halfPower, hm, Finset.card_univ, Nat.div_self Fintype.card_pos]
  have ht : Tendsto (fun j : ℕ => ∏ i, ((j : ℂ) ^ s * L.L i (point j)))
      atTop (𝓝 (∏ i, B.regular i 0)) :=
    tendsto_finsetProd (f := fun i (j : ℕ) => (j : ℂ) ^ s * L.L i (point j))
      Finset.univ (fun i _ => B.factor_limit i)
  apply tendsto_ofReal_iff.mp
  rw [B.value]
  refine (ht.pow 2).congr' (Eventually.of_forall ?_)
  intro j
  change (∏ i, ((j : ℂ) ^ s * L.L i (point j))) ^ 2 = (L.sample s j ⊤ : ℂ)
  rw [L.sample_cast, Family.productFn, hp, mul_one, Family.block, hm,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mul_pow,
    ← pow_mul (j : ℂ) s (Fintype.card ι),
    ← pow_mul (j : ℂ) (s * Fintype.card ι) 2]
  rw [show s * Fintype.card ι * 2 = 2 * s * Fintype.card ι by ring]

end HilbertXII.RayIdentification
end
