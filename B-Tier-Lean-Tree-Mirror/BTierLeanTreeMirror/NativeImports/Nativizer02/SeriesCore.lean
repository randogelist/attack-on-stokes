/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Copyright (c) 2024 Edward van de Meent. All rights reserved.
Released under Apache 2.0 license as described in the accompanying LICENSE.
Upstream authors: Johannes Hölzl, Edward van de Meent, Sébastien Gouëzel,
Yury Kudryashov, Patrick Massot.

Modified for attack-on-stokes, Nativizer 02, batch N02.6.
Pinned Mathlib4: db584cd6d46c92f209a44c0f1c829460d327499d.
Sources: Topology/Algebra/InfiniteSum/ENNReal.lean and
Analysis/SpecificLimits/Basic.lean.
Copied ENNReal summability and coercion proofs, the geometric-series
construction and the two positive-error-budget layers; elementary sum
comparison is expressed via the local finite-supremum formula.
Canonical ENNReal, HasSum, Summable, topology and finite sums remain.
N03 receives the geometric and power-limit proofs from the narrower
LimitCore; SpecificLimits.Basic is no longer directly imported.
PREPARED_UNCOMPILED.
-/
import BTierLeanTreeMirror.NativeImports.Nativizer02.LimitCore
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

open Set Function Filter Finset Metric Topology Nat NNReal ENNReal
open scoped NNReal ENNReal Topology BigOperators

noncomputable section
set_option autoImplicit false

namespace BTierLeanTreeMirror.NativeImports.Nativizer02.SeriesCore

section ExtendedSums

variable {α β : Type*} {r : ℝ≥0} {f g : α → ℝ≥0∞}

theorem hasSum_coe {f : α → ℝ≥0} {r : ℝ≥0} :
    HasSum (fun a => (f a : ℝ≥0∞)) ↑r ↔ HasSum f r := by
  simp only [HasSum, ← ofNNReal_finsetSum, ENNReal.tendsto_coe]

theorem tsum_coe_eq {f : α → ℝ≥0} (h : HasSum f r) : (∑' a, (f a : ℝ≥0∞)) = r :=
  (SeriesCore.hasSum_coe.2 h).tsum_eq

theorem hasSum : HasSum f (⨆ s : Finset α, ∑ a ∈ s, f a) :=
  LimitCore.tendsto_atTop_iSup fun _ _ => Finset.sum_le_sum_of_subset

theorem summable : Summable f :=
  ⟨_, SeriesCore.hasSum⟩

theorem tsum_eq_iSup_sum : ∑' a, f a = ⨆ s : Finset α, ∑ a ∈ s, f a :=
  SeriesCore.hasSum.tsum_eq

theorem tsum_prod {f : α → β → ℝ≥0∞} : ∑' p : α × β, f p.1 p.2 = ∑' (a) (b), f a b :=
  SeriesCore.summable.tsum_prod' fun _ => SeriesCore.summable

theorem tsum_add : ∑' a, (f a + g a) = ∑' a, f a + ∑' a, g a :=
  SeriesCore.summable.tsum_add SeriesCore.summable

/-- Compare sums using their local finite-subset supremum formula. -/
theorem tsum_le_tsum (h : ∀ a, f a ≤ g a) : ∑' a, f a ≤ ∑' a, g a := by
  rw [SeriesCore.tsum_eq_iSup_sum (f := f), SeriesCore.tsum_eq_iSup_sum (f := g)]
  exact iSup_mono fun s => Finset.sum_le_sum fun a _ => h a

theorem sum_le_tsum (s : Finset α) : ∑ a ∈ s, f a ≤ ∑' a, f a := by
  rw [SeriesCore.tsum_eq_iSup_sum]
  exact le_iSup (fun t : Finset α => ∑ a ∈ t, f a) s

theorem le_tsum (a : α) : f a ≤ ∑' b, f b := by
  simpa only [Finset.sum_singleton] using
    (SeriesCore.sum_le_tsum (f := f) ({a} : Finset α))

end ExtendedSums

section PartialSums

variable {α : Type*} {f : α → ℝ≥0∞}

theorem tsum_eq_iSup_sum' {ι : Type*} (s : ι → Finset α) (hs : ∀ t, ∃ i, t ⊆ s i) :
    ∑' a, f a = ⨆ i, ∑ a ∈ s i, f a := by
  rw [SeriesCore.tsum_eq_iSup_sum]
  symm
  change ⨆ i : ι, (fun t : Finset α => ∑ a ∈ t, f a) (s i) = ⨆ s : Finset α, ∑ a ∈ s, f a
  exact (Finset.sum_mono_set f).iSup_comp_eq hs

theorem tsum_eq_iSup_nat {f : ℕ → ℝ≥0∞} :
    ∑' i : ℕ, f i = ⨆ i : ℕ, ∑ a ∈ Finset.range i, f a :=
  SeriesCore.tsum_eq_iSup_sum' _ Finset.exists_nat_subset_range

theorem hasSum_iff_tendsto_nat_ennreal {f : ℕ → ℝ≥0∞} (r : ℝ≥0∞) :
    HasSum f r ↔ Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 r) := by
  refine ⟨HasSum.tendsto_sum_nat, fun h => ?_⟩
  rw [← iSup_eq_of_tendsto _ h, ← SeriesCore.tsum_eq_iSup_nat]
  · exact SeriesCore.summable.hasSum
  · exact fun s t hst => Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hst)

theorem hasSum_iff_tendsto_nat_nnreal {f : ℕ → ℝ≥0} {r : ℝ≥0} :
    HasSum f r ↔ Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 r) := by
  rw [← SeriesCore.hasSum_coe, SeriesCore.hasSum_iff_tendsto_nat_ennreal]
  norm_cast

theorem hasSum_iff_tendsto_nat_of_nonneg {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (r : ℝ) :
    HasSum f r ↔ Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f i) atTop (𝓝 r) := by
  lift f to ℕ → ℝ≥0 using hf
  simp only [HasSum, ← NNReal.coe_sum, NNReal.tendsto_coe']
  exact exists_congr fun hr => SeriesCore.hasSum_iff_tendsto_nat_nnreal

end PartialSums

section ErrorBudget

theorem hasSum_geometric_of_lt_one {r : ℝ} (h₁ : 0 ≤ r) (h₂ : r < 1) :
    HasSum (fun n : ℕ ↦ r ^ n) (1 - r)⁻¹ :=
  have : r ≠ 1 := ne_of_lt h₂
  have : Tendsto (fun n ↦ (r ^ n - 1) * (r - 1)⁻¹) atTop (𝓝 ((0 - 1) * (r - 1)⁻¹)) :=
    ((LimitCore.tendsto_pow_atTop_nhds_zero_of_lt_one h₁ h₂).sub tendsto_const_nhds).mul tendsto_const_nhds
  (SeriesCore.hasSum_iff_tendsto_nat_of_nonneg (pow_nonneg h₁) _).mpr <| by
    simp_all [neg_inv, LimitCore.geom_sum_eq, div_eq_mul_inv]

theorem hasSum_geometric_two' (a : ℝ) : HasSum (fun n : ℕ ↦ a / 2 / 2 ^ n) a := by
  convert!
    HasSum.mul_left (a / 2)
      (SeriesCore.hasSum_geometric_of_lt_one (le_of_lt one_half_pos) one_half_lt_one) using 1
  · funext n
    simp only [one_div, inv_pow]
    rfl
  · norm_num

def posSumOfEncodable {ε : ℝ} (hε : 0 < ε) (ι : Type*) [Encodable ι] :
    { ε' : ι → ℝ // (∀ i, 0 < ε' i) ∧ ∃ c, HasSum ε' c ∧ c ≤ ε } := by
  let f n := ε / 2 / 2 ^ n
  have hf : HasSum f ε := SeriesCore.hasSum_geometric_two' _
  have f0 : ∀ n, 0 < f n := fun n ↦ div_pos (half_pos hε) (pow_pos zero_lt_two _)
  refine ⟨f ∘ Encodable.encode, fun i ↦ f0 _, ?_⟩
  rcases hf.summable.comp_injective (@Encodable.encode_injective ι _) with ⟨c, hg⟩
  refine ⟨c, hg, hasSum_le_inj _ (@Encodable.encode_injective ι _) ?_ ?_ hg hf⟩
  · intro i _
    exact le_of_lt (f0 _)
  · intro n
    exact le_rfl

theorem exists_pos_sum_nnreal {ε : ℝ≥0} (hε : ε ≠ 0) (ι : Type*) [Countable ι] :
    ∃ ε' : ι → ℝ≥0, (∀ i, 0 < ε' i) ∧ ∃ c, HasSum ε' c ∧ c < ε := by
  cases nonempty_encodable ι
  obtain ⟨a, a0, aε⟩ := exists_between (pos_iff_ne_zero.2 hε)
  obtain ⟨ε', hε', c, hc, hcε⟩ := SeriesCore.posSumOfEncodable a0 ι
  exact
    ⟨fun i ↦ ⟨ε' i, (hε' i).le⟩, fun i ↦ NNReal.coe_lt_coe.1 <| hε' i,
      ⟨c, hasSum_le (fun i ↦ (hε' i).le) hasSum_zero hc⟩, NNReal.hasSum_coe.1 hc,
      aε.trans_le' <| NNReal.coe_le_coe.1 hcε⟩

theorem exists_pos_sum_of_countable {ε : ℝ≥0∞} (hε : ε ≠ 0) (ι : Type*) [Countable ι] :
    ∃ ε' : ι → ℝ≥0, (∀ i, 0 < ε' i) ∧ (∑' i, (ε' i : ℝ≥0∞)) < ε := by
  rcases exists_between (pos_iff_ne_zero.2 hε) with ⟨r, h0r, hrε⟩
  rcases ENNReal.lt_iff_exists_coe.1 hrε with ⟨x, rfl, _⟩
  rcases SeriesCore.exists_pos_sum_nnreal (ENNReal.coe_pos.1 h0r).ne' ι with ⟨ε', hp, c, hc, hcr⟩
  exact ⟨ε', hp, (SeriesCore.tsum_coe_eq hc).symm ▸ lt_trans (ENNReal.coe_lt_coe.2 hcr) hrε⟩

end ErrorBudget

end BTierLeanTreeMirror.NativeImports.Nativizer02.SeriesCore
