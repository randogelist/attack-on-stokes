import EmporerAllDimensions.Spine.MixedPrefix
import Mathlib.Data.Finset.Max

/-!
Remove the divergence equation on the periodic face. Each nonzero frequency
loses a coordinate of maximal modulus, chosen identically at opposite modes.
The surviving slots carry the original weighted component topology. The
inverse uses the same moment order as the forward map.
-/

set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.PeriodicSplit

open AttackOnStokes.Bridges.D2_TORUS Filter
open scoped BigOperators ComplexConjugate Topology

variable {d : ℕ} [NeZero d]

private theorem max_exists (w : Fin d → ℝ) : ∃ p, ∀ i, w i ≤ w p := by
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  exact ⟨p, fun i => hp i (Finset.mem_univ i)⟩

private def pick (w : Fin d → ℝ) : Fin d := Classical.choose (max_exists w)

def pivot (k : Lattice d) : Fin d := pick (fun i => ‖(k i : ℂ)‖)

@[simp] theorem pivot_neg (k : Lattice d) : pivot (-k) = pivot k := by
  simp only [pivot, Pi.neg_apply, Int.cast_neg, norm_neg]

theorem pivot_max (k : Lattice d) (i : Fin d) : ‖(k i : ℂ)‖ ≤ ‖(k (pivot k) : ℂ)‖ :=
  Classical.choose_spec (max_exists (fun j => ‖(k j : ℂ)‖)) i

theorem pivot_ne {k : Lattice d} (hk : k ≠ 0) : (k (pivot k) : ℂ) ≠ 0 := by
  intro h
  apply hk
  funext i
  have hi := pivot_max k i
  rw [h, norm_zero] at hi
  have hz : (k i : ℂ) = 0 := norm_eq_zero.mp (le_antisymm hi (norm_nonneg _))
  simpa only [Int.cast_eq_zero, Pi.zero_apply] using hz

private def pairing (k : Lattice d) (v : Fin d → ℂ) : ℂ :=
  ∑ i, (k i : ℂ) * v i

private def replaceAt (k : Lattice d) (v : Fin d → ℂ) (z : ℂ) (i : Fin d) : ℂ :=
  if i = pivot k then z else v i

private theorem pairing_replace (k : Lattice d) (v : Fin d → ℂ) (z : ℂ) :
    pairing k (replaceAt k v z) = pairing k v + (k (pivot k) : ℂ) * (z - v (pivot k)) := by
  have h (i : Fin d) : (k i : ℂ) * replaceAt k v z i =
      (k i : ℂ) * v i +
        (if i = pivot k then (k (pivot k) : ℂ) * (z - v (pivot k)) else 0) := by
    by_cases hi : i = pivot k
    · subst i
      simp [replaceAt] <;> ring
    · simp [replaceAt, hi]
  unfold pairing
  simp only [h, Finset.sum_add_distrib]
  simp

/-- Restore a deleted component using the transverse equation. At the
zero frequency division is total and the missing component is zero. -/
def missing (k : Lattice d) (v : Fin d → ℂ) : ℂ :=
  -(pairing k v / (k (pivot k) : ℂ))

theorem missing_bound (k : Lattice d) (v : Fin d → ℂ) :
    ‖missing k v‖ ≤ ∑ j, ‖v j‖ := by
  by_cases hk : k = 0
  · subst k
    simpa [missing] using (Finset.sum_nonneg (s := Finset.univ) fun j _ => norm_nonneg (v j))
  rw [missing, norm_neg, norm_div, div_le_iff₀ (norm_pos_iff.mpr (pivot_ne hk)), mul_comm,
    Finset.mul_sum]
  exact (norm_sum_le Finset.univ (fun j => (k j : ℂ) * v j)).trans (Finset.sum_le_sum fun j _ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (pivot_max k j) (norm_nonneg _))

private theorem missing_conj (k : Lattice d) (v w : Fin d → ℂ)
    (hw : ∀ i, w i = conj (v i)) : missing (-k) w = conj (missing k v) := by
  have he : pairing (-k) w = -conj (pairing k v) := by
    simp only [pairing, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib,
      map_sum, map_mul, map_intCast, hw]
  rw [missing, missing, he, pivot_neg, Pi.neg_apply, Int.cast_neg, neg_div_neg_eq,
    map_neg, map_div₀, map_intCast]

variable (P : Primes d)

/-- Keep the component labels and set the unused slot to zero. -/
def encode : P.Arithmetic →ₗ[ℝ] P.Arithmetic where
  toFun b g := replaceAt (P.valuation g) (b g) 0
  map_add' b c := by
    funext g i
    by_cases hi : i = pivot (P.valuation g) <;> simp [replaceAt, hi]
  map_smul' r b := by
    funext g i
    by_cases hi : i = pivot (P.valuation g) <;> simp [replaceAt, hi]

theorem encode_apply (b : P.Arithmetic) (g : P.Index) (i : Fin d) :
    encode P b g i = if i = pivot (P.valuation g) then 0 else b g i := rfl

def decode (b : P.Arithmetic) (g : P.Index) : Fin d → ℂ :=
  replaceAt (P.valuation g) (b g) (missing (P.valuation g) (b g))

theorem decode_apply (b : P.Arithmetic) (g : P.Index) (i : Fin d) :
    decode P b g i =
      if i = pivot (P.valuation g) then missing (P.valuation g) (b g) else b g i := rfl

theorem encode_bound (b : P.Arithmetic) (g : P.Index) (i : Fin d) :
    ‖encode P b g i‖ ≤ ‖b g i‖ := by
  rw [encode_apply]
  split <;> simp

theorem decode_bound (b : P.Arithmetic) (g : P.Index) (i : Fin d) :
    ‖decode P b g i‖ ≤ ∑ j, ‖b g j‖ := by
  rw [decode_apply]
  split
  · exact missing_bound _ _
  · exact Finset.single_le_sum (fun j _ => norm_nonneg (b g j)) (Finset.mem_univ i)

theorem decode_encode (b : P.Arithmetic) (hb : P.PrimeConstraint b) :
    decode P (encode P b) = b := by
  funext g i
  rw [decode_apply, encode_apply]
  by_cases hi : i = pivot (P.valuation g)
  · subst i
    rw [if_pos rfl]
    by_cases hk : P.valuation g = 0
    · have hg : g = 1 := by rw [← P.index_valuation g, hk, P.index_zero]
      rw [hg, hb.2.1, P.valuation_one]
      simp [missing]
    have ht : pairing (P.valuation g) (b g) = 0 := hb.2.2.2 g
    change missing (P.valuation g) (replaceAt (P.valuation g) (b g) 0) = _
    rw [missing, pairing_replace, ht, zero_add, zero_sub, mul_neg, neg_div,
      mul_div_cancel_left₀ _ (pivot_ne hk), neg_neg]
  · simp [hi]

theorem encode_decode (b : P.Arithmetic) (hb : ∀ g, b g (pivot (P.valuation g)) = 0) :
    encode P (decode P b) = b := by
  funext g i
  rw [encode_apply, decode_apply]
  by_cases hi : i = pivot (P.valuation g) <;> simp [hi, hb]

private theorem transverse (b : P.Arithmetic) (hb : ∀ g, b g (pivot (P.valuation g)) = 0)
    (g : P.Index) : ∑ i, (P.valuation g i : ℂ) * decode P b g i = 0 := by
  change pairing (P.valuation g) (decode P b g) = 0
  rw [decode, pairing_replace, hb, sub_zero, missing]
  by_cases hk : P.valuation g = 0
  · simp [hk, pairing]
  rw [mul_neg, mul_div_cancel₀ _ (pivot_ne hk), add_neg_cancel]

private theorem weight_nonneg (m : ℕ) (k : Lattice d) : 0 ≤ Primes.weight m k := by
  unfold Primes.weight
  positivity

private theorem encode_summable (b : P.Arithmetic) (hb : P.PrimeConstraint b) (m : ℕ)
    (i : Fin d) : Summable (fun g => Primes.weight m (P.valuation g) * ‖encode P b g i‖) :=
  Summable.of_nonneg_of_le (fun _ => mul_nonneg (weight_nonneg _ _) (norm_nonneg _))
    (fun g => mul_le_mul_of_nonneg_left (encode_bound P b g i) (weight_nonneg _ _)) (hb.1 m i)

private theorem decode_moments (b : P.Arithmetic)
    (hb : ∀ m i, Summable (fun g => Primes.weight m (P.valuation g) * ‖b g i‖))
    (m : ℕ) (i : Fin d) :
    Summable (fun g => Primes.weight m (P.valuation g) * ‖decode P b g i‖) ∧
    P.primeMoment m i (decode P b) ≤ ∑ j, P.primeMoment m j b := by
  have hs : HasSum (fun g => ∑ j, Primes.weight m (P.valuation g) * ‖b g j‖)
      (∑ j, P.primeMoment m j b) :=
    hasSum_sum (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) => (hb m j).hasSum)
  have he (g : P.Index) : Primes.weight m (P.valuation g) * ‖decode P b g i‖ ≤
      ∑ j, Primes.weight m (P.valuation g) * ‖b g j‖ := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (decode_bound P b g i) (weight_nonneg _ _)
  have hd := Summable.of_nonneg_of_le (fun g =>
    mul_nonneg (weight_nonneg m (P.valuation g)) (norm_nonneg (decode P b g i))) he hs.summable
  exact ⟨hd, (hd.tsum_le_tsum he hs.summable).trans_eq hs.tsum_eq⟩

/-- The submodule has a direct coefficient test below, independent of
any choice of data satisfying the original divergence constraint. -/
def freeSpace : Submodule ℝ P.Arithmetic := (constrainedSpace P).map (encode P)

theorem mem_free_iff (b : P.Arithmetic) :
    b ∈ freeSpace P ↔
      (∀ m i, Summable (fun g => Primes.weight m (P.valuation g) * ‖b g i‖)) ∧
      (∀ i, b 1 i = 0) ∧ (∀ g i, b (g⁻¹) i = star (b g i)) ∧
      ∀ g, b g (pivot (P.valuation g)) = 0 := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    have hc' := (mem_constrainedSpace P).mp hc
    refine ⟨encode_summable P c hc', ?_, ?_, ?_⟩
    · intro i
      simp [encode_apply, hc'.2.1]
    · intro g i
      by_cases hi : i = pivot (P.valuation g) <;>
        simp [encode_apply, P.valuation_inv, pivot_neg, hi, hc'.2.2.1]
    · intro g
      simp [encode_apply]
  · rintro ⟨hs, hz, hr, hp⟩
    refine ⟨decode P b, (mem_constrainedSpace P).mpr ?_, encode_decode P b hp⟩
    refine ⟨fun m i => (decode_moments P b hs m i).1, ?_, ?_, transverse P b hp⟩
    · intro i
      simp [decode_apply, hz, P.valuation_one, missing]
    · intro g i
      rw [decode_apply, decode_apply, P.valuation_inv, pivot_neg]
      by_cases hi : i = pivot (P.valuation g)
      · rw [if_pos hi, if_pos hi]
        exact missing_conj _ _ _ (hr g)
      · rw [if_neg hi, if_neg hi, hr]

theorem decode_mem (b : freeSpace P) : decode P b.val ∈ constrainedSpace P := by
  obtain ⟨c, hc, he⟩ := b.property
  rw [← he, decode_encode P c ((mem_constrainedSpace P).mp hc)]
  exact hc

def linearSplit : constrainedSpace P ≃ₗ[ℝ] freeSpace P where
  toFun b := ⟨encode P b.val, ⟨b.val, b.property, rfl⟩⟩
  invFun b := ⟨decode P b.val, decode_mem P b⟩
  left_inv b := Subtype.ext (decode_encode P b.val ((mem_constrainedSpace P).mp b.property))
  right_inv b := Subtype.ext (encode_decode P b.val ((mem_free_iff P b.val).mp b.property).2.2.2)
  map_add' b c := Subtype.ext (map_add (encode P) b.val c.val)
  map_smul' r b := Subtype.ext (map_smul (encode P) r b.val)

theorem encode_moment_le (b : constrainedSpace P) (m : ℕ) (i : Fin d) :
    P.primeMoment m i (linearSplit P b).val ≤ P.primeMoment m i b.val := by
  have hb := (mem_constrainedSpace P).mp b.property
  exact (encode_summable P b.val hb m i).tsum_le_tsum
    (fun g => mul_le_mul_of_nonneg_left (encode_bound P b.val g i) (weight_nonneg _ _)) (hb.1 m i)

theorem decode_moment_le (b : freeSpace P) (m : ℕ) (i : Fin d) :
    P.primeMoment m i ((linearSplit P).symm b).val ≤ ∑ j, P.primeMoment m j b.val :=
  (decode_moments P b.val ((mem_free_iff P b.val).mp b.property).1 m i).2

/-- The levels use the surviving coefficients themselves. -/
def freeLevel (b : freeSpace P) (m : ℕ) (i : Fin d) : lp (fun _ : P.Index => ℂ) 1 :=
  ⟨fun g => Primes.weight m (P.valuation g) • b.val g i, memℓp_gen (by
    simp only [ENNReal.toReal_one, Real.rpow_one, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (weight_nonneg _ _)]
    exact ((mem_free_iff P b.val).mp b.property).1 m i)⟩

theorem freeLevel_sub (b c : freeSpace P) (m : ℕ) (i : Fin d) :
    freeLevel P (b - c) m i = freeLevel P b m i - freeLevel P c m i := by
  ext g
  change Primes.weight m (P.valuation g) • (b.val g i - c.val g i) =
    Primes.weight m (P.valuation g) • b.val g i - Primes.weight m (P.valuation g) • c.val g i
  rw [smul_sub]

theorem norm_freeLevel (b : freeSpace P) (m : ℕ) (i : Fin d) :
    ‖freeLevel P b m i‖ = P.primeMoment m i b.val := by
  rw [lp.norm_eq_tsum_rpow (by norm_num)]
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
  unfold Primes.primeMoment
  apply tsum_congr
  intro g
  change ‖Primes.weight m (P.valuation g) • b.val g i‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg _ _)]

@[instance_reducible] def freeTopology : TopologicalSpace (freeSpace P) :=
  TopologicalSpace.induced (freeLevel P) inferInstance

theorem tendsto_iff_moments {ι : Type*} (l : Filter ι) (f : ι → freeSpace P) (b : freeSpace P) :
    letI : TopologicalSpace (freeSpace P) := freeTopology P
    Tendsto f l (𝓝 b) ↔ ∀ m i,
      Tendsto (fun x => P.primeMoment m i (f x - b).val) l (𝓝 0) := by
  letI : TopologicalSpace (freeSpace P) := freeTopology P
  change Tendsto f l (𝓝 b) ↔ ∀ m i,
    Tendsto (fun x => P.primeMoment m i (f x - b).val) l (𝓝 0)
  have hi : Topology.IsInducing (freeLevel P) := ⟨rfl⟩
  rw [hi.tendsto_nhds_iff, tendsto_pi_nhds]
  apply forall_congr'
  intro m
  rw [tendsto_pi_nhds]
  apply forall_congr'
  intro i
  change Tendsto (fun x => freeLevel P (f x) m i) l (𝓝 (freeLevel P b m i)) ↔ _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [← freeLevel_sub, norm_freeLevel]

theorem continuous_encode :
    Continuous[primeTopology P, freeTopology P] (linearSplit P) := by
  letI : TopologicalSpace (constrainedSpace P) := primeTopology P
  letI : TopologicalSpace (freeSpace P) := freeTopology P
  apply continuous_iff_continuousAt.mpr
  intro b
  apply (tendsto_iff_moments P (𝓝 b) (linearSplit P) (linearSplit P b)).mpr
  intro m i
  have ht := (BX03.tendsto_iff_moments P (𝓝 b) id b).mp tendsto_id m i
  refine squeeze_zero ?_ ?_ ht
  · intro x
    exact (norm_nonneg _).trans_eq (norm_freeLevel P (linearSplit P x - linearSplit P b) m i)
  · intro x
    rw [← map_sub]
    exact encode_moment_le P (x - b) m i

theorem continuous_decode :
    Continuous[freeTopology P, primeTopology P] (linearSplit P).symm := by
  letI : TopologicalSpace (constrainedSpace P) := primeTopology P
  letI : TopologicalSpace (freeSpace P) := freeTopology P
  apply continuous_iff_continuousAt.mpr
  intro b
  apply (BX03.tendsto_iff_moments P (𝓝 b) (linearSplit P).symm ((linearSplit P).symm b)).mpr
  intro m i
  have hh := (tendsto_iff_moments P (𝓝 b) id b).mp tendsto_id m
  have ht : Tendsto (fun x => ∑ j, P.primeMoment m j (x - b).val) (𝓝 b) (𝓝 0) := by
    simpa only [Finset.sum_const_zero, id_eq] using
      tendsto_finsetSum (Finset.univ : Finset (Fin d)) (fun j _ => hh j)
  refine squeeze_zero ?_ ?_ ht
  · intro x
    exact (norm_nonneg _).trans_eq
      (norm_momentLevel P ((linearSplit P).symm x - (linearSplit P).symm b) m i)
  · intro x
    rw [← map_sub]
    exact decode_moment_le P (x - b) m i

/-- Eliminate transversality at every frequency, continuously in both directions. -/
def frechetSplit :
    letI : TopologicalSpace (constrainedSpace P) := primeTopology P
    letI : TopologicalSpace (freeSpace P) := freeTopology P
    constrainedSpace P ≃L[ℝ] freeSpace P := by
  letI : TopologicalSpace (constrainedSpace P) := primeTopology P
  letI : TopologicalSpace (freeSpace P) := freeTopology P
  exact { linearSplit P with
    continuous_toFun := continuous_encode P
    continuous_invFun := continuous_decode P }

end EmporerAllDimensions.PeriodicSplit
end
