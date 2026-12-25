import BUGEAUD_DURAND.LiteratureUpper

/-! Exact intrinsic/extrinsic partition of the actual reduced witnesses.
The Mira BFR count/dimension preprint is a candidate literature input,
not an accepted Lean proof. The sole remaining upper arithmetic input
counts selected extrinsic cylinders outside the He–Liao interval. -/
namespace BugeaudDurand.LiteratureIntrinsicExtrinsic

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
open OMA.S_bugeaud_durand_cantor_irrationality_exponents
open BugeaudDurand.Prefix BugeaudDurand.Cover BugeaudDurand.Grid BugeaudDurand.Boundary
open BugeaudDurand.UpperShell BugeaudDurand.IntrinsicMeasure BugeaudDurand.LowerMerge
open BugeaudDurand.UpperCost BugeaudDurand.LiteratureUpper

noncomputable section

def selectedWitnesses (S : Set ℝ) (x t : ℝ) : Set (ℤ × ℤ) :=
  {pq | pq ∈ rationalWitnesses x t ∧ (pq.1:ℝ)/(pq.2:ℝ) ∈ S}

def selectedApproximation (S : Set ℝ) (t : ℝ) : Set ℝ :=
  {x | x ∈ cantorSet ∧ Irrational x ∧ (selectedWitnesses S x t).Infinite}

def intrinsicApproximation (t : ℝ) : Set ℝ := selectedApproximation cantorSet t
def extrinsicApproximation (t : ℝ) : Set ℝ := selectedApproximation cantorSetᶜ t

theorem BD_witness_partition (x t : ℝ) :
    rationalWitnesses x t =
      selectedWitnesses cantorSet x t ∪ selectedWitnesses cantorSetᶜ x t := by
  ext pq
  constructor
  · intro h
    by_cases hc : (pq.1:ℝ)/(pq.2:ℝ) ∈ cantorSet
    · exact Or.inl ⟨h,hc⟩
    · exact Or.inr ⟨h,hc⟩
  · rintro (h|h) <;> exact h.1

theorem BD_approximation_partition (t : ℝ) :
    approximationSet t = intrinsicApproximation t ∪ extrinsicApproximation t := by
  ext x
  constructor
  · intro hx
    by_cases hi : (selectedWitnesses cantorSet x t).Infinite
    · exact Or.inl ⟨hx.1,hx.2.1,hi⟩
    · right
      refine ⟨hx.1,hx.2.1,?_⟩
      by_contra he
      exact hx.2.2 (by rw [BD_witness_partition]; exact (Set.not_infinite.mp hi).union (Set.not_infinite.mp he))
  · rintro (h|h)
    · exact ⟨h.1,h.2.1,h.2.2.mono fun _ hw => hw.1⟩
    · exact ⟨h.1,h.2.1,h.2.2.mono fun _ hw => hw.1⟩

theorem BD_selected_witness_unbounded (S : Set ℝ) (x t : ℝ) (ht : 1 ≤ t)
    (hx : x ∈ selectedApproximation S t) (L : ℕ) :
    ∃ pq ∈ selectedWitnesses S x t, (L:ℤ) ≤ pq.2 := by
  classical
  by_contra hn
  push_neg at hn
  let F : Finset (ℤ × ℤ) :=
    (Finset.Icc 0 (L:ℤ)).product (Finset.Icc 0 (L:ℤ))
  have hsub : selectedWitnesses S x t ⊆ (F : Set (ℤ × ℤ)) := by
    intro pq hpq
    have hb := BD_witness_num_bounds x t hx.1 ht pq hpq.1
    have hq : pq.2 < (L:ℤ) := hn pq hpq
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hb.1,hb.2.trans hq.le⟩,
      Finset.mem_Icc.mpr ⟨hpq.1.1.le,hq.le⟩⟩
  exact hx.2.2 (F.finite_toSet.subset hsub)

def selectedHitWords (S : Set ℝ) (t : ℝ) (j : ℕ) :
    Finset (Word (shellDepth t j)) := by
  classical
  exact Finset.univ.filter fun w =>
    ∃ qp ∈ hitPairs (shellQ j) 2 w, (qp.2:ℝ)/(qp.1:ℝ) ∈ S

theorem BD_witness_to_selected_hit (S : Set ℝ) (x t : ℝ) (ht : 1 ≤ t) (hx : x ∈ cantorSet)
    (pq : ℤ × ℤ) (hpq : pq ∈ selectedWitnesses S x t)
    (j : ℕ) (hlo : (shellQ j:ℤ) ≤ pq.2) (hhi : pq.2 < ((2*shellQ j:ℕ):ℤ)) :
    ∃ w ∈ selectedHitWords S t j, x ∈ cylinderInterval w := by
  classical
  have hpq0 : pq ∈ rationalWitnesses x t := hpq.1
  obtain ⟨w,hw⟩ := Set.mem_iUnion.mp (BD_cantor_prefix_cover (shellDepth t j) hx)
  let q := pq.2.toNat
  let p := pq.1.toNat
  have hb := BD_witness_num_bounds x t hx ht pq hpq0
  have hqI : (q:ℤ) = pq.2 := Int.toNat_of_nonneg hpq0.1.le
  have hpI : (p:ℤ) = pq.1 := Int.toNat_of_nonneg hb.1
  have hqlo : shellQ j ≤ q := by exact_mod_cast (hlo.trans_eq hqI.symm)
  have hqhi : q < 2*shellQ j := by
    rw [← hqI] at hhi
    exact_mod_cast hhi
  have hpqN : p ≤ q := by exact_mod_cast (show (p:ℤ) ≤ (q:ℤ) by rw [hpI,hqI]; exact hb.2)
  have hpqC : Nat.Coprime p q := by
    have h := hpq0.2.1
    rw [← hpI,← hqI,Int.gcd_natCast_natCast] at h
    exact h
  have hqR : (0:ℝ) < q := by exact_mod_cast (BD_shellQ_pos j).trans_le hqlo
  have hQR : (0:ℝ) < shellQ j := by exact_mod_cast BD_shellQ_pos j
  have hqRlo : (shellQ j:ℝ) ≤ q := by exact_mod_cast hqlo
  have herr : |x-(p:ℝ)/(q:ℝ)| < (q:ℝ)^(-t) := by
    have h := hpq0.2.2
    rw [← hpI,← hqI] at h
    simpa only [Int.cast_natCast] using h
  have ht0 : 0 < t := by linarith
  have hpow := Real.rpow_le_rpow_of_nonpos hQR hqRlo (neg_nonpos.mpr ht0.le)
  rw [BD_shellQ_power] at hpow
  have hnear := BD_cylinder_hit_reverse w x ((p:ℝ)/(q:ℝ))
    (cylinderRadius (shellDepth t j)) hw
    (herr.trans_le (hpow.trans (BD_shell_radius t ht0 j).1))
  have hnear' : |cylinderAnchor w-(p:ℝ)/(q:ℝ)| ≤
      2*cylinderRadius (shellDepth t j) := by linarith
  let M := (3:ℝ)^(shellDepth t j)
  have hM : 0 < M := by dsimp [M]; positivity
  have hres : |(q:ℝ)*(ternaryNumerator w:ℝ)-M*(p:ℝ)| ≤ 2*(q:ℝ) := by
    rw [BD_scaled_residual _ _ _ _ hqR hM]
    change |cylinderAnchor w-(p:ℝ)/(q:ℝ)| ≤ _ at hnear'
    calc
      _ ≤ ((q:ℝ)*M)*(2*cylinderRadius (shellDepth t j)) :=
        mul_le_mul_of_nonneg_left hnear' (mul_pos hqR hM).le
      _ = _ := by dsimp [M]; unfold cylinderRadius; field_simp <;> ring
  have hresI : |(q:ℤ)*(ternaryNumerator w:ℤ)-
      (3:ℤ)^(shellDepth t j)*(p:ℤ)| ≤ (2:ℤ)*(q:ℤ) := by
    dsimp [M] at hres
    exact_mod_cast hres
  have hmem : (q,p) ∈ hitPairs (shellQ j) 2 w := by
    unfold hitPairs
    apply Finset.mem_filter.mpr
    refine ⟨?_,hpqN,hpqC,hresI⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hqlo,hqhi⟩,
      Finset.mem_range.mpr (by omega)⟩
  refine ⟨w,?_,hw⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,⟨(q,p),hmem,?_⟩⟩
  change (p:ℝ)/(q:ℝ) ∈ S
  have h := hpq.2
  change (pq.1:ℝ)/(pq.2:ℝ) ∈ S at h
  rw [← hpI,← hqI] at h
  simpa only [Int.cast_natCast] using h


theorem BD_selected_tail_cover (S : Set ℝ) (t : ℝ) (ht : 1 ≤ t) (N : ℕ) :
    selectedApproximation S t ⊆
      ⋃ i : Σ j : ℕ, ↥(selectedHitWords S t (N+j)), cylinderInterval i.2.val := by
  intro x hx
  obtain ⟨pq,hpq,hlarge⟩ := BD_selected_witness_unbounded S x t ht hx (shellQ N)
  let q := pq.2.toNat
  have hqI : (q:ℤ) = pq.2 := Int.toNat_of_nonneg hpq.1.1.le
  have hN : shellQ N ≤ q := by exact_mod_cast (hlarge.trans_eq hqI.symm)
  obtain ⟨j,hlo,hhi⟩ := BD_shell_exists q ((BD_shellQ_pos N).trans_le hN)
  have hj := BD_shell_index_ge hN hhi
  have hloI : (shellQ j:ℤ) ≤ pq.2 := by rw [← hqI]; exact_mod_cast hlo
  have hhiI : pq.2 < ((2*shellQ j:ℕ):ℤ) := by rw [← hqI]; exact_mod_cast hhi
  obtain ⟨w,hw,hxw⟩ := BD_witness_to_selected_hit S x t ht hx.1 pq hpq j hloI hhiI
  have hidx : N+(j-N)=j := Nat.add_sub_of_le hj
  have hex : ∃ w : ↥(selectedHitWords S t (N+(j-N))), x ∈ cylinderInterval w.val := by
    rw [hidx]
    exact ⟨⟨w,hw⟩,hxw⟩
  obtain ⟨v,hv⟩ := hex
  exact Set.mem_iUnion.mpr ⟨⟨j-N,v⟩,hv⟩


theorem BD_selected_shell_cost_real (S : Set ℝ) (t d : ℝ) (hd : 0 ≤ d) (j : ℕ) :
    (∑ w : ↥(selectedHitWords S t j), Metric.ediam (cylinderInterval w.val)^d) =
      ENNReal.ofReal ((selectedHitWords S t j).card *
        cylinderRadius (shellDepth t j)^d) := by
  classical
  have he (w : ↥(selectedHitWords S t j)) :
      Metric.ediam (cylinderInterval w.val)^d =
      ENNReal.ofReal (cylinderRadius (shellDepth t j)^d) := by
    rw [BD_cylinder_ediam,ENNReal.ofReal_rpow_of_nonneg
      (BD_cylinderRadius_pos _).le hd]
  simp_rw [he]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

theorem BD_selected_shell_cost_bound (S : Set ℝ) (t d ε C : ℝ) (ht : 0 < t) (hd : 0 ≤ d)
    (hC : 0 ≤ C)
    (hcount : ∀ j : ℕ,
      ((selectedHitWords S t j).card:ℝ) ≤ C*((2:ℝ)^(countExponent t + ε))^j)
    (j : ℕ) :
    (∑ w : ↥(selectedHitWords S t j), Metric.ediam (cylinderInterval w.val)^d) ≤
      ENNReal.ofReal (C*(3:ℝ)^d)*
        ENNReal.ofReal ((2:ℝ)^(countExponent t + ε-t*d))^j := by
  rw [BD_selected_shell_cost_real S t d hd]
  have hr := BD_shell_radius_power t d ht hd j
  have hnon := Real.rpow_nonneg (BD_cylinderRadius_pos (shellDepth t j)).le d
  have hh : ((selectedHitWords S t j).card:ℝ)*cylinderRadius (shellDepth t j)^d ≤
      (C*(3:ℝ)^d)*((2:ℝ)^(countExponent t + ε-t*d))^j := by
    calc
      _ ≤ (C*((2:ℝ)^(countExponent t+ε))^j)*cylinderRadius (shellDepth t j)^d :=
        mul_le_mul_of_nonneg_right (hcount j) hnon
      _ ≤ (C*((2:ℝ)^(countExponent t+ε))^j)*((3:ℝ)^d*((2:ℝ)^(-t*d))^j) :=
        mul_le_mul_of_nonneg_left hr (by positivity)
      _ = (C*(3:ℝ)^d)*(((2:ℝ)^(countExponent t+ε))^j * ((2:ℝ)^(-t*d))^j) := by ring
      _ = _ := by
        rw [← mul_pow,← Real.rpow_add (by norm_num : (0:ℝ)<2)]
        simp only [sub_eq_add_neg,neg_mul]
  calc
    _ ≤ ENNReal.ofReal ((C*(3:ℝ)^d)*((2:ℝ)^(countExponent t+ε-t*d))^j) :=
      ENNReal.ofReal_le_ofReal hh
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C*(3:ℝ)^d),
        ENNReal.ofReal_pow (by positivity : 0 ≤ (2:ℝ)^(countExponent t+ε-t*d))]


def SelectedCountAt (S : Set ℝ) (t : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ,
    ((selectedHitWords S t j).card:ℝ) ≤ C*((2:ℝ)^(countExponent t + ε))^j

theorem BD_selected_hausdorff_zero_at (S : Set ℝ) (t d : ℝ) (A : SelectedCountAt S t) (ht : 2 < t) (hd : max (δ/t) (δ+2/t-1) < d) :
    Measure.hausdorffMeasure d (selectedApproximation S t) = 0 := by
  have ht0 : 0 < t := by linarith
  have hb : 0 < max (δ/t) (δ+2/t-1) :=
    (div_pos BD_delta_pos_lt_one.1 ht0).trans_le (le_max_left _ _)
  have hd0 : 0 < d := hb.trans hd
  have hmul := mul_lt_mul_of_pos_left hd ht0
  rw [← BD_countExponent_exact t ht0] at hmul
  let ε := (t*d-countExponent t)/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hslack : countExponent t+ε-t*d < 0 := by dsimp [ε]; linarith
  obtain ⟨C,hC,hcount⟩ := A ε hε
  let r : ℕ → ENNReal := fun j => ENNReal.ofReal (3*((2:ℝ)^(-t))^j)
  have hbase0 : 0 ≤ (2:ℝ)^(-t) := Real.rpow_nonneg (by norm_num) _
  have hbase1 : (2:ℝ)^(-t) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos ht0)
  have hr : Tendsto r atTop (𝓝 0) := by
    have hh := (summable_geometric_of_lt_one hbase0 hbase1).tendsto_atTop_zero.const_mul (3:ℝ)
    simpa [r] using ENNReal.tendsto_ofReal hh
  have hra : Antitone r := by
    apply antitone_nat_of_succ_le
    intro n
    apply ENNReal.ofReal_le_ofReal
    change 3*((2:ℝ)^(-t))^(n+1) ≤ 3*((2:ℝ)^(-t))^n
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hbase1.le (pow_nonneg hbase0 n))
      (by norm_num)
  let ρ := ENNReal.ofReal ((2:ℝ)^(countExponent t+ε-t*d))
  have hρ : ρ < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hslack)
  refine BD_geometric_tail_hausdorff_zero d (selectedApproximation S t)
    (fun j (w : ↥(selectedHitWords S t j)) => cylinderInterval w.val)
    r hr hra ?_ ?_ (ENNReal.ofReal (C*(3:ℝ)^d)) ρ ENNReal.ofReal_ne_top hρ ?_
  · intro j w
    rw [BD_cylinder_ediam]
    exact ENNReal.ofReal_le_ofReal (BD_shell_radius t ht0 j).2
  · intro N
    exact BD_selected_tail_cover S t (by linarith) N
  · intro j
    exact BD_selected_shell_cost_bound S t d ε C ht0 hd0.le hC hcount j

theorem BD_selected_upper_from_counts_at (S : Set ℝ) (t : ℝ) (A : SelectedCountAt S t) (ht : 2 < t) :
    dimH (selectedApproximation S t) ≤ predictedDim t := by
  unfold predictedDim
  apply BD_le_ofReal_of_intermediate
  intro d hd
  have ht0 : 0 < t := by linarith
  have hb : 0 < max (δ/t) (δ+2/t-1) :=
    (div_pos BD_delta_pos_lt_one.1 ht0).trans_le (le_max_left _ _)
  have hd0 : 0 ≤ d := (hb.trans hd).le
  let e : ℝ≥0 := ⟨d,hd0⟩
  have h := BD_dimH_le_from_null (selectedApproximation S t) e (BD_selected_hausdorff_zero_at S t d A ht hd)
  rw [← ENNReal.ofReal_coe_nnreal] at h
  exact h



/-- The dimension upper claimed in Mira, Hexagon 2612.03347v1.
Candidate CX only, not a native theorem nor a kernel axiom.
https://hexagonmath.org/2612.03347v1 -/
def CX_BFR_INTRINSIC_UPPER : Prop :=
  ∀ t : ℝ, 2 < t →
    dimH (intrinsicApproximation t) ≤ ENNReal.ofReal (δ/t)

/-- Only genuinely extrinsic rational centres, and only outside the
range already covered by He–Liao. This arithmetic property is OPEN. -/
def ExtrinsicCountOutside (ε : ℝ) : Prop :=
  ∀ t : ℝ, 2 < t → 2+ε ≤ t → SelectedCountAt cantorSetᶜ t

theorem BD_upper_from_intrinsic_extrinsic (t : ℝ) (ht : 2 < t)
    (I : CX_BFR_INTRINSIC_UPPER) (E : SelectedCountAt cantorSetᶜ t) :
    dimH (approximationSet t) ≤ predictedDim t := by
  rw [BD_approximation_partition,dimH_union]
  apply max_le
  · exact (I t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · exact BD_selected_upper_from_counts_at cantorSetᶜ t E ht

theorem BD_PART_A_FROM_CX_AND_EXTRINSIC (ε : ℝ)
    (H : HeLiaoNearCriticalUpper ε) (I : CX_BFR_INTRINSIC_UPPER)
    (E : ExtrinsicCountOutside ε) :
    ∀ t : ℝ, 2 < t → dimH (approximationSet t) ≤ predictedDim t := by
  intro t ht
  by_cases hn : t < 2+ε
  · exact BD_partA_near_critical ε H t ht hn
  · exact BD_upper_from_intrinsic_extrinsic t ht I (E t ht (le_of_not_gt hn))

#print axioms BD_witness_partition
#print axioms BD_approximation_partition
#print axioms BD_witness_to_selected_hit
#print axioms BD_selected_tail_cover
#print axioms BD_selected_upper_from_counts_at
#print axioms BD_PART_A_FROM_CX_AND_EXTRINSIC

end
end BugeaudDurand.LiteratureIntrinsicExtrinsic
