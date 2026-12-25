import BUGEAUD_DURAND.LiteratureIntrinsicExtrinsic
import BUGEAUD_DURAND.LiteraturePrimeMiddle

/-! Arithmetic-certifying CX interfaces. No dimensional assumption is
used for the intrinsic upper bound: a dyadic count of reduced rational
centres in C is sufficient. The BFR count is a literature candidate
(Mira, Hexagon 2612.03347v1); the other arithmetic estimates remain open.
The pure arithmetic capstone and the literature-localized capstone
share the same native analytic receivers. -/
namespace BugeaudDurand.ArithmeticCX

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
open OMA.S_bugeaud_durand_cantor_irrationality_exponents
open BugeaudDurand.Prefix BugeaudDurand.Cover BugeaudDurand.Boundary
open BugeaudDurand.UpperShell BugeaudDurand.IntrinsicMeasure BugeaudDurand.LowerMerge
open BugeaudDurand.LiteratureUpper BugeaudDurand.LiteratureIntrinsicExtrinsic
open BugeaudDurand.LiteratureNearCritical BugeaudDurand.LiteraturePrimeMiddle
open BugeaudDurand.PrimeLowerMerge

noncomputable section

/-- Literal dyadic shell of reduced intrinsic rational centres (q,p).
Coprimality makes these pairs unique as rational numbers. -/
def intrinsicCentres (j : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.Ico (shellQ j) (2*shellQ j)).product
    (Finset.range (2*shellQ j+1))).filter fun qp =>
      qp.2 ≤ qp.1 ∧ Nat.Coprime qp.2 qp.1 ∧
        (qp.2:ℝ)/(qp.1:ℝ) ∈ cantorSet

/-- Dyadic form of the BFR counting conjecture, claimed in the
unverified Mira preprint 2612.03347v1. Not a kernel axiom. -/
def CX_BFR_CANTOR_COUNT : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ,
    ((intrinsicCentres j).card:ℝ) ≤ C*((2:ℝ)^(δ+η))^j

def centreRadius (t : ℝ) (j : ℕ) : ℝ := ((2:ℝ)^(-t))^j
def centreInterval (t : ℝ) (j : ℕ) (qp : ℕ × ℕ) : Set ℝ :=
  Set.Icc ((qp.2:ℝ)/(qp.1:ℝ)-centreRadius t j)
    ((qp.2:ℝ)/(qp.1:ℝ)+centreRadius t j)

theorem BD_centre_tail_cover (t : ℝ) (ht : 1 ≤ t) (N : ℕ) :
    intrinsicApproximation t ⊆
      ⋃ i : Σ j : ℕ, ↥(intrinsicCentres (N+j)), centreInterval t (N+i.1) i.2.val := by
  classical
  intro x hx
  obtain ⟨pq,hpq,hlarge⟩ :=
    BD_selected_witness_unbounded cantorSet x t ht hx (shellQ N)
  have hW : pq ∈ rationalWitnesses x t := hpq.1
  let q := pq.2.toNat
  let p := pq.1.toNat
  have hb := BD_witness_num_bounds x t hx.1 ht pq hW
  have hqI : (q:ℤ) = pq.2 := Int.toNat_of_nonneg hW.1.le
  have hpI : (p:ℤ) = pq.1 := Int.toNat_of_nonneg hb.1
  have hN : shellQ N ≤ q := by exact_mod_cast (hlarge.trans_eq hqI.symm)
  obtain ⟨j,hlo,hhi⟩ := BD_shell_exists q ((BD_shellQ_pos N).trans_le hN)
  have hj := BD_shell_index_ge hN hhi
  have hpqN : p ≤ q := by exact_mod_cast (show (p:ℤ) ≤ (q:ℤ) by rw [hpI,hqI]; exact hb.2)
  have hpqC : Nat.Coprime p q := by
    have h := hW.2.1
    rw [← hpI,← hqI,Int.gcd_natCast_natCast] at h
    exact h
  have hc : (p:ℝ)/(q:ℝ) ∈ cantorSet := by
    have h := hpq.2
    change (pq.1:ℝ)/(pq.2:ℝ) ∈ cantorSet at h
    rw [← hpI,← hqI] at h
    simpa only [Int.cast_natCast] using h
  have hmem : (q,p) ∈ intrinsicCentres j := by
    unfold intrinsicCentres
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Ico.mpr ⟨hlo,hhi⟩,Finset.mem_range.mpr (by omega)⟩,hpqN,hpqC,hc⟩
  have herr : |x-(p:ℝ)/(q:ℝ)| < (q:ℝ)^(-t) := by
    have h := hW.2.2
    rw [← hpI,← hqI] at h
    simpa only [Int.cast_natCast] using h
  have hQR : (0:ℝ) < shellQ j := by exact_mod_cast BD_shellQ_pos j
  have hqRlo : (shellQ j:ℝ) ≤ q := by exact_mod_cast hlo
  have hpow := Real.rpow_le_rpow_of_nonpos hQR hqRlo (show -t ≤ 0 by linarith)
  rw [BD_shellQ_power] at hpow
  have hnear : |x-(p:ℝ)/(q:ℝ)| ≤ centreRadius t j := herr.le.trans hpow
  have hxw : x ∈ centreInterval t j (q,p) := by
    have he := abs_le.mp hnear
    change (p:ℝ)/(q:ℝ)-centreRadius t j ≤ x ∧
      x ≤ (p:ℝ)/(q:ℝ)+centreRadius t j
    exact ⟨by linarith [he.1],by linarith [he.2]⟩
  have hidx : N+(j-N)=j := Nat.add_sub_of_le hj
  have hex : ∃ w : ↥(intrinsicCentres (N+(j-N))),
      x ∈ centreInterval t (N+(j-N)) w.val := by
    rw [hidx]
    exact ⟨⟨(q,p),hmem⟩,hxw⟩
  obtain ⟨v,hv⟩ := hex
  exact Set.mem_iUnion.mpr ⟨⟨j-N,v⟩,hv⟩

theorem BD_centre_ediam (t : ℝ) (j : ℕ) (qp : ℕ × ℕ) :
    Metric.ediam (centreInterval t j qp) = ENNReal.ofReal (2*centreRadius t j) := by
  rw [centreInterval,Real.ediam_Icc]
  congr 1
  ring

theorem BD_centre_shell_cost (t d η C : ℝ) (hd : 0 ≤ d)
    (hC : 0 ≤ C) (hcount : ∀ j : ℕ,
      ((intrinsicCentres j).card:ℝ) ≤ C*((2:ℝ)^(δ+η))^j) (j : ℕ) :
    (∑ w : ↥(intrinsicCentres j), Metric.ediam (centreInterval t j w.val)^d) ≤
      ENNReal.ofReal (C*(2:ℝ)^d)*ENNReal.ofReal ((2:ℝ)^(δ+η-t*d))^j := by
  classical
  have hp : (2*centreRadius t j)^d = (2:ℝ)^d*((2:ℝ)^(-t*d))^j := by
    unfold centreRadius
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by positivity)]
    congr 1
    calc
      (((2:ℝ)^(-t))^j)^d = (2:ℝ)^((-t)*(j:ℝ)*d) := by
        rw [Real.rpow_mul (by norm_num : (0:ℝ)≤2),
          Real.rpow_mul (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]
      _ = (2:ℝ)^((-t*d)*(j:ℝ)) := by congr 1; ring
      _ = _ := by rw [Real.rpow_mul (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]
  have he (w : ↥(intrinsicCentres j)) :
      Metric.ediam (centreInterval t j w.val)^d =
      ENNReal.ofReal ((2:ℝ)^d*((2:ℝ)^(-t*d))^j) := by
    rw [BD_centre_ediam,ENNReal.ofReal_rpow_of_nonneg (by unfold centreRadius; positivity) hd,hp]
  simp_rw [he]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hh : ((intrinsicCentres j).card:ℝ)*((2:ℝ)^d*((2:ℝ)^(-t*d))^j) ≤
      (C*(2:ℝ)^d)*((2:ℝ)^(δ+η-t*d))^j := by
    calc
      _ ≤ (C*((2:ℝ)^(δ+η))^j)*((2:ℝ)^d*((2:ℝ)^(-t*d))^j) :=
        mul_le_mul_of_nonneg_right (hcount j) (by positivity)
      _ = (C*(2:ℝ)^d)*(((2:ℝ)^(δ+η))^j*((2:ℝ)^(-t*d))^j) := by ring
      _ = _ := by
        rw [← mul_pow,← Real.rpow_add (by norm_num : (0:ℝ)<2)]
        simp only [sub_eq_add_neg,neg_mul]
  calc
    _ ≤ ENNReal.ofReal ((C*(2:ℝ)^d)*((2:ℝ)^(δ+η-t*d))^j) :=
      ENNReal.ofReal_le_ofReal hh
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C*(2:ℝ)^d),
        ENNReal.ofReal_pow (by positivity : 0 ≤ (2:ℝ)^(δ+η-t*d))]

theorem BD_INTRINSIC_UPPER_FROM_BFR_COUNT (A : CX_BFR_CANTOR_COUNT) :
    CX_BFR_INTRINSIC_UPPER := by
  intro t ht
  apply BD_le_ofReal_of_intermediate
  intro d hd
  have ht0 : 0 < t := by linarith
  have hd0 : 0 ≤ d := (lt_trans (div_pos BD_delta_pos_lt_one.1 ht0) hd).le
  have hsl : δ < t*d := by simpa [mul_comm] using (div_lt_iff₀ ht0).mp hd
  let η := (t*d-δ)/2
  have hη : 0 < η := by dsimp [η]; linarith
  have hslack : δ+η-t*d < 0 := by dsimp [η]; linarith
  obtain ⟨C,hC,hcount⟩ := A η hη
  let r : ℕ → ENNReal := fun j => ENNReal.ofReal (2*((2:ℝ)^(-t))^j)
  have hbase0 : 0 ≤ (2:ℝ)^(-t) := Real.rpow_nonneg (by norm_num) _
  have hbase1 : (2:ℝ)^(-t) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos ht0)
  have hr : Tendsto r atTop (𝓝 0) := by
    have hh := (summable_geometric_of_lt_one hbase0 hbase1).tendsto_atTop_zero.const_mul (2:ℝ)
    simpa [r] using ENNReal.tendsto_ofReal hh
  have hra : Antitone r := by
    apply antitone_nat_of_succ_le
    intro n
    apply ENNReal.ofReal_le_ofReal
    change 2*((2:ℝ)^(-t))^(n+1) ≤ 2*((2:ℝ)^(-t))^n
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hbase1.le (pow_nonneg hbase0 n))
      (by norm_num)
  let ρ := ENNReal.ofReal ((2:ℝ)^(δ+η-t*d))
  have hρ : ρ < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hslack)
  have hz : Measure.hausdorffMeasure d (intrinsicApproximation t) = 0 := by
    refine BD_geometric_tail_hausdorff_zero d (intrinsicApproximation t)
      (fun j (w : ↥(intrinsicCentres j)) => centreInterval t j w.val)
      r hr hra ?_ ?_ (ENNReal.ofReal (C*(2:ℝ)^d)) ρ ENNReal.ofReal_ne_top hρ ?_
    · intro j w
      exact le_of_eq (BD_centre_ediam t j w.val)
    · intro N
      exact BD_centre_tail_cover t (by linarith) N
    · intro j
      exact BD_centre_shell_cost t d η C hd0 hC hcount j
  let e : ℝ≥0 := ⟨d,hd0⟩
  have h := BD_dimH_le_from_null (intrinsicApproximation t) e hz
  rw [← ENNReal.ofReal_coe_nnreal] at h
  exact h

/-- Entire extrinsic counting arithmetic, no analytical conclusion. -/
def CX_EXTRINSIC_COUNT : Prop :=
  ∀ t : ℝ, 2 < t → SelectedCountAt cantorSetᶜ t

/-- Pure arithmetic conditional capstone: every input explicitly
certifies quantitative finite counts or cofinal arithmetic witnesses.
No Hausdorff dimension or analytical input is assumed. The three
arithmetic properties are not proved by this module. -/
theorem BD_REMOTE_FROM_ARITHMETIC_CX
    (I : CX_BFR_CANTOR_COUNT) (E : CX_EXTRINSIC_COUNT)
    (P : PrimeWindowArithmetic) : RemoteEndpoint :=
  BD_remote_from_approximation_dimensions BD_at_two
    (fun t ht => BD_upper_from_intrinsic_extrinsic t ht
      (BD_INTRINSIC_UPPER_FROM_BFR_COUNT I) (E t ht))
    (BD_PART_B_FROM_PRIME_WINDOW P)

/-- Localized literature version: only the uncovered arithmetic
ranges remain as explicit inputs, using the published near-critical
formula on the known range. -/
theorem BD_REMOTE_FROM_LITERATURE_ARITHMETIC_CX
    (ε : ℝ) (L : HeLiaoNearCritical ε) (U : HeLiaoNearCriticalUpper ε)
    (I : CX_BFR_CANTOR_COUNT) (E : ExtrinsicCountOutside ε)
    (P : MiddlePrimeWindowArithmetic ε) : RemoteEndpoint :=
  BD_remote_from_approximation_dimensions BD_at_two
    (BD_PART_A_FROM_CX_AND_EXTRINSIC ε U (BD_INTRINSIC_UPPER_FROM_BFR_COUNT I) E)
    (BD_PART_B_FROM_HELIAO_AND_PRIME_MIDDLE ε L P)

#print axioms BD_centre_tail_cover
#print axioms BD_centre_shell_cost
#print axioms BD_INTRINSIC_UPPER_FROM_BFR_COUNT
#print axioms BD_REMOTE_FROM_ARITHMETIC_CX
#print axioms BD_REMOTE_FROM_LITERATURE_ARITHMETIC_CX

end
end BugeaudDurand.ArithmeticCX
