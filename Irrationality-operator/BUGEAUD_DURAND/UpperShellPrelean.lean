import BUGEAUD_DURAND.BoundaryPrelean
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.BinaryRec

/-! Exact dyadic reduced-witness shell and ternary cover.
The only remaining quantity is the finite total hit count.
Source-only PreLean; no arithmetic count bound is assumed here. -/
namespace BugeaudDurand.UpperShell

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
open OMA.S_bugeaud_durand_cantor_irrationality_exponents
open BugeaudDurand.Prefix BugeaudDurand.Cover BugeaudDurand.Grid
open BugeaudDurand.IntrinsicMeasure BugeaudDurand.Boundary

noncomputable section

def shellQ (j : ℕ) : ℕ := 2^j

def shellDepth (t : ℝ) (j : ℕ) : ℕ := Nat.floor (t*(j:ℝ)*δ)

theorem BD_shellQ_pos (j : ℕ) : 0 < shellQ j := by unfold shellQ; positivity

theorem BD_shellQ_succ (j : ℕ) : shellQ (j+1) = 2*shellQ j := by
  simp [shellQ,pow_succ,mul_comm]

theorem BD_shellQ_strict : StrictMono shellQ := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [BD_shellQ_succ]
  have h := BD_shellQ_pos j
  omega

theorem BD_shellQ_large (j : ℕ) : j+1 ≤ shellQ j := by
  induction j with
  | zero => norm_num [shellQ]
  | succ j ih =>
    rw [BD_shellQ_succ]
    omega

/-- Every positive integer lies in a unique dyadic shell. Existence
uses only a least integer threshold, not a prime-counting theorem. -/
theorem BD_shell_exists (q : ℕ) (hq : 0 < q) :
    ∃ j, shellQ j ≤ q ∧ q < 2*shellQ j := by
  have hex : ∃ j, q < shellQ (j+1) :=
    ⟨q,by have hh := BD_shellQ_large (q+1); omega⟩
  let j := Nat.find hex
  refine ⟨j,?_,?_⟩
  · cases hj : j with
    | zero => simpa [shellQ] using (Nat.succ_le_of_lt hq)
    | succ k =>
      have hk : k < Nat.find hex := by change k < j; rw [hj]; omega
      have hh := Nat.find_min hex hk
      exact le_of_not_gt (by simpa [hj] using hh)
  · rw [← BD_shellQ_succ]
    exact Nat.find_spec hex

theorem BD_shell_index_ge {q j N : ℕ} (hN : shellQ N ≤ q)
    (hj : q < 2*shellQ j) : N ≤ j := by
  by_contra hn
  have hlt : j < N := lt_of_not_ge hn
  have hle := BD_shellQ_strict.monotone (Nat.succ_le_of_lt hlt)
  rw [BD_shellQ_succ] at hle
  exact (not_lt_of_ge (hle.trans hN)) hj

theorem BD_delta_log : δ*Real.log 3 = Real.log 2 := by
  unfold δ
  exact div_mul_cancel₀ _ (ne_of_gt (Real.log_pos (by norm_num)))

theorem BD_shell_power_identity (t : ℝ) (j : ℕ) :
    (3:ℝ)^(-(t*(j:ℝ)*δ)) = ((2:ℝ)^(-t))^j := by
  rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<3),
    Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  congr 1
  calc
    Real.log 3 * (-(t*(j:ℝ)*δ)) = -(t*(j:ℝ))*(δ*Real.log 3) := by ring
    _ = _ := by rw [BD_delta_log]; ring

theorem BD_shellQ_power (t : ℝ) (j : ℕ) :
    ((shellQ j:ℕ):ℝ)^(-t) = ((2:ℝ)^(-t))^j := by
  unfold shellQ
  push_cast
  calc
    _ = (2:ℝ)^((j:ℝ)*(-t)) := by
      rw [Real.rpow_mul (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]
    _ = _ := by
      rw [mul_comm (j:ℝ) (-t),Real.rpow_mul (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]

/-- Floor choice gives Q^-t <= 3^-m <= 3 Q^-t.
This numerical inequality is derived independently of WX-A2. -/
theorem BD_shell_radius (t : ℝ) (ht : 0 < t) (j : ℕ) :
    ((2:ℝ)^(-t))^j ≤ cylinderRadius (shellDepth t j) ∧
      cylinderRadius (shellDepth t j) ≤ 3*((2:ℝ)^(-t))^j := by
  have hn : 0 ≤ t*(j:ℝ)*δ :=
    mul_nonneg (mul_nonneg ht.le (Nat.cast_nonneg _)) BD_delta_pos_lt_one.1.le
  let m := shellDepth t j
  have hlo : (m:ℝ) ≤ t*(j:ℝ)*δ := Nat.floor_le hn
  have hhi : t*(j:ℝ)*δ < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have he : cylinderRadius m = (3:ℝ)^(-(m:ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ)≤3),Real.rpow_natCast,cylinderRadius]
  rw [← BD_shell_power_identity,he]
  refine ⟨Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith),?_⟩
  calc
    _ ≤ (3:ℝ)^(1-(t*(j:ℝ)*δ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = _ := by rw [sub_eq_add_neg,Real.rpow_add (by norm_num : (0:ℝ)<3),Real.rpow_one]

theorem BD_cantor_unit {x : ℝ} (hx : x ∈ cantorSet) : 0 ≤ x ∧ x ≤ 1 := by
  rw [cantorSet_eq_zero_two_ofDigits] at hx
  obtain ⟨d,hd,rfl⟩ := hx
  exact ⟨Real.ofDigits_nonneg d,Real.ofDigits_le_one d⟩

/-- The strict small-error bound forces the reduced numerator into [0,q].
No integer pair outside the native hitPairs alphabet is needed. -/
theorem BD_witness_num_bounds (x t : ℝ) (hx : x ∈ cantorSet) (ht : 1 ≤ t)
    (pq : ℤ × ℤ) (hpq : pq ∈ rationalWitnesses x t) :
    0 ≤ pq.1 ∧ pq.1 ≤ pq.2 := by
  obtain ⟨hx0,hx1⟩ := BD_cantor_unit hx
  obtain ⟨hq,hgcd,herr⟩ := hpq
  have hqR : (0:ℝ) < (pq.2:ℝ) := by exact_mod_cast hq
  have hq1I : (1:ℤ) ≤ pq.2 := by omega
  have hq1 : (1:ℝ) ≤ (pq.2:ℝ) := by exact_mod_cast hq1I
  have hpow : (pq.2:ℝ)^(-t) ≤ (pq.2:ℝ)^(-(1:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  rw [Real.rpow_neg_one] at hpow
  have he : (pq.2:ℝ)*x-(pq.1:ℝ) =
      (pq.2:ℝ)*(x-(pq.1:ℝ)/(pq.2:ℝ)) := by
    field_simp
    <;> ring
  have hsmall : |(pq.2:ℝ)*x-(pq.1:ℝ)| < 1 := by
    rw [he,abs_mul,abs_of_pos hqR]
    calc
      _ < (pq.2:ℝ)*(pq.2:ℝ)⁻¹ := mul_lt_mul_of_pos_left (herr.trans_le hpow) hqR
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hqR)
  have hlo := (abs_lt.mp hsmall).1
  have hhi := (abs_lt.mp hsmall).2
  constructor
  · by_contra hn
    have hh : pq.1 ≤ -1 := by omega
    have hhR : (pq.1:ℝ) ≤ -1 := by exact_mod_cast hh
    linarith [mul_nonneg hqR.le hx0]
  · by_contra hn
    have hh : pq.2+1 ≤ pq.1 := by omega
    have hhR : (pq.2:ℝ)+1 ≤ (pq.1:ℝ) := by exact_mod_cast hh
    linarith [mul_le_mul_of_nonneg_left hx1 hqR.le]

/-- Infinitely many witnesses force arbitrarily large denominators,
since (p,q) with 0<=p<=q<=L form a finite integer rectangle. -/
theorem BD_witness_unbounded (x t : ℝ) (ht : 1 ≤ t) (hx : x ∈ approximationSet t)
    (L : ℕ) : ∃ pq ∈ rationalWitnesses x t, (L:ℤ) ≤ pq.2 := by
  classical
  by_contra hn
  push_neg at hn
  let F : Finset (ℤ × ℤ) :=
    (Finset.Icc 0 (L:ℤ)).product (Finset.Icc 0 (L:ℤ))
  have hsub : rationalWitnesses x t ⊆ (F : Set (ℤ × ℤ)) := by
    intro pq hpq
    have hb := BD_witness_num_bounds x t hx.1 ht pq hpq
    have hq : pq.2 < (L:ℤ) := hn pq hpq
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hb.1,hb.2.trans hq.le⟩,
      Finset.mem_Icc.mpr ⟨hpq.1.le,hq.le⟩⟩
  exact hx.2.2 (F.finite_toSet.subset hsub)

def hitWords (t : ℝ) (j : ℕ) : Finset (Word (shellDepth t j)) := by
  classical
  exact Finset.univ.filter (fun w => 0 < hitMultiplicity (shellQ j) 2 w)

def totalHits (t : ℝ) (j : ℕ) : ℕ :=
  ∑ w : Word (shellDepth t j), hitMultiplicity (shellQ j) 2 w

theorem BD_hitWords_card_le (t : ℝ) (j : ℕ) :
    (hitWords t j).card ≤ totalHits t j := by
  classical
  calc
    _ = ∑ w ∈ hitWords t j, (1:ℕ) := by simp
    _ ≤ ∑ w ∈ hitWords t j, hitMultiplicity (shellQ j) 2 w := by
      apply Finset.sum_le_sum
      intro w hw
      exact (Finset.mem_filter.mp hw).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

/-- Route one actual remote witness at a dyadic denominator shell into
the exact native integer hit alphabet, with residual constant 2. -/
theorem BD_witness_to_hit (x t : ℝ) (ht : 1 ≤ t) (hx : x ∈ cantorSet)
    (pq : ℤ × ℤ) (hpq : pq ∈ rationalWitnesses x t)
    (j : ℕ) (hlo : (shellQ j:ℤ) ≤ pq.2) (hhi : pq.2 < ((2*shellQ j:ℕ):ℤ)) :
    ∃ w ∈ hitWords t j, x ∈ cylinderInterval w := by
  classical
  obtain ⟨w,hw⟩ := Set.mem_iUnion.mp (BD_cantor_prefix_cover (shellDepth t j) hx)
  let q := pq.2.toNat
  let p := pq.1.toNat
  have hb := BD_witness_num_bounds x t hx ht pq hpq
  have hqI : (q:ℤ) = pq.2 := Int.toNat_of_nonneg hpq.1.le
  have hpI : (p:ℤ) = pq.1 := Int.toNat_of_nonneg hb.1
  have hqlo : shellQ j ≤ q := by exact_mod_cast (hlo.trans_eq hqI.symm)
  have hqhi : q < 2*shellQ j := by
    rw [← hqI] at hhi
    exact_mod_cast hhi
  have hpqN : p ≤ q := by exact_mod_cast (show (p:ℤ) ≤ (q:ℤ) by rw [hpI,hqI]; exact hb.2)
  have hpqC : Nat.Coprime p q := by
    have h := hpq.2.1
    rw [← hpI,← hqI,Int.gcd_natCast_natCast] at h
    exact h
  have hqR : (0:ℝ) < q := by exact_mod_cast (BD_shellQ_pos j).trans_le hqlo
  have hQR : (0:ℝ) < shellQ j := by exact_mod_cast BD_shellQ_pos j
  have hqRlo : (shellQ j:ℝ) ≤ q := by exact_mod_cast hqlo
  have herr : |x-(p:ℝ)/(q:ℝ)| < (q:ℝ)^(-t) := by
    have h := hpq.2.2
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
  exact ⟨Finset.mem_univ _,Finset.card_pos.mpr ⟨(q,p),hmem⟩⟩

/-- Every point of the strict approximation set lies in some retained
cylinder beyond every prescribed shell index. -/
theorem BD_upper_tail_cover (t : ℝ) (ht : 1 ≤ t) (N : ℕ) :
    approximationSet t ⊆
      ⋃ i : Σ j : ℕ, ↥(hitWords t (N+j)), cylinderInterval i.2.val := by
  intro x hx
  obtain ⟨pq,hpq,hlarge⟩ := BD_witness_unbounded x t ht hx (shellQ N)
  let q := pq.2.toNat
  have hqI : (q:ℤ) = pq.2 := Int.toNat_of_nonneg hpq.1.le
  have hN : shellQ N ≤ q := by exact_mod_cast (hlarge.trans_eq hqI.symm)
  obtain ⟨j,hlo,hhi⟩ := BD_shell_exists q ((BD_shellQ_pos N).trans_le hN)
  have hj := BD_shell_index_ge hN hhi
  have hloI : (shellQ j:ℤ) ≤ pq.2 := by rw [← hqI]; exact_mod_cast hlo
  have hhiI : pq.2 < ((2*shellQ j:ℕ):ℤ) := by rw [← hqI]; exact_mod_cast hhi
  obtain ⟨w,hw,hxw⟩ := BD_witness_to_hit x t ht hx.1 pq hpq j hloI hhiI
  have hidx : N+(j-N)=j := Nat.add_sub_of_le hj
  have hex : ∃ w : ↥(hitWords t (N+(j-N))), x ∈ cylinderInterval w.val := by
    rw [hidx]
    exact ⟨⟨w,hw⟩,hxw⟩
  obtain ⟨v,hv⟩ := hex
  exact Set.mem_iUnion.mpr ⟨⟨j-N,v⟩,hv⟩

#print axioms BD_shell_radius
#print axioms BD_hitWords_card_le
#print axioms BD_witness_unbounded
#print axioms BD_witness_to_hit
#print axioms BD_upper_tail_cover

end
end BugeaudDurand.UpperShell
