import NOWHERE_DENSE_SPECTRAL_SET.IntegerCausalCorrection

/-! Exact seven-variable ternary repair. The original 31 affine rows,
not only their reduced pivots, are checked. The fixed two occupied
sites and one missing site describe a restricted finite search,
not the all-depth arithmetic carrier. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
noncomputable section

namespace NowhereDenseSpectralNative

open scoped BigOperators
open Complex Polynomial

def repairFree : Fin 7 → SeedPoint :=
  ![![0,0,1,0],![0,0,0,1],![2,2,2,2],![1,2,0,0],
    ![1,0,2,0],![2,1,1,1],![1,0,0,2]]

def repairKnown : Fin 2 → SeedPoint := ![![0,0,0,0],![1,0,0,0]]

def repairCoeff (i j : Fin 6) (r : Fin 2) (a : SeedPoint) : ℤ :=
  (if gridExponent 3 (prefixDecode a) (prefixDecode (seedLrow i))
    (prefixDecode (seedLrow j)) % 3 = r.val then 1 else 0) -
  (if gridExponent 3 (prefixDecode a) (prefixDecode (seedLrow i))
    (prefixDecode (seedLrow j)) % 3 = 2 then 1 else 0)

def repairRow (i j : Fin 6) (r : Fin 2) (k : Fin 7) : ℤ :=
  repairCoeff i j r (repairFree k)

def repairRhs (i j : Fin 6) (r : Fin 2) : ℤ :=
  -repairCoeff i j r (repairKnown 0) - repairCoeff i j r (repairKnown 1)

def repairFeasible (x : Fin 7 → ℤ) : Prop :=
  (∑ k, x k) = 4 ∧
  ∀ i j : Fin 6, i < j → ∀ r : Fin 2,
    (∑ k, repairRow i j r k * x k) = repairRhs i j r

def repairSolution : Fin 7 → ℤ := ![0,0,0,1,1,1,1]

/-- Six independent exact spectral rows plus the mass equation. -/
theorem NDS_repair_pivot1 : (∀ k, repairRow 0 1 0 k = (![-1,0,0,0,0,-1,-1] : Fin 7 → ℤ) k)
    ∧ repairRhs 0 1 0 = -2 := by decide
theorem NDS_repair_pivot2 : (∀ k, repairRow 0 2 0 k = (![0,0,-1,-1,0,1,0] : Fin 7 → ℤ) k)
    ∧ repairRhs 0 2 0 = 0 := by decide
theorem NDS_repair_pivot3 : (∀ k, repairRow 0 4 0 k = (![-1,1,-1,1,-1,-1,0] : Fin 7 → ℤ) k)
    ∧ repairRhs 0 4 0 = -1 := by decide
theorem NDS_repair_pivot4 : (∀ k, repairRow 0 2 1 k = (![1,1,-1,-1,1,0,1] : Fin 7 → ℤ) k)
    ∧ repairRhs 0 2 1 = 1 := by decide
theorem NDS_repair_pivot5 : (∀ k, repairRow 0 4 1 k = (![-1,0,-1,0,-1,-1,1] : Fin 7 → ℤ) k)
    ∧ repairRhs 0 4 1 = -1 := by decide
theorem NDS_repair_pivot6 : (∀ k, repairRow 2 4 1 k = (![1,-1,0,1,1,-1,0] : Fin 7 → ℤ) k)
    ∧ repairRhs 2 4 1 = 1 := by decide

/-- All 31 original rows admit precisely this integer vector.
Boolean restrictions are unnecessary for uniqueness in this example. -/
theorem NDS_repair_unique (x : Fin 7 → ℤ) :
    repairFeasible x ↔ x = repairSolution := by
  constructor
  · intro hx
    have h0 := hx.1
    have h1 := hx.2 0 1 (by decide) 0
    have h2 := hx.2 0 2 (by decide) 0
    have h3 := hx.2 0 4 (by decide) 0
    have h4 := hx.2 0 2 (by decide) 1
    have h5 := hx.2 0 4 (by decide) 1
    have h6 := hx.2 2 4 (by decide) 1
    simp only [NDS_repair_pivot1.1,NDS_repair_pivot1.2] at h1
    simp only [NDS_repair_pivot2.1,NDS_repair_pivot2.2] at h2
    simp only [NDS_repair_pivot3.1,NDS_repair_pivot3.2] at h3
    simp only [NDS_repair_pivot4.1,NDS_repair_pivot4.2] at h4
    simp only [NDS_repair_pivot5.1,NDS_repair_pivot5.2] at h5
    simp only [NDS_repair_pivot6.1,NDS_repair_pivot6.2] at h6
    simp [Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5 h6
    have hcoord0 : x 0 = 0 := by omega
    have hcoord1 : x 1 = 0 := by omega
    have hcoord2 : x 2 = 0 := by omega
    have hcoord3 : x 3 = 1 := by omega
    have hcoord4 : x 4 = 1 := by omega
    have hcoord5 : x 5 = 1 := by omega
    have hcoord6 : x 6 = 1 := by omega
    funext k
    fin_cases k <;> simp [repairSolution,hcoord0,hcoord1,hcoord2,hcoord3,hcoord4,hcoord5,hcoord6]
  · intro hx
    subst x
    unfold repairFeasible
    decide

/-- Normalized reversed elimination, with exactly the GGH causal
solver's integral triangular structure. -/
def repairH : Fin 7 → Fin 7 → ℤ :=
  ![![0,0,0,0,0,0,0],
    ![1,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0],
    ![-2,2,2,0,0,0,0],
    ![-1,0,1,0,0,0,0],
    ![-1,-1,0,0,-1,0,0],
    ![-1,-1,-1,-1,-1,-1,0]]

def repairB : Fin 7 → ℤ := ![1,0,1,-1,0,2,4]
def repairReverse : Fin 7 → ℤ := ![1,1,1,1,0,0,0]

theorem NDS_repair_strict : gghStrictCausal repairH := by unfold gghStrictCausal; decide

theorem NDS_repair_ggh :
    gghIntegerSolution repairH repairB = repairReverse := by
  apply NDS_ggh_unique repairH repairB repairReverse NDS_repair_strict
  decide

/-- Actual six-point new carrier, including the two retained sites. -/
def repairCarrierRow : Fin 6 → SeedPoint :=
  ![![0,0,0,0],![1,0,0,0],![1,2,0,0],![1,0,2,0],![2,1,1,1],![1,0,0,2]]

def repairTernary : Finset SeedPoint := Finset.univ.image repairCarrierRow
def repairCarrier : Finset (GridIndex 4) := prefixSites repairTernary

theorem NDS_repair_histogram :
    ∀ i j : Fin 6, i ≠ j → ∀ r : Fin 3,
      (repairCarrier.filter (fun a =>
        gridExponent 3 a (prefixDecode (seedLrow i))
          (prefixDecode (seedLrow j)) % 3 = r.val)).card = 2 := by decide

theorem NDS_repair_keeps_hole :
    prefixDecode (![0,1,0,0] : SeedPoint) ∉ repairCarrier := by decide

theorem NDS_repair_overlap : (seedA ∩ repairCarrier).card = 2 := by decide

/-- Generic version of the native seed Fourier calculation. -/
theorem NDS_ternary_mask_zero_of_hist (A : Finset (GridIndex 4)) (l l' : GridIndex 4)
    (hh : ∀ r : Fin 3,
      (A.filter (fun a => gridExponent 3 a l l' % 3 = r.val)).card = 2) :
    Polynomial.aeval (gridRoot 3) (gridMask 3 A l l') = 0 := by
  let z := gridRoot 3
  have hp : IsPrimitiveRoot z 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have hz : z ≠ 1 := by
    intro he
    have h := hp.dvd_of_pow_eq_one 1 (by simp [he])
    norm_num at h
  have hsum : (∑ r : Fin 3, z^r.val) = 0 := by
    have hg := geom_sum_mul z 3
    rw [hp.pow_eq_one,sub_self,Finset.sum_range (n := 3) (fun n => z^n)] at hg
    exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hz)
  let f (a : GridIndex 4) : Fin 3 :=
    ⟨gridExponent 3 a l l' % 3,Nat.mod_lt _ (by decide)⟩
  have hmod (a : GridIndex 4) : z ^ gridExponent 3 a l l' = z ^ (f a).val := by
    change z ^ gridExponent 3 a l l' = z ^ (gridExponent 3 a l l' % 3)
    conv_lhs => rw [← Nat.mod_add_div (gridExponent 3 a l l') 3]
    rw [pow_add,pow_mul,hp.pow_eq_one,one_pow,mul_one]
  have hfiber (r : Fin 3) :
      (A.filter (fun a => f a = r)).card = 2 := by
    have he : A.filter (fun a => f a = r) =
        A.filter (fun a => gridExponent 3 a l l' % 3 = r.val) := by
      ext a
      simp [Finset.mem_filter,f,Fin.ext_iff]
    rw [he]
    exact hh r
  change Polynomial.aeval z (gridMask 3 A l l') = 0
  unfold gridMask
  rw [map_sum]
  simp only [map_pow,Polynomial.aeval_X,hmod]
  rw [← Finset.sum_fiberwise_of_maps_to (g := f)
    (fun _ _ => Finset.mem_univ _)]
  have hs (r : Fin 3) :
      (∑ a ∈ A.filter (fun a => f a = r), z^(f a).val) =
        (2 : ℂ)*z^r.val := by
    calc
      _ = ∑ _a ∈ A.filter (fun a => f a = r), z^r.val := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [(Finset.mem_filter.mp ha).2]
      _ = _ := by simp [hfiber r,nsmul_eq_mul]
  simp_rw [hs]
  rw [← Finset.mul_sum,hsum,mul_zero]

theorem NDS_repair_cyclotomic_pair : gridCyclotomicPair 3 repairCarrier seedL := by
  have hc : repairCarrier.card = 6 := by decide
  refine ⟨by decide,?_,?_,by rw [hc]; decide,hc.trans NDS_seedL_card.symm,?_⟩
  · intro a ha i
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
    exact (b i).isLt
  · intro a ha i
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
    exact (b i).isLt
  · intro l hl l' hl' hne
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hl'
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    have hp : IsPrimitiveRoot (gridRoot 3) 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
    rw [cyclotomic_eq_minpoly_rat hp (by decide),minpoly.dvd_iff]
    apply NDS_ternary_mask_zero_of_hist
    exact NDS_repair_histogram i j (fun h => hne (by rw [h]))

#print axioms NDS_repair_unique
#print axioms NDS_repair_ggh
#print axioms NDS_repair_histogram
#print axioms NDS_repair_keeps_hole
#print axioms NDS_repair_overlap
#print axioms NDS_repair_cyclotomic_pair

end NowhereDenseSpectralNative
