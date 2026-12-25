import NOWHERE_DENSE_SPECTRAL_SET.FinitePrefixClosure
import Mathlib.Data.Matrix.Notation

/-! Exact ternary seed certificate and four coarse translations.
The seed is Matolcsi's six-point spectral non-tile in Z_3^4.
The finite translation certificate checks every nonzero multiplicity
combination of two moves, each used at most twice. It is not an
all-depth certificate. The finite computations use kernel decide,
not native_decide or added axioms. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
noncomputable section

namespace NowhereDenseSpectralNative

open scoped BigOperators
open Complex Polynomial

abbrev SeedPoint := SwitchDigit 4 3

def seedArow : Fin 6 → SeedPoint :=
  ![![0,0,0,0],![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1],![2,2,2,2]]

def seedLrow : Fin 6 → SeedPoint :=
  ![![0,0,0,0],![0,1,1,2],![1,0,2,2],![1,2,0,1],![2,2,1,0],![2,1,2,1]]

def seedATernary : Finset SeedPoint := Finset.univ.image seedArow
def seedLTernary : Finset SeedPoint := Finset.univ.image seedLrow

def seedA : Finset (GridIndex 4) := prefixSites seedATernary
def seedL : Finset (GridIndex 4) := prefixSites seedLTernary

theorem NDS_seedA_card : seedA.card = 6 := by decide
theorem NDS_seedL_card : seedL.card = 6 := by decide

def seedHist (l l' : GridIndex 4) (r : Fin 3) : ℕ :=
  (seedA.filter (fun a => gridExponent 3 a l l' % 3 = r.val)).card

/-- All 30 ordered off-diagonal rows have exactly two of every residue. -/
theorem NDS_seed_histogram :
    ∀ i j : Fin 6, i ≠ j → ∀ r : Fin 3,
      seedHist (prefixDecode (seedLrow i)) (prefixDecode (seedLrow j)) r = 2 := by
  decide

theorem NDS_seed_gridHist (l l' : GridIndex 4)
    (hl : l ∈ seedL) (hl' : l' ∈ seedL) (hne : l ≠ l') (r : Fin 3) :
    seedHist l l' r = 2 := by
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hl'
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
  exact NDS_seed_histogram i j (fun h => hne (by rw [h])) r

/-- The mask of the actual ternary seed is zero at the primitive root. -/
theorem NDS_seed_mask_zero (l l' : GridIndex 4) (hl : l ∈ seedL)
    (hl' : l' ∈ seedL) (hne : l ≠ l') :
    Polynomial.aeval (gridRoot 3) (gridMask 3 seedA l l') = 0 := by
  let z := gridRoot 3
  have hp : IsPrimitiveRoot z 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have hz : z ≠ 1 := by
    intro he
    have hh := hp.dvd_of_pow_eq_one 1 (by simp [he])
    norm_num at hh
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
      (seedA.filter (fun a => f a = r)).card = 2 := by
    have he : seedA.filter (fun a => f a = r) =
        seedA.filter (fun a => gridExponent 3 a l l' % 3 = r.val) := by
      ext a
      simp only [Finset.mem_filter]
      rfl
    rw [he]
    exact NDS_seed_gridHist l l' hl hl' hne r
  change Polynomial.aeval z (gridMask 3 seedA l l') = 0
  unfold gridMask
  rw [map_sum]
  simp only [map_pow,Polynomial.aeval_X,hmod]
  rw [← Finset.sum_fiberwise_of_maps_to (g := f)
    (fun _ _ => Finset.mem_univ _)]
  have hs (r : Fin 3) :
      (∑ a ∈ seedA.filter (fun a => f a = r), z^(f a).val) =
        (2 : ℂ)*z^r.val := by
    calc
      _ = ∑ _a ∈ seedA.filter (fun a => f a = r), z^r.val := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [(Finset.mem_filter.mp ha).2]
      _ = _ := by simp [hfiber r,nsmul_eq_mul]
  simp_rw [hs]
  rw [← Finset.mul_sum,hsum,mul_zero]

/-- Concrete spectral pair: exact rational polynomial criterion. -/
theorem NDS_seed_cyclotomic_pair : gridCyclotomicPair 3 seedA seedL := by
  refine ⟨by decide,?_,?_,by rw [NDS_seedA_card]; decide,
    NDS_seedA_card.trans NDS_seedL_card.symm,?_⟩
  · intro a ha i
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
    exact (b i).isLt
  · intro a ha i
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
    exact (b i).isLt
  · intro l hl l' hl' hne
    have hp : IsPrimitiveRoot (gridRoot 3) 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
    rw [cyclotomic_eq_minpoly_rat hp (by decide),minpoly.dvd_iff]
    exact NDS_seed_mask_zero l l' hl hl' hne

def seedMove1 : SeedPoint := ![1,1,0,0]
def seedMove2 : SeedPoint := ![1,0,2,1]

def seedShift (a : SeedPoint) (i j : Fin 3) : SeedPoint :=
  fun k => a k + i * seedMove1 k + j * seedMove2 k

/-- Two copies of each move are available. For any nonempty subset of
these four moves, the total translation sends the original seed to a
disjoint set. This checks only the coarse translation safety property. -/
theorem NDS_seed_four_move_safety :
    ∀ i j : Fin 3, i ≠ 0 ∨ j ≠ 0 →
      Disjoint seedATernary (seedATernary.image (fun a => seedShift a i j)) := by
  decide

#print axioms NDS_seedA_card
#print axioms NDS_seedL_card
#print axioms NDS_seed_histogram
#print axioms NDS_seed_mask_zero
#print axioms NDS_seed_cyclotomic_pair
#print axioms NDS_seed_four_move_safety

end NowhereDenseSpectralNative
