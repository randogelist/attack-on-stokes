import NOWHERE_DENSE_SPECTRAL_SET.GrowingRadixBudget

/-! A genuinely mixed binary Paley--Hadamard finite spectral pair.
The two spatial slices have sizes 16 and 8, not 12 and 12. Their
24-site joint carrier is spectral. The graph label is not affine.
There is still a nontrivial translation stabilizer, and no claim of
an infinite nonperiodic hole-preserving tower. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 30000
noncomputable section

namespace NowhereDenseSpectralNative

open scoped BigOperators
open Complex Polynomial

def binaryWord {d : ℕ} (a : ℕ) : SwitchDigit d 2 :=
  fun i => ⟨(a / 2^i.val) % 2, Nat.mod_lt _ (by decide)⟩

def paleyCarrierCode : Fin 24 → ℕ :=
  ![0,245,453,304,907,894,1814,2019,1581,1752,1115,1198,183,66,366,411,732,553,1464,1357,881,900,738,535]

def paleySpectrumCode : Fin 24 → ℕ :=
  ![0,1,2,4,8,16,32,64,128,256,512,1023,1112,1176,1224,1232,1240,1241,1242,1244,1272,1496,1752,1831]

def paleyCarrier : Finset (GridIndex 11) :=
  prefixSites (Finset.univ.image (fun i => binaryWord (d := 11) (paleyCarrierCode i)))

def paleySpectrum : Finset (GridIndex 11) :=
  prefixSites (Finset.univ.image (fun i => binaryWord (d := 11) (paleySpectrumCode i)))

def paleyArow (i : Fin 24) : GridIndex 11 :=
  prefixDecode (binaryWord (d := 11) (paleyCarrierCode i))

def paleyLrow (i : Fin 24) : GridIndex 11 :=
  prefixDecode (binaryWord (d := 11) (paleySpectrumCode i))

theorem NDS_paley_cards : paleyCarrier.card = 24 ∧ paleySpectrum.card = 24 := by decide

/-- All 552 off-diagonal Walsh entries have exactly 12 of each residue. -/
theorem NDS_paley_histogram :
    ∀ i j : Fin 24, i ≠ j → ∀ r : Fin 2,
      (paleyCarrier.filter (fun a =>
        gridExponent 2 a (paleyLrow i) (paleyLrow j) % 2 = r.val)).card = 12 := by decide

theorem NDS_binary_mask_zero_of_hist {d : ℕ} (A : Finset (GridIndex d)) (l l' : GridIndex d)
    (hh : ∀ r : Fin 2,
      (A.filter (fun a => gridExponent 2 a l l' % 2 = r.val)).card = 12) :
    Polynomial.aeval (gridRoot 2) (gridMask 2 A l l') = 0 := by
  let z := gridRoot 2
  have hp : IsPrimitiveRoot z 2 := Complex.isPrimitiveRoot_exp 2 (by decide)
  have hz : z ≠ 1 := by
    intro he
    have h := hp.dvd_of_pow_eq_one 1 (by simp [he])
    norm_num at h
  have hsum : (∑ r : Fin 2, z^r.val) = 0 := by
    have hg := geom_sum_mul z 2
    rw [hp.pow_eq_one,sub_self,Finset.sum_range (n := 2) (fun n => z^n)] at hg
    exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hz)
  let f (a : GridIndex d) : Fin 2 :=
    ⟨gridExponent 2 a l l' % 2,Nat.mod_lt _ (by decide)⟩
  have hmod (a : GridIndex d) : z ^ gridExponent 2 a l l' = z ^ (f a).val := by
    change z ^ gridExponent 2 a l l' = z ^ (gridExponent 2 a l l' % 2)
    conv_lhs => rw [← Nat.mod_add_div (gridExponent 2 a l l') 2]
    rw [pow_add,pow_mul,hp.pow_eq_one,one_pow,mul_one]
  have hfiber (r : Fin 2) :
      (A.filter (fun a => f a = r)).card = 12 := by
    have he : A.filter (fun a => f a = r) =
        A.filter (fun a => gridExponent 2 a l l' % 2 = r.val) := by
      ext a
      simp [Finset.mem_filter,f,Fin.ext_iff]
    rw [he]
    exact hh r
  change Polynomial.aeval z (gridMask 2 A l l') = 0
  unfold gridMask
  rw [map_sum]
  simp only [map_pow,Polynomial.aeval_X,hmod]
  rw [← Finset.sum_fiberwise_of_maps_to (g := f)
    (fun _ _ => Finset.mem_univ _)]
  have hs (r : Fin 2) :
      (∑ a ∈ A.filter (fun a => f a = r), z^(f a).val) =
        (12 : ℂ)*z^r.val := by
    calc
      _ = ∑ _a ∈ A.filter (fun a => f a = r), z^r.val := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [(Finset.mem_filter.mp ha).2]
      _ = _ := by simp [hfiber r,nsmul_eq_mul]
  simp_rw [hs]
  rw [← Finset.mul_sum,hsum,mul_zero]

/-- Concrete joint finite spectrality in the group Z_2^11. -/
theorem NDS_paley_mixed_spectral : gridCyclotomicPair 2 paleyCarrier paleySpectrum := by
  refine ⟨by decide,?_,?_,by rw [NDS_paley_cards.1]; decide,
    NDS_paley_cards.1.trans NDS_paley_cards.2.symm,?_⟩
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
    have hp : IsPrimitiveRoot (gridRoot 2) 2 := Complex.isPrimitiveRoot_exp 2 (by decide)
    rw [cyclotomic_eq_minpoly_rat hp (by decide),minpoly.dvd_iff]
    apply NDS_binary_mask_zero_of_hist
    exact NDS_paley_histogram i j (fun h => hne (by rw [h]))

/-- The extra spatial coordinate actually has unequal populations. -/
theorem NDS_paley_mixed_slice_sizes :
    (paleyCarrier.filter (fun a => a (10 : Fin 11) = 0)).card = 16 ∧
    (paleyCarrier.filter (fun a => a (10 : Fin 11) = 1)).card = 8 := by decide

/-- The two projected frequency sets are disjoint. -/
theorem NDS_paley_spectral_split :
    ∀ i j : Fin 12,
      paleySpectrumCode ⟨i.val,by omega⟩ % 1024 ≠
        paleySpectrumCode ⟨j.val+12,by omega⟩ % 1024 := by decide

/-- Six concrete graph points already reject every affine Boolean
label on the ten-dimensional base. -/
def paleyAffineWitness : Fin 6 → ℕ := ![245,553,900,453,907,790]
def paleyAffineLabel : Fin 6 → ℕ := ![0,0,0,0,0,1]

def binaryAffineLabel (u : Fin 1024) (b : Fin 2) (a : ℕ) : ℕ :=
  (b.val + ∑ i : Fin 10, ((u.val / 2^i.val) % 2) * ((a / 2^i.val) % 2)) % 2

theorem NDS_paley_affine_witness_mem :
    ∀ k : Fin 6,
      prefixDecode (binaryWord (d := 11)
        (paleyAffineWitness k + 1024*paleyAffineLabel k)) ∈ paleyCarrier := by decide

theorem NDS_paley_no_affine_label :
    ∀ u : Fin 1024, ∀ b : Fin 2, ∃ k : Fin 6,
      binaryAffineLabel u b (paleyAffineWitness k) ≠ paleyAffineLabel k := by decide

theorem NDS_paley_card_nondivides : ¬ paleyCarrier.card ∣ 2^11 := by decide

#print axioms NDS_paley_mixed_spectral
#print axioms NDS_paley_mixed_slice_sizes
#print axioms NDS_paley_spectral_split
#print axioms NDS_paley_affine_witness_mem
#print axioms NDS_paley_no_affine_label
#print axioms NDS_paley_card_nondivides

end NowhereDenseSpectralNative
