import NOWHERE_DENSE_SPECTRAL_SET.PaleyTradeRectangle

/-! Six common spectra with empty intersection. The binary coordinate
change sends axis 245 to coordinate zero, so cross-spectrum
orthogonality is needed and certified whenever the first coordinate
differs. This is finite compatibility data for an axis-dependent
high-digit spectral lift, not proof of persistent holes. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 30000
noncomputable section

namespace NowhereDenseSpectralNative

open scoped BigOperators
open Complex Polynomial

def axisCarrierCode : Fin 2 → Fin 24 → ℕ :=
  ![![0,1,305,304,895,894,1814,1815,1753,1752,1199,1198,67,66,366,367,732,733,1464,1465,901,900,738,739],
    ![1,304,895,894,1815,1752,1198,66,366,367,732,733,1464,1465,901,900,738,739,189,715,772,1042,1105,1315]]
def axisSpectrumCode : Fin 6 → Fin 24 → ℕ :=
  ![![0,1,2,5,8,17,33,65,129,256,512,1022,1112,1176,1224,1233,1241,1240,1243,1244,1272,1497,1753,1831],
    ![0,1,2,5,17,33,65,129,1022,1112,1224,1233,1241,1243,1272,1497,1753,1831,780,840,844,1428,1684,1948],
    ![0,1,2,8,65,129,256,512,1022,1112,1176,1224,1241,1240,1244,1272,1497,1753,63,963,969,1801,1821,1849],
    ![0,2,5,8,17,33,256,512,1022,1112,1176,1224,1233,1240,1243,1244,1272,1831,449,705,961,1817,1881,1945],
    ![1,2,5,8,17,33,65,129,512,1224,1233,1241,1240,1243,1244,1497,1753,1831,574,606,670,1336,1734,1990],
    ![0,1,5,8,17,33,65,129,512,1022,1112,1233,1241,1243,1272,1497,1753,1831,86,340,1418,1422,1438,1486]]

def axisArow (u : Fin 2) (i : Fin 24) : GridIndex 11 :=
  prefixDecode (binaryWord (d := 11) (axisCarrierCode u i))
def axisLrow (s : Fin 6) (i : Fin 24) : GridIndex 11 :=
  prefixDecode (binaryWord (d := 11) (axisSpectrumCode s i))

def axisCarrier (u : Fin 2) : Finset (GridIndex 11) :=
  Finset.univ.image (axisArow u)
def axisSpectrum (s : Fin 6) : Finset (GridIndex 11) :=
  Finset.univ.image (axisLrow s)

/-- Bitset of the 580 required nonzero Walsh differences. -/
def axisZeroMask : ℕ := 260367468132118875355590114654867383981672259783448466807428760005122576544218987104305084187912365450511890384338001338528763152378541766329554987664374048891720418749389124645479089247832374935764779704993166440992246894334357143444103535668350317614992628174998536242499433528394781252496386297399860634319492848833730200070001032102674254371498380791158557407835471686858490864700021969116049680728998559560136540978682310663993709243394407468337790530513266276508029769060111999714039559483293371187044648432572415834064057018385903381330851158950561022562939784163799136210069496763299244612571854101982947262

theorem NDS_axis_cards :
    (∀ u : Fin 2, (axisCarrier u).card = 24) ∧
    (∀ s : Fin 6, (axisSpectrum s).card = 24) := by decide

theorem NDS_axis_A_inj :
    ∀ u : Fin 2, ∀ i j : Fin 24, axisArow u i = axisArow u j → i = j := by decide

theorem NDS_axis_L_bounds : ∀ s : Fin 6, ∀ i : Fin 24, axisSpectrumCode s i < 2048 := by decide

theorem NDS_binaryWord_xor (x y : ℕ) {d : ℕ} (i : Fin d) :
    (binaryWord (d := d) (Nat.xor x y) i).val =
      ((binaryWord (d := d) x i).val + (binaryWord (d := d) y i).val) % 2 := by
  change (Nat.xor x y / 2^i.val) % 2 =
    ((x / 2^i.val) % 2 + (y / 2^i.val) % 2) % 2
  rw [Nat.xor_div_two_pow]
  have h := Nat.xor_mod_two_pow (a := x/2^i.val) (b := y/2^i.val) (n := 1)
  norm_num at h
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one (x/2^i.val) with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one (y/2^i.val) with hy | hy <;>
    rw [hx,hy] <;> decide

private theorem sum_mod2_congr {I : Type} (S : Finset I) (f g : I → ℕ)
    (h : ∀ i ∈ S, f i % 2 = g i % 2) :
    (∑ i ∈ S, f i) % 2 = (∑ i ∈ S, g i) % 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha,Nat.add_mod (f a),Nat.add_mod (g a)]
    rw [h a (Finset.mem_insert_self _ _),ih (fun i hi => h i (Finset.mem_insert_of_mem hi))]

/-- Difference exponents modulo two are governed by a single bitwise
XOR code. This permits testing each required difference just once. -/
theorem NDS_binary_gridExponent_xor {d : ℕ} (a : GridIndex d) (x y : ℕ) :
    gridExponent 2 a (prefixDecode (binaryWord (d := d) x))
      (prefixDecode (binaryWord (d := d) y)) % 2 =
    gridExponent 2 a (prefixDecode (binaryWord (d := d) (Nat.xor x y)))
      (fun _ => 0) % 2 := by
  unfold gridExponent
  apply sum_mod2_congr
  intro i _
  let l := (binaryWord (d := d) x i).val
  let l' := (binaryWord (d := d) y i).val
  let z := (binaryWord (d := d) (Nat.xor x y) i).val
  change ((l+2-l')*a i)%2 = ((z+2-0)*a i)%2
  have hl : l < 2 := (binaryWord x i).isLt
  have hl' : l' < 2 := (binaryWord y i).isLt
  have hz : z = (l+l')%2 := NDS_binaryWord_xor x y i
  have he : (l+2-l')%2 = (z+2-0)%2 := by omega
  rw [Nat.mul_mod (l+2-l'),Nat.mul_mod (z+2-0),he]

/-- All within-spectrum distinct frequency differences and all
cross-spectrum differences with unequal axis bit are in the mask. -/
theorem NDS_axis_zero_mask_mem :
    ∀ s t : Fin 6, ∀ i j : Fin 24,
      ((s = t ∧ i ≠ j) ∨
        (axisSpectrumCode s i)%2 ≠ (axisSpectrumCode t j)%2) →
      axisZeroMask.testBit (Nat.xor (axisSpectrumCode s i) (axisSpectrumCode t j)) = true := by decide

/-- 580 distinct Walsh difference tests, rather than a quadratic
recomputation for each pair of spectra. -/
theorem NDS_axis_mask_hist :
    ∀ v : Fin 2048, axisZeroMask.testBit v.val = true →
      ∀ u : Fin 2, ∀ r : Fin 2,
      (Finset.univ.filter (fun k : Fin 24 =>
          gridExponent 2 (axisArow u k)
            (prefixDecode (binaryWord (d := 11) v.val)) (fun _ => 0) % 2 = r.val)).card = 12 := by decide

theorem NDS_axis_histogram (u : Fin 2) (s t : Fin 6) (i j : Fin 24)
    (h : (s = t ∧ i ≠ j) ∨
      (axisSpectrumCode s i)%2 ≠ (axisSpectrumCode t j)%2) (r : Fin 2) :
    ((axisCarrier u).filter (fun a =>
        gridExponent 2 a (axisLrow s i) (axisLrow t j) % 2 = r.val)).card = 12 := by
  let x := axisSpectrumCode s i
  let y := axisSpectrumCode t j
  let v : Fin 2048 := ⟨Nat.xor x y, Nat.xor_lt_two_pow
    (n := 11) (NDS_axis_L_bounds s i) (NDS_axis_L_bounds t j)⟩
  let P (a : GridIndex 11) :=
    gridExponent 2 a (axisLrow s i) (axisLrow t j) % 2 = r.val
  change ((axisCarrier u).filter P).card = 12
  have he : (axisCarrier u).filter P =
      (Finset.univ.filter (fun k => P (axisArow u k))).image (axisArow u) := by
    ext a
    simp only [axisCarrier,Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨k,rfl⟩,h⟩; exact ⟨k,h,rfl⟩
    · rintro ⟨k,h,rfl⟩; exact ⟨⟨k,rfl⟩,h⟩
  have hinj : Function.Injective (axisArow u) :=
    fun a b hh => NDS_axis_A_inj u a b hh
  rw [he,Finset.card_image_of_injOn hinj.injOn]
  simp only [P,axisLrow,NDS_binary_gridExponent_xor]
  exact NDS_axis_mask_hist v (NDS_axis_zero_mask_mem s t i j h) u r

/-- Each carrier admits all six common spectra. -/
theorem NDS_axis_family_spectral (u : Fin 2) (s : Fin 6) :
    gridCyclotomicPair 2 (axisCarrier u) (axisSpectrum s) := by
  have hc := NDS_axis_cards.1 u
  have hl := NDS_axis_cards.2 s
  refine ⟨by decide,?_,?_,by rw [hc]; decide,hc.trans hl.symm,?_⟩
  · intro a ha i
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
    exact (binaryWord (d := 11) (axisCarrierCode u b) i).isLt
  · intro a ha i
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
    exact (binaryWord (d := 11) (axisSpectrumCode s b) i).isLt
  · intro l hl' l' hL' hne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hl'
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hL'
    have hp : IsPrimitiveRoot (gridRoot 2) 2 := Complex.isPrimitiveRoot_exp 2 (by decide)
    rw [cyclotomic_eq_minpoly_rat hp (by decide),minpoly.dvd_iff]
    apply NDS_binary_mask_zero_of_hist
    exact NDS_axis_histogram u s s i j (Or.inl ⟨rfl,fun h => hne (by rw [h])⟩)

/-- Cross-spectrum pairs with different first bit have zero Fourier
entry for either carrier. Same-first-bit pairs are unconstrained. -/
theorem NDS_axis_cross_zero (u : Fin 2) (s t : Fin 6)
    (l l' : GridIndex 11) (hl : l ∈ axisSpectrum s) (hl' : l' ∈ axisSpectrum t)
    (hne : l 0 ≠ l' 0) :
    cyclotomic 2 ℚ ∣ gridMask 2 (axisCarrier u) l l' := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hl'
  have h : (axisSpectrumCode s i)%2 ≠ (axisSpectrumCode t j)%2 := by
    simpa [axisLrow,prefixDecode,binaryWord] using hne
  have hp : IsPrimitiveRoot (gridRoot 2) 2 := Complex.isPrimitiveRoot_exp 2 (by decide)
  rw [cyclotomic_eq_minpoly_rat hp (by decide),minpoly.dvd_iff]
  apply NDS_binary_mask_zero_of_hist
  exact NDS_axis_histogram u s t i j (Or.inr h)

theorem NDS_axis_no_common_index :
    ∀ i : Fin 24, ∃ s : Fin 6, axisLrow 0 i ∉ axisSpectrum s := by decide

/-- No base frequency is shared by all six spectra. -/
theorem NDS_axis_empty_intersection (l : GridIndex 11) :
    ∃ s : Fin 6, l ∉ axisSpectrum s := by
  by_cases h : l ∈ axisSpectrum 0
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact NDS_axis_no_common_index i
  · exact ⟨0,h⟩

#print axioms NDS_binary_gridExponent_xor
#print axioms NDS_axis_histogram
#print axioms NDS_axis_family_spectral
#print axioms NDS_axis_cross_zero
#print axioms NDS_axis_empty_intersection

end NowhereDenseSpectralNative
