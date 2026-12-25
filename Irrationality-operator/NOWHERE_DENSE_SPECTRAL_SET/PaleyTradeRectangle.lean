import NOWHERE_DENSE_SPECTRAL_SET.BinaryMixedPaley

/-! Four-way compatible binary carrier/spectrum trade. Replacing six
sites on either side keeps all four exact spectral pairs. The new
carrier and spectrum have trivial finite XOR stabilizers. This is a
finite switching donor; periodic cubical lifting still has lattice
cosets, so this is not an all-depth persistent-hole assertion. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 30000
noncomputable section

namespace NowhereDenseSpectralNative

open scoped BigOperators
open Complex Polynomial

def paleyTradeCarrierCode : Fin 24 → ℕ :=
  ![245,304,907,894,2019,1752,1198,66,366,411,732,553,1464,1357,881,900,738,535,73,575,772,1042,1189,1495]

def paleyTradeSpectrumCode : Fin 24 → ℕ :=
  ![1,2,4,16,32,64,128,1112,1224,1232,1240,1241,1242,1244,1272,1496,1752,1831,247,1127,1135,1391,1647,1936]

def rectangleCarrierCode (u : Fin 2) (i : Fin 24) : ℕ :=
  if u = 0 then paleyCarrierCode i else paleyTradeCarrierCode i

def rectangleSpectrumCode (v : Fin 2) (i : Fin 24) : ℕ :=
  if v = 0 then paleySpectrumCode i else paleyTradeSpectrumCode i

def rectangleArow (u : Fin 2) (i : Fin 24) : GridIndex 11 :=
  prefixDecode (binaryWord (d := 11) (rectangleCarrierCode u i))

def rectangleLrow (v : Fin 2) (i : Fin 24) : GridIndex 11 :=
  prefixDecode (binaryWord (d := 11) (rectangleSpectrumCode v i))

def rectangleCarrier (u : Fin 2) : Finset (GridIndex 11) :=
  Finset.univ.image (rectangleArow u)

def rectangleSpectrum (v : Fin 2) : Finset (GridIndex 11) :=
  Finset.univ.image (rectangleLrow v)

theorem NDS_rectangle_cards :
    ∀ u : Fin 2, (rectangleCarrier u).card = 24 ∧ (rectangleSpectrum u).card = 24 := by decide

theorem NDS_rectangle_A_inj :
    ∀ u : Fin 2, ∀ i j : Fin 24, rectangleArow u i = rectangleArow u j → i = j := by decide

/-- All four exact Walsh matrices. Checking indexed rows avoids
recomputing the finite image of the carrier for every test. -/
theorem NDS_rectangle_histogram_index :
    ∀ u v : Fin 2, ∀ i j : Fin 24, i ≠ j → ∀ r : Fin 2,
      (Finset.univ.filter (fun k : Fin 24 =>
        gridExponent 2 (rectangleArow u k) (rectangleLrow v i)
          (rectangleLrow v j) % 2 = r.val)).card = 12 := by decide

theorem NDS_rectangle_histogram (u v : Fin 2) (i j : Fin 24)
    (hne : i ≠ j) (r : Fin 2) :
    ((rectangleCarrier u).filter (fun a =>
      gridExponent 2 a (rectangleLrow v i) (rectangleLrow v j) % 2 = r.val)).card = 12 := by
  let P (a : GridIndex 11) :=
    gridExponent 2 a (rectangleLrow v i) (rectangleLrow v j) % 2 = r.val
  change ((rectangleCarrier u).filter P).card = 12
  have he : (rectangleCarrier u).filter P =
      (Finset.univ.filter (fun k => P (rectangleArow u k))).image (rectangleArow u) := by
    ext a
    simp only [rectangleCarrier,Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨k,rfl⟩,h⟩
      exact ⟨k,h,rfl⟩
    · rintro ⟨k,h,rfl⟩
      exact ⟨⟨k,rfl⟩,h⟩
  have hinj : Function.Injective (rectangleArow u) :=
    fun a b h => NDS_rectangle_A_inj u a b h
  rw [he,Finset.card_image_of_injOn hinj.injOn]
  exact NDS_rectangle_histogram_index u v i j hne r

/-- Any of the two carriers works with either spectrum. -/
theorem NDS_rectangle_spectral (u v : Fin 2) :
    gridCyclotomicPair 2 (rectangleCarrier u) (rectangleSpectrum v) := by
  have hc := (NDS_rectangle_cards u).1
  have hl := (NDS_rectangle_cards v).2
  refine ⟨by decide,?_,?_,by rw [hc]; decide,hc.trans hl.symm,?_⟩
  · intro a ha i
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
    exact (binaryWord (d := 11) (rectangleCarrierCode u b) i).isLt
  · intro a ha i
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
    exact (binaryWord (d := 11) (rectangleSpectrumCode v b) i).isLt
  · intro l hl' l' hL' hne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hl'
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hL'
    have hp : IsPrimitiveRoot (gridRoot 2) 2 := Complex.isPrimitiveRoot_exp 2 (by decide)
    rw [cyclotomic_eq_minpoly_rat hp (by decide),minpoly.dvd_iff]
    apply NDS_binary_mask_zero_of_hist
    exact NDS_rectangle_histogram u v i j (fun h => hne (by rw [h]))

theorem NDS_rectangle_overlap :
    (rectangleCarrier 0 ∩ rectangleCarrier 1).card = 18 ∧
    (rectangleSpectrum 0 ∩ rectangleSpectrum 1).card = 18 := by decide

/-- Exact code-group stabilizer checks over all 2^11 translations. -/
theorem NDS_rectangle_carrier_no_period :
    ∀ t : Fin 2048, t.val ≠ 0 → ∃ i : Fin 24,
      Nat.xor (paleyTradeCarrierCode i) t.val ∉ Finset.univ.image paleyTradeCarrierCode := by decide

theorem NDS_rectangle_spectrum_no_period :
    ∀ t : Fin 2048, t.val ≠ 0 → ∃ i : Fin 24,
      Nat.xor (paleyTradeSpectrumCode i) t.val ∉ Finset.univ.image paleyTradeSpectrumCode := by decide

/-- Free choice of carrier in each digit fiber, with an independent
choice of either of the two common spectra. -/
theorem NDS_rectangle_fiber_switch (k : ℕ) (hk : 0 < k)
    (chooseA : SwitchDigit 11 k → Fin 2) (v : Fin 2) :
    gridCyclotomicPair (k*2)
      (switchCarrier (fun b => rectangleCarrier (chooseA b)))
      (switchSpectrum (k := k) 2 (rectangleSpectrum v)) :=
  NDS_gridCyclotomic_fiberSwitch (by decide) hk _ _
    (fun b => NDS_rectangle_spectral (chooseA b) v)

/-- Exact changed-fiber loss: precisely six sites per chosen new fiber.
The common core is arithmetic, not an estimate from a real norm. -/
theorem NDS_rectangle_common_card (k : ℕ) (hk : 0 < k)
    (chooseA : SwitchDigit 11 k → Fin 2) :
    (switchCommon (rectangleCarrier 0) (fun b => rectangleCarrier (chooseA b))).card +
      6 * (Finset.univ.filter (fun b => chooseA b = 1)).card = k^11 * 24 := by
  classical
  have h (b : SwitchDigit 11 k) :
      (rectangleCarrier 0 ∩ rectangleCarrier (chooseA b)).card +
      (if chooseA b = 1 then 6 else 0) = 24 := by
    have hc : chooseA b = 0 ∨ chooseA b = 1 := by
      exact (show ∀ t : Fin 2, t = 0 ∨ t = 1 from by decide) (chooseA b)
    rcases hc with he | he
    · simp [he,(NDS_rectangle_cards 0).1]
    · simp [he,NDS_rectangle_overlap.1]
  have hs : (∑ b : SwitchDigit 11 k,
      ((rectangleCarrier 0 ∩ rectangleCarrier (chooseA b)).card +
        (if chooseA b = 1 then 6 else 0))) = ∑ _b : SwitchDigit 11 k, 24 :=
    Finset.sum_congr rfl (fun b _ => h b)
  rw [Finset.sum_add_distrib] at hs
  have hcount : (∑ b : SwitchDigit 11 k, if chooseA b = 1 then 6 else 0) =
      6 * (Finset.univ.filter (fun b => chooseA b = 1)).card := by
    rw [← Finset.sum_filter]
    simp [Nat.mul_comm]
  rw [hcount] at hs
  rw [switchCommon,NDS_switchCard_sum hk]
  simpa [Fintype.card_pi] using hs

#print axioms NDS_rectangle_histogram
#print axioms NDS_rectangle_spectral
#print axioms NDS_rectangle_overlap
#print axioms NDS_rectangle_carrier_no_period
#print axioms NDS_rectangle_spectrum_no_period
#print axioms NDS_rectangle_fiber_switch
#print axioms NDS_rectangle_common_card

end NowhereDenseSpectralNative
