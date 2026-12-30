import NOWHERE_DENSE_SPECTRAL_SET.AxisHighDigitLift

/-! Exact unequal folded-mass binary pair. Two spatial masks of
cardinalities 16 and 32, two disjoint spectra of size 24. Three
families of Walsh constraints are certified by 261 distinct
difference tests. This is the data for a genuine unequal-fiber
spectral lift, as opposed to a constant folded-mass construction. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 30000
noncomputable section

namespace NowhereDenseSpectralNative

open scoped BigOperators
open Complex Polynomial

def unequalCode0 : Fin 16 → ℕ := ![894,895,886,887,732,733,724,725,1464,1465,1456,1457,900,901,908,909]
def unequalCode1 : Fin 32 → ℕ := ![0,1,8,9,304,305,312,313,1814,1815,1822,1823,1752,1753,1744,1745,1198,1199,1190,1191,66,67,74,75,366,367,358,359,738,739,746,747]
def unequalSpectrumCode : Fin 2 → Fin 24 → ℕ :=
  ![![0,1,2,5,8,17,33,65,129,256,512,1022,1112,1176,1224,1233,1241,1240,1243,1244,1272,1497,1753,1831],![97,96,99,100,105,112,64,32,224,353,609,927,1081,1273,1193,1200,1208,1209,1210,1213,1177,1464,1720,1862]]

def unequalCarrier0 : Finset (GridIndex 11) :=
  Finset.univ.image (fun i => prefixDecode (binaryWord (d := 11) (unequalCode0 i)))
def unequalCarrier1 : Finset (GridIndex 11) :=
  Finset.univ.image (fun i => prefixDecode (binaryWord (d := 11) (unequalCode1 i)))
def unequalCarrier (u : Fin 2) : Finset (GridIndex 11) :=
  if u = 0 then unequalCarrier0 else unequalCarrier1

def unequalLrow (s : Fin 2) (i : Fin 24) : GridIndex 11 :=
  prefixDecode (binaryWord (d := 11) (unequalSpectrumCode s i))

def unequalSpectrum (s : Fin 2) : Finset (GridIndex 11) :=
  Finset.univ.image (unequalLrow s)

theorem NDS_unequal_cards :
    (unequalCarrier 0).card = 16 ∧ (unequalCarrier 1).card = 32 ∧
    ∀ s : Fin 2, (unequalSpectrum s).card = 24 := by decide

theorem NDS_unequal_spectrum_disjoint :
    Disjoint (unequalSpectrum 0) (unequalSpectrum 1) := by decide

theorem NDS_unequal_carrier_bounds (u : Fin 2) (a : GridIndex 11)
    (ha : a ∈ unequalCarrier u) (i : Fin 11) : a i < 2 := by
  by_cases hu : u = 0
  · rw [unequalCarrier,if_pos hu] at ha
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
    exact (binaryWord (d := 11) (unequalCode0 b) i).isLt
  · rw [unequalCarrier,if_neg hu] at ha
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
    exact (binaryWord (d := 11) (unequalCode1 b) i).isLt

theorem NDS_unequal_spectrum_bounds (s : Fin 2) (l : GridIndex 11)
    (hl : l ∈ unequalSpectrum s) (i : Fin 11) : l i < 2 := by
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hl
  exact (binaryWord (d := 11) (unequalSpectrumCode s b) i).isLt

theorem NDS_unequal_code_bounds : ∀ s : Fin 2, ∀ i : Fin 24,
    unequalSpectrumCode s i < 2048 := by decide

def unequalZeroMask : ℕ := 58784515842318252393557824125531925428359045489224925310882231833754969711698945632875066448627943482100585082980430355890338569953565623606870509510926037299208669630814548605184478274764410061968964242841000775414602532503451754840732673333195280156552236765866904892644221072130346568253430340093326727949448231709828156585194288030231060630437688079748996342882653128848075004417386739699921169477455665078798164172992908876281722408759923791552011247931711803235817794562479324524783376622401697851699394469045855717575247435049194037485295433651591539472046764684389095554655996020475149131136508586
def unequalSumMask : ℕ := 26105469607370071669153582908697084732451002605862909493919326948321307269043980731791526033648737151676259362957654347662638501557966040602946876828312881752048986069032025191791535591540070772402370775692523177278092682047395039815467741617599808781335272233704272640958620611544048754390958643564593961220543573337489826648708493679781643614956952154621334210572608421341088318852014881992226680419047401390609970251172309493310430933613805501288165768855972516442744371042583359127854989930463473501512433282855175961023963077501017078585719679540197480559236172496334464956999543096596
def unequalDiffMask : ℕ := 6843392224754420067267615802155114441671081931275165647035230928413205030041721533866081496589474443300401560653311519448929286573369615701806229971911657066301442760226057013206165413109428978602390694456474088520757641766011487836963108714869567024012283000167323953802228845170988700432289227091954950402561716049463878495663902748300177568360295093772516339957205343135785305282472623015334994555083895599543464772611133785162311737839309348284464244450301806049514259234542572306445007532363611414577986649522552860749686648735900970072793479498179394406007974637205358490604425407073615872

def unequalHist (u : Fin 2) (v : ℕ) (r : Fin 2) : ℕ :=
  ((unequalCarrier u).filter (fun a =>
    gridExponent 2 a (prefixDecode (binaryWord (d := 11) v)) (fun _ => 0) % 2 = r.val)).card

def unequalWalshCount (u : Fin 2) (v : ℕ) : ℤ :=
  (unequalHist u v 0 : ℤ) - unequalHist u v 1

/-- All relevant Fourier coefficients are integer differences of
exact residue counts. -/
theorem NDS_unequal_mask_values :
    ∀ v : Fin 2048,
      (unequalZeroMask.testBit v.val = true →
        unequalWalshCount 0 v.val = 0 ∧ unequalWalshCount 1 v.val = 0) ∧
      (unequalSumMask.testBit v.val = true →
        unequalWalshCount 0 v.val + unequalWalshCount 1 v.val = 0) ∧
      (unequalDiffMask.testBit v.val = true →
        unequalWalshCount 0 v.val = unequalWalshCount 1 v.val) := by decide

theorem NDS_unequal_masks_mem :
    ∀ s t : Fin 2, ∀ i j : Fin 24,
      ((unequalSpectrumCode s i)%2 ≠ (unequalSpectrumCode t j)%2 →
        unequalZeroMask.testBit (Nat.xor (unequalSpectrumCode s i) (unequalSpectrumCode t j)) = true) ∧
      (s = t ∧ i ≠ j ∧ (unequalSpectrumCode s i)%2 = (unequalSpectrumCode t j)%2 →
        unequalSumMask.testBit (Nat.xor (unequalSpectrumCode s i) (unequalSpectrumCode t j)) = true) ∧
      (s ≠ t ∧ (unequalSpectrumCode s i)%2 = (unequalSpectrumCode t j)%2 →
        unequalDiffMask.testBit (Nat.xor (unequalSpectrumCode s i) (unequalSpectrumCode t j)) = true) := by decide

def unequalFourier (u : Fin 2) (l l' : GridIndex 11) : ℂ :=
  ∑ a ∈ unequalCarrier u, exponentialCharacter
      (fun i => ((l i : ℝ)-(l' i : ℝ))/2) (fun i => (a i : ℝ))

theorem NDS_binary_root_two : gridRoot 2 = -1 := by
  unfold gridRoot
  rw [show 2*(Real.pi : ℂ)*Complex.I/(2:ℕ) = (Real.pi : ℂ)*Complex.I by push_cast; ring,
    Complex.exp_pi_mul_I]

theorem NDS_unequal_fourier_count (u s t : Fin 2) (i j : Fin 24) :
    unequalFourier u (unequalLrow s i) (unequalLrow t j) =
      (unequalWalshCount u (Nat.xor (unequalSpectrumCode s i) (unequalSpectrumCode t j)) : ℂ) := by
  have hh (k : Fin 11) : unequalLrow t j k < 2 :=
    (binaryWord (d := 11) (unequalSpectrumCode t j) k).isLt
  have he := NDS_gridMask_aeval 2 (by decide) (unequalCarrier u) (unequalLrow s i) (unequalLrow t j) hh
  norm_num at he
  unfold unequalFourier
  rw [← he,NDS_binary_mask_eval_hist,
    Fin.sum_univ_two,NDS_binary_root_two]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,mul_one,mul_neg_one]
  unfold unequalWalshCount unequalHist
  simp only [unequalLrow,NDS_binary_gridExponent_xor,Fin.val_zero,Fin.val_one]
  push_cast <;> ring

theorem NDS_unequal_cross_axis_zero (u s t : Fin 2)
    (l l' : GridIndex 11) (hl : l ∈ unequalSpectrum s) (hl' : l' ∈ unequalSpectrum t)
    (hbit : l 0 ≠ l' 0) : unequalFourier u l l' = 0 := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hl'
  let v : Fin 2048 := ⟨Nat.xor (unequalSpectrumCode s i) (unequalSpectrumCode t j),
    Nat.xor_lt_two_pow (n := 11) (NDS_unequal_code_bounds s i) (NDS_unequal_code_bounds t j)⟩
  have h : (unequalSpectrumCode s i)%2 ≠ (unequalSpectrumCode t j)%2 := by
    simpa [unequalLrow,prefixDecode,binaryWord] using hbit
  have hv := (NDS_unequal_mask_values v).1 ((NDS_unequal_masks_mem s t i j).1 h)
  rw [NDS_unequal_fourier_count]
  rcases (show ∀ b : Fin 2, b = 0 ∨ b = 1 from by decide) u with he | he
  · rw [he]; exact_mod_cast hv.1
  · rw [he]; exact_mod_cast hv.2

theorem NDS_unequal_within_sum_zero (s : Fin 2)
    (l l' : GridIndex 11) (hl : l ∈ unequalSpectrum s) (hl' : l' ∈ unequalSpectrum s)
    (hne : l ≠ l') (hbit : l 0 = l' 0) :
    unequalFourier 0 l l' + unequalFourier 1 l l' = 0 := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hl'
  let v : Fin 2048 := ⟨Nat.xor (unequalSpectrumCode s i) (unequalSpectrumCode s j),
    Nat.xor_lt_two_pow (n := 11) (NDS_unequal_code_bounds s i) (NDS_unequal_code_bounds s j)⟩
  have h : (unequalSpectrumCode s i)%2 = (unequalSpectrumCode s j)%2 := by
    simpa [unequalLrow,prefixDecode,binaryWord] using hbit
  have hv := (NDS_unequal_mask_values v).2.1
    ((NDS_unequal_masks_mem s s i j).2.1 ⟨rfl,fun e => hne (by rw [e]),h⟩)
  rw [NDS_unequal_fourier_count,NDS_unequal_fourier_count]
  exact_mod_cast hv

theorem NDS_unequal_cross_equal (s t : Fin 2) (hst : s ≠ t)
    (l l' : GridIndex 11) (hl : l ∈ unequalSpectrum s) (hl' : l' ∈ unequalSpectrum t)
    (hbit : l 0 = l' 0) :
    unequalFourier 0 l l' = unequalFourier 1 l l' := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hl'
  let v : Fin 2048 := ⟨Nat.xor (unequalSpectrumCode s i) (unequalSpectrumCode t j),
    Nat.xor_lt_two_pow (n := 11) (NDS_unequal_code_bounds s i) (NDS_unequal_code_bounds t j)⟩
  have h : (unequalSpectrumCode s i)%2 = (unequalSpectrumCode t j)%2 := by
    simpa [unequalLrow,prefixDecode,binaryWord] using hbit
  have hv := (NDS_unequal_mask_values v).2.2
    ((NDS_unequal_masks_mem s t i j).2.2 ⟨hst,h⟩)
  rw [NDS_unequal_fourier_count,NDS_unequal_fourier_count]
  exact_mod_cast hv

#print axioms NDS_unequal_cards
#print axioms NDS_unequal_spectrum_disjoint
#print axioms NDS_unequal_fourier_count
#print axioms NDS_unequal_cross_axis_zero
#print axioms NDS_unequal_within_sum_zero
#print axioms NDS_unequal_cross_equal

end NowhereDenseSpectralNative
