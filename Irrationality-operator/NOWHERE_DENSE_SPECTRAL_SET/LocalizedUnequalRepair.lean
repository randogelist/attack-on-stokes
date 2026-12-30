import NOWHERE_DENSE_SPECTRAL_SET.UnequalAxisLift

/-! Localized radix-two unequal-folded-mass repairs. Each of the
2^10 paired tail fibers independently chooses the baseline 24/24
or the traded 16/32 split. The same disjoint-spectrum lift works
for every choice. Exact common-core loss and a carrier-level
nonzero inherited Fourier entry are retained by a single edit. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 30000
noncomputable section

namespace NowhereDenseSpectralNative

open scoped BigOperators ENNReal
open Complex Polynomial

def baselineHist (v : ℕ) (r : Fin 2) : ℕ :=
  ((axisCarrier 0).filter (fun a =>
    gridExponent 2 a (prefixDecode (binaryWord (d := 11) v)) (fun _ => 0) % 2 = r.val)).card

def baselineWalshCount (v : ℕ) : ℤ :=
  (baselineHist v 0 : ℤ) - baselineHist v 1

theorem NDS_baseline_mask_values :
    ∀ v : Fin 2048,
      unequalZeroMask.testBit v.val = true ∨ unequalSumMask.testBit v.val = true →
      baselineWalshCount v.val = 0 := by decide

def baselineFourier (l l' : GridIndex 11) : ℂ :=
  ∑ a ∈ axisCarrier 0, exponentialCharacter
      (fun i => ((l i : ℝ)-(l' i : ℝ))/2) (fun i => (a i : ℝ))

theorem NDS_baseline_fourier_count (s t : Fin 2) (i j : Fin 24) :
    baselineFourier (unequalLrow s i) (unequalLrow t j) =
      (baselineWalshCount (Nat.xor (unequalSpectrumCode s i) (unequalSpectrumCode t j)) : ℂ) := by
  have hh (k : Fin 11) : unequalLrow t j k < 2 :=
    (binaryWord (d := 11) (unequalSpectrumCode t j) k).isLt
  have he := NDS_gridMask_aeval 2 (by decide) (axisCarrier 0) (unequalLrow s i) (unequalLrow t j) hh
  norm_num at he
  unfold baselineFourier
  rw [← he,NDS_binary_mask_eval_hist,Fin.sum_univ_two,NDS_binary_root_two]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,mul_one,mul_neg_one]
  unfold baselineWalshCount baselineHist
  simp only [unequalLrow,NDS_binary_gridExponent_xor,Fin.val_zero,Fin.val_one]
  push_cast <;> ring

theorem NDS_baseline_axis_zero (s t : Fin 2) (l l' : GridIndex 11)
    (hl : l ∈ unequalSpectrum s) (hl' : l' ∈ unequalSpectrum t)
    (hbit : l 0 ≠ l' 0) : baselineFourier l l' = 0 := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hl'
  let v : Fin 2048 := ⟨Nat.xor (unequalSpectrumCode s i) (unequalSpectrumCode t j),
    Nat.xor_lt_two_pow (n := 11) (NDS_unequal_code_bounds s i) (NDS_unequal_code_bounds t j)⟩
  have h : (unequalSpectrumCode s i)%2 ≠ (unequalSpectrumCode t j)%2 := by
    simpa [unequalLrow,prefixDecode,binaryWord] using hbit
  have hz := NDS_baseline_mask_values v (Or.inl ((NDS_unequal_masks_mem s t i j).1 h))
  rw [NDS_baseline_fourier_count]
  exact_mod_cast hz

theorem NDS_baseline_within_zero (s : Fin 2) (l l' : GridIndex 11)
    (hl : l ∈ unequalSpectrum s) (hl' : l' ∈ unequalSpectrum s)
    (hne : l ≠ l') (hbit : l 0 = l' 0) : baselineFourier l l' = 0 := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hl'
  let v : Fin 2048 := ⟨Nat.xor (unequalSpectrumCode s i) (unequalSpectrumCode s j),
    Nat.xor_lt_two_pow (n := 11) (NDS_unequal_code_bounds s i) (NDS_unequal_code_bounds s j)⟩
  have h : (unequalSpectrumCode s i)%2 = (unequalSpectrumCode s j)%2 := by
    simpa [unequalLrow,prefixDecode,binaryWord] using hbit
  have hz := NDS_baseline_mask_values v
    (Or.inr ((NDS_unequal_masks_mem s s i j).2.1 ⟨rfl,fun e => hne (by rw [e]),h⟩))
  rw [NDS_baseline_fourier_count]
  exact_mod_cast hz

def localPair (p : Bool) (e : Fin 2) : Finset (GridIndex 11) :=
  if p then unequalCarrier e else axisCarrier 0

def localFourier (p : Bool) (e : Fin 2) (l l' : GridIndex 11) : ℂ :=
  ∑ a ∈ localPair p e, exponentialCharacter
      (fun i => ((l i : ℝ)-(l' i : ℝ))/2) (fun i => (a i : ℝ))

theorem NDS_local_axis_zero (p : Bool) (e s t : Fin 2) (l l' : GridIndex 11)
    (hl : l ∈ unequalSpectrum s) (hl' : l' ∈ unequalSpectrum t)
    (hb : l 0 ≠ l' 0) : localFourier p e l l' = 0 := by
  cases p
  · simpa [localFourier,localPair,baselineFourier] using NDS_baseline_axis_zero s t l l' hl hl' hb
  · simpa [localFourier,localPair,unequalFourier] using NDS_unequal_cross_axis_zero e s t l l' hl hl' hb

theorem NDS_local_sum_zero (p : Bool) (s : Fin 2) (l l' : GridIndex 11)
    (hl : l ∈ unequalSpectrum s) (hl' : l' ∈ unequalSpectrum s)
    (hne : l ≠ l') (hb : l 0 = l' 0) :
    localFourier p 0 l l' + localFourier p 1 l l' = 0 := by
  cases p
  · change baselineFourier l l' + baselineFourier l l' = 0
    rw [NDS_baseline_within_zero s l l' hl hl' hne hb,add_zero]
  · simpa [localFourier,localPair,unequalFourier] using NDS_unequal_within_sum_zero s l l' hl hl' hne hb

theorem NDS_local_cross_equal (p : Bool) (s t : Fin 2) (hst : s ≠ t)
    (l l' : GridIndex 11) (hl : l ∈ unequalSpectrum s) (hl' : l' ∈ unequalSpectrum t)
    (hb : l 0 = l' 0) : localFourier p 0 l l' = localFourier p 1 l l' := by
  cases p
  · rfl
  · simpa [localFourier,localPair,unequalFourier] using NDS_unequal_cross_equal s t hst l l' hl hl' hb

theorem NDS_local_pair_card (p : Bool) :
    (localPair p 0).card + (localPair p 1).card = 48 := by
  cases p <;> simp [localPair,NDS_unequal_cards.1,NDS_unequal_cards.2.1,NDS_axis_cards.1]

theorem NDS_local_fourier_dia_sum (p : Bool) (l : GridIndex 11) :
    localFourier p 0 l l + localFourier p 1 l l = 48 := by
  cases p <;> norm_num [localFourier,localPair,exponentialCharacter,NDS_unequal_cards.1,
    NDS_unequal_cards.2.1,NDS_axis_cards.1]

theorem NDS_local_fourier_dia_diff (p : Bool) (l : GridIndex 11) :
    localFourier p 0 l l - localFourier p 1 l l = if p then -16 else 0 := by
  cases p <;> norm_num [localFourier,localPair,exponentialCharacter,NDS_unequal_cards.1,
    NDS_unequal_cards.2.1,NDS_axis_cards.1]

def localizedCarrier (pick : SwitchDigit 10 2 → Bool) : Finset (GridIndex 11) :=
  switchCarrier (k := 2) (fun b => localPair (pick (Fin.tail b)) (b 0))

def localizedCommon (pick : SwitchDigit 10 2 → Bool) : Finset (GridIndex 11) :=
  switchCommon (axisCarrier 0) (fun b => localPair (pick (Fin.tail b)) (b 0))

def localTradeCount (pick : SwitchDigit 10 2 → Bool) : ℕ :=
  (Finset.univ.filter (fun t => pick t = true)).card

theorem NDS_localized_card (pick : SwitchDigit 10 2 → Bool) :
    (localizedCarrier pick).card = 49152 := by
  rw [localizedCarrier,NDS_switchCard_sum (by decide),NDS_binary_digit_sum]
  simp [Fin.tail_cons,Fin.cons_zero,NDS_local_pair_card,Fintype.card_pi]

theorem NDS_local_pair_overlap :
    (axisCarrier 0 ∩ unequalCarrier 0).card = 8 ∧
    (axisCarrier 0 ∩ unequalCarrier 1).card = 16 := by decide

/-- Exact cardinal cost: 24 removed and 24 added fine sites for
each selected paired tail fiber. -/
theorem NDS_localized_common_card (pick : SwitchDigit 10 2 → Bool) :
    (localizedCommon pick).card + 24 * localTradeCount pick = 49152 := by
  classical
  have h (t : SwitchDigit 10 2) :
      (axisCarrier 0 ∩ localPair (pick t) 0).card +
      (axisCarrier 0 ∩ localPair (pick t) 1).card +
      (if pick t then 24 else 0) = 48 := by
    cases hp : pick t <;> simp [hp,localPair,NDS_axis_cards.1,NDS_local_pair_overlap.1,NDS_local_pair_overlap.2]
  have hs : (∑ t : SwitchDigit 10 2,
      ((axisCarrier 0 ∩ localPair (pick t) 0).card +
      (axisCarrier 0 ∩ localPair (pick t) 1).card +
      (if pick t then 24 else 0))) = ∑ _t : SwitchDigit 10 2, 48 :=
    Finset.sum_congr rfl fun t _ => h t
  rw [Finset.sum_add_distrib] at hs
  have he : (∑ t : SwitchDigit 10 2, if pick t then 24 else 0) =
      24 * localTradeCount pick := by
    rw [← Finset.sum_filter]
    simp [localTradeCount,Nat.mul_comm]
  rw [he] at hs
  rw [localizedCommon,switchCommon,NDS_switchCard_sum (by decide),NDS_binary_digit_sum]
  simpa [Fin.tail_cons,Fin.cons_zero,Fintype.card_pi] using hs

/-- The factor holds pointwise on the paired tail, permitting local
rather than global replacement. -/
theorem NDS_local_digit_factor (ξ : X 11) (F : SwitchDigit 10 2 → Fin 2 → ℂ) :
    (∑ b : SwitchDigit 11 2, F (Fin.tail b) (b 0) *
        exponentialCharacter ξ (fun i => (b i).val)) =
      ∑ t : SwitchDigit 10 2,
        (F t 0 + F t 1 * Complex.exp (2*Real.pi*Complex.I*(ξ 0 : ℂ))) *
        exponentialCharacter (fun i => ξ i.succ) (fun i => (t i).val) := by
  have hCons (e : Fin 2) (t : SwitchDigit 10 2) :
      exponentialCharacter ξ (fun i => ((Fin.cons e t : SwitchDigit 11 2) i).val) =
        Complex.exp (2*Real.pi*Complex.I * (ξ 0 * e.val : ℝ)) *
          exponentialCharacter (fun i => ξ i.succ) (fun i => (t i).val) := by
    unfold exponentialCharacter
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    rw [Complex.ofReal_add,mul_add,Complex.exp_add]
  rw [NDS_binary_digit_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Fin.tail_cons,Fin.cons_zero,hCons,Fin.val_zero,Nat.cast_zero,mul_zero,
    Complex.ofReal_zero,Complex.exp_zero,one_mul,Fin.val_one,Nat.cast_one,mul_one]
  ring

theorem NDS_local_lift_fourier_factor (pick : SwitchDigit 10 2 → Bool)
    (u v : SwitchDigit 11 2) (l l' : GridIndex 11) :
    let ξ : X 11 := fun i => ((switchFreqCode 2 ⟨u,l⟩ i : ℝ)-
        (switchFreqCode 2 ⟨v,l'⟩ i : ℝ))/4
    (∑ a ∈ localizedCarrier pick, exponentialCharacter ξ (fun i => (a i : ℝ))) =
      ∑ t : SwitchDigit 10 2,
        (localFourier (pick t) 0 l l' + localFourier (pick t) 1 l l' *
          Complex.exp (2*Real.pi*Complex.I*(ξ 0 : ℂ))) *
        exponentialCharacter (fun i => ξ i.succ) (fun i => (t i).val) := by
  dsimp only
  let ξ : X 11 := fun i => ((switchFreqCode 2 ⟨u,l⟩ i : ℝ)-
        (switchFreqCode 2 ⟨v,l'⟩ i : ℝ))/4
  change (∑ a ∈ localizedCarrier pick, exponentialCharacter ξ (fun i => (a i : ℝ))) = _
  rw [localizedCarrier,switchCarrier,Finset.sum_image (NDS_switchCarrier_inj (by decide : 0 < 2)).injOn,
    Finset.sum_sigma]
  have hs (b : SwitchDigit 11 2) :
      (∑ a ∈ localPair (pick (Fin.tail b)) (b 0), exponentialCharacter ξ
        (fun i => (switchCarrierCode ⟨b,a⟩ i : ℝ))) =
      localFourier (pick (Fin.tail b)) (b 0) l l' *
        exponentialCharacter ξ (fun i => (b i).val) := by
    unfold localFourier
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun a _ => NDS_switch_phase (by decide) (by decide) a l l' b u v)
  simp_rw [hs]
  exact NDS_local_digit_factor ξ (fun t e => localFourier (pick t) e l l')

/-- Arbitrary sparse local paired edits all retain the same exact grid spectrum. -/
theorem NDS_localized_gridPair (pick : SwitchDigit 10 2 → Bool) :
    gridPair 4 (localizedCarrier pick) unequalLiftSpectrum := by
  refine ⟨by decide,?_,?_,by rw [NDS_localized_card]; decide,
    (NDS_localized_card pick).trans NDS_unequal_lift_spectrum_card.symm,?_⟩
  · intro a ha i
    change a ∈ (Finset.univ.sigma (fun b : SwitchDigit 11 2 =>
      localPair (pick (Fin.tail b)) (b 0))).image switchCarrierCode at ha
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    have hm := (Finset.mem_sigma.mp hp).2
    have hh : p.2 i < 2 := by
      by_cases h : pick (Fin.tail p.1) = true
      · exact NDS_unequal_carrier_bounds (p.1 0) p.2 (by simpa [localPair,h] using hm) i
      · have hb : p.2 ∈ axisCarrier 0 := by simpa [localPair,h] using hm
        exact (NDS_axis_family_spectral 0 0).2.1 p.2 hb i
    have hd := (p.1 i).isLt
    change 2*p.2 i+(p.1 i).val < 4
    omega
  · exact NDS_unequal_lift_gridPair.2.2.1
  · intro x hx y hy hne
    change x ∈ ((Finset.univ : Finset (SwitchDigit 11 2)).sigma (fun u => unequalSpectrum (u 0))).image (switchFreqCode 2) at hx
    change y ∈ ((Finset.univ : Finset (SwitchDigit 11 2)).sigma (fun u => unequalSpectrum (u 0))).image (switchFreqCode 2) at hy
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨p',hp',rfl⟩ := Finset.mem_image.mp hy
    rcases p with ⟨u,l⟩
    rcases p' with ⟨v,l'⟩
    have hl : l ∈ unequalSpectrum (u 0) := (Finset.mem_sigma.mp hp).2
    have hl' : l' ∈ unequalSpectrum (v 0) := (Finset.mem_sigma.mp hp').2
    change (∑ a ∈ localizedCarrier pick, exponentialCharacter (fun i =>
      ((switchFreqCode 2 ⟨u,l⟩ i : ℝ)-(switchFreqCode 2 ⟨v,l'⟩ i : ℝ))/4)
      (fun i => (a i : ℝ))) = 0
    rw [NDS_local_lift_fourier_factor pick u v l l']
    by_cases hbit : l 0 = l' 0
    · rw [NDS_unequal_axis_phase u v l l' hbit]
      by_cases huv : u 0 = v 0
      · rw [if_pos huv]
        simp only [mul_one]
        by_cases hll : l = l'
        · subst l'
          have huvt : Fin.tail u ≠ Fin.tail v := by
            intro he
            have hh : u = v := by
              rw [← Fin.cons_self_tail u,← Fin.cons_self_tail v,huv,he]
            exact hne (by subst v; rfl)
          have htail : (fun i : Fin 10 =>
              ((switchFreqCode 2 ⟨u,l⟩ i.succ : ℝ)-
                (switchFreqCode 2 ⟨v,l⟩ i.succ : ℝ))/4) =
              (fun i : Fin 10 => ((Fin.tail u i).val : ℝ)/2 -
                ((Fin.tail v i).val : ℝ)/2) := by
            funext i
            simp only [switchFreqCode,Fin.tail]
            push_cast
            ring
          simp_rw [NDS_local_fourier_dia_sum]
          have hz := NDS_switch_fullDigit_zero (Fin.tail u) (Fin.tail v) huvt
          norm_num at hz
          rw [← Finset.mul_sum,htail,hz,mul_zero]
        · simp_rw [NDS_local_sum_zero _ (u 0) l l' hl (by rwa [huv]) hll hbit,zero_mul]
          simp
      · rw [if_neg huv]
        have he (t : SwitchDigit 10 2) :
            localFourier (pick t) 0 l l' + localFourier (pick t) 1 l l' * (-1) = 0 := by
          rw [NDS_local_cross_equal _ _ _ huv l l' hl hl' hbit]
          ring
        simp_rw [he,zero_mul]
        simp
    · simp_rw [NDS_local_axis_zero _ _ _ _ l l' hl hl' hbit,zero_mul,add_zero]
      simp

theorem NDS_localized_spectral (pick : SwitchDigit 10 2 → Bool) :
    gridCyclotomicPair 4 (localizedCarrier pick) unequalLiftSpectrum :=
  (NDS_gridPair_iff_cyclotomic _ _ _).mp (NDS_localized_gridPair pick)

/-- A SINGLE selected paired fiber gives a nonzero inherited Fourier
difference; the value scales exactly with the selected pair count. -/
theorem NDS_localized_axis_defect (pick : SwitchDigit 10 2 → Bool)
    (u v : SwitchDigit 11 2) (l : GridIndex 11)
    (h0 : u 0 ≠ v 0) (htail : Fin.tail u = Fin.tail v) :
    (∑ a ∈ localizedCarrier pick, exponentialCharacter
      (fun i => ((switchFreqCode 2 ⟨u,l⟩ i : ℝ)-
        (switchFreqCode 2 ⟨v,l⟩ i : ℝ))/4) (fun i => (a i : ℝ))) =
      (-16 : ℂ) * (localTradeCount pick : ℂ) := by
  rw [NDS_local_lift_fourier_factor pick u v l l,NDS_unequal_axis_phase u v l l rfl,if_neg h0]
  have htail0 : (fun i : Fin 10 =>
      ((switchFreqCode 2 ⟨u,l⟩ i.succ : ℝ)-
        (switchFreqCode 2 ⟨v,l⟩ i.succ : ℝ))/4) = (fun _ => 0) := by
    funext i
    have h := congrFun htail i
    change u i.succ = v i.succ at h
    simp [switchFreqCode,h]
  rw [htail0]
  simp only [exponentialCharacter,zero_mul,Finset.sum_const_zero,Complex.ofReal_zero,
    mul_zero,Complex.exp_zero,mul_one,mul_neg_one,← sub_eq_add_neg]
  simp_rw [NDS_local_fourier_dia_diff]
  rw [← Finset.sum_filter]
  simp [localTradeCount,mul_comm,nsmul_eq_mul]

#print axioms NDS_localized_common_card
#print axioms NDS_local_lift_fourier_factor
#print axioms NDS_localized_spectral
#print axioms NDS_localized_axis_defect

end NowhereDenseSpectralNative
