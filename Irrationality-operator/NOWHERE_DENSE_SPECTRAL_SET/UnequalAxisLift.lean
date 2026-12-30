import NOWHERE_DENSE_SPECTRAL_SET.UnequalAxisCertificate

/-! Exact same-dimensional radix-two lift with unequal folded mass.
The selected spectrum is spectral; the actual carrier has a
nonzero Fourier coefficient at a pure old high-axis difference.
Thus NO spectrum of this carrier contains a full old residue coset.
No persistent-hole infinite sequence is asserted. -/
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.constructorNameAsVariable false
noncomputable section

namespace NowhereDenseSpectralNative

open scoped BigOperators
open Complex Polynomial

def unequalLiftCarrier : Finset (GridIndex 11) :=
  switchCarrier (k := 2) (fun b => unequalCarrier (b 0))

def unequalLiftSpectrum : Finset (GridIndex 11) :=
  ((Finset.univ : Finset (SwitchDigit 11 2)).sigma
    (fun u => unequalSpectrum (u 0))).image (switchFreqCode 2)

private def binaryHeadTail : SwitchDigit 11 2 ≃ SwitchDigit 10 2 × Fin 2 where
  toFun b := (Fin.tail b,b 0)
  invFun p := Fin.cons p.2 p.1
  left_inv b := Fin.cons_self_tail b
  right_inv := by
    rintro ⟨t,b⟩
    simp [Fin.tail_cons]

theorem NDS_binary_digit_sum {T : Type*} [AddCommMonoid T]
    (F : SwitchDigit 11 2 → T) :
    (∑ b : SwitchDigit 11 2, F b) =
      ∑ t : SwitchDigit 10 2, (F (Fin.cons 0 t) + F (Fin.cons 1 t)) := by
  calc
    _ = ∑ p : SwitchDigit 10 2 × Fin 2, F (Fin.cons p.2 p.1) :=
      Fintype.sum_equiv binaryHeadTail _ _ (fun b => by
        change F b = F (Fin.cons (b 0) (Fin.tail b))
        rw [Fin.cons_self_tail])
    _ = _ := by rw [Fintype.sum_prod_type]; simp [Fin.sum_univ_two]

theorem NDS_unequal_lift_carrier_card : unequalLiftCarrier.card = 49152 := by
  rw [unequalLiftCarrier,NDS_switchCard_sum (by decide),NDS_binary_digit_sum]
  simp [Fin.cons_zero,NDS_unequal_cards.1,NDS_unequal_cards.2.1,Fintype.card_pi]

theorem NDS_unequal_lift_spectrum_card : unequalLiftSpectrum.card = 49152 := by
  have hinj : Set.InjOn (switchFreqCode (k := 2) 2)
      (↑((Finset.univ : Finset (SwitchDigit 11 2)).sigma
        (fun u => unequalSpectrum (u 0))) : Set (Σ _ : SwitchDigit 11 2, GridIndex 11)) := by
    intro p hp p' hp' he
    exact NDS_axis_code_eq p p'
      (NDS_unequal_spectrum_bounds (p.1 0) p.2 (Finset.mem_sigma.mp hp).2)
      (NDS_unequal_spectrum_bounds (p'.1 0) p'.2 (Finset.mem_sigma.mp hp').2) he
  rw [unequalLiftSpectrum,Finset.card_image_of_injOn hinj,Finset.card_sigma]
  simp [NDS_unequal_cards.2.2,Fintype.card_pi]

/-- First-digit Fourier sum separated exactly from every tail digit. -/
theorem NDS_unequal_digit_factor (ξ : X 11) (F : Fin 2 → ℂ) :
    (∑ b : SwitchDigit 11 2, F (b 0) *
        exponentialCharacter ξ (fun i => (b i).val)) =
      (F 0 + F 1 * Complex.exp (2*Real.pi*Complex.I*(ξ 0 : ℂ))) *
        (∑ t : SwitchDigit 10 2, exponentialCharacter
          (fun i => ξ i.succ) (fun i => (t i).val)) := by
  have hCons (e : Fin 2) (t : SwitchDigit 10 2) :
      exponentialCharacter ξ (fun i => ((Fin.cons e t : SwitchDigit 11 2) i).val) =
        Complex.exp (2*Real.pi*Complex.I * (ξ 0 * e.val : ℝ)) *
          exponentialCharacter (fun i => ξ i.succ) (fun i => (t i).val) := by
    unfold exponentialCharacter
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    rw [Complex.ofReal_add,mul_add,Complex.exp_add]
  rw [NDS_binary_digit_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Fin.cons_zero,hCons,Fin.val_zero,Nat.cast_zero,mul_zero,Complex.ofReal_zero,
    Complex.exp_zero,one_mul,Fin.val_one,Nat.cast_one,mul_one]
  ring

/-- Two possible first-high-digit phases, 1 or -1. -/
theorem NDS_unequal_axis_phase (u v : SwitchDigit 11 2) (l l' : GridIndex 11)
    (hbit : l 0 = l' 0) :
    let ξ := fun i : Fin 11 => ((switchFreqCode 2 ⟨u,l⟩ i : ℝ)-
        (switchFreqCode 2 ⟨v,l'⟩ i : ℝ))/4
    Complex.exp (2*Real.pi*Complex.I*(ξ 0 : ℂ)) =
      if u 0 = v 0 then 1 else -1 := by
  dsimp only
  have hξ : ((switchFreqCode 2 ⟨u,l⟩ 0 : ℝ)-
      (switchFreqCode 2 ⟨v,l'⟩ 0 : ℝ))/4 =
      (((u 0).val : ℝ)-(v 0).val)/2 := by
    simp only [switchFreqCode]
    rw [hbit]
    push_cast
    ring
  rw [hξ]
  rcases (show ∀ b : Fin 2, b = 0 ∨ b = 1 from by decide) (u 0) with hu | hu <;>
    rcases (show ∀ b : Fin 2, b = 0 ∨ b = 1 from by decide) (v 0) with hv | hv
  · rw [hu,hv]; simp
  · rw [hu,hv]
    simp only [Fin.val_zero,Fin.val_one,Nat.cast_zero,Nat.cast_one,zero_sub,
      Fin.zero_ne_one,if_false]
    rw [show 2*(Real.pi : ℂ)*Complex.I*((-1:ℝ)/2 : ℝ) =
      -((Real.pi : ℂ)*Complex.I) by push_cast; ring,Complex.exp_neg,Complex.exp_pi_mul_I]
    norm_num
  · rw [hu,hv]
    simp only [Fin.val_zero,Fin.val_one,Nat.cast_zero,Nat.cast_one,sub_zero,
      (show (1 : Fin 2) ≠ 0 from by decide),if_false]
    rw [show 2*(Real.pi : ℂ)*Complex.I*((1:ℝ)/2 : ℝ) =
      (Real.pi : ℂ)*Complex.I by push_cast; ring,Complex.exp_pi_mul_I]
  · rw [hu,hv]; simp

/-- Actual lifted Fourier entry as the exact unequal-mass axis factor
times a full tail digit Fourier sum. -/
theorem NDS_unequal_lift_fourier_factor (u v : SwitchDigit 11 2)
    (l l' : GridIndex 11) :
    let ξ : X 11 := fun i => ((switchFreqCode 2 ⟨u,l⟩ i : ℝ)-
        (switchFreqCode 2 ⟨v,l'⟩ i : ℝ))/4
    (∑ a ∈ unequalLiftCarrier, exponentialCharacter ξ (fun i => (a i : ℝ))) =
      (unequalFourier 0 l l' + unequalFourier 1 l l' *
        Complex.exp (2*Real.pi*Complex.I*(ξ 0 : ℂ))) *
        (∑ t : SwitchDigit 10 2, exponentialCharacter
          (fun i => ξ i.succ) (fun i => (t i).val)) := by
  dsimp only
  let ξ : X 11 := fun i => ((switchFreqCode 2 ⟨u,l⟩ i : ℝ)-
        (switchFreqCode 2 ⟨v,l'⟩ i : ℝ))/4
  change (∑ a ∈ unequalLiftCarrier, exponentialCharacter ξ (fun i => (a i : ℝ))) = _
  rw [unequalLiftCarrier,switchCarrier,Finset.sum_image (NDS_switchCarrier_inj (by decide : 0 < 2)).injOn,
    Finset.sum_sigma]
  have hs (b : SwitchDigit 11 2) :
      (∑ a ∈ unequalCarrier (b 0), exponentialCharacter ξ
        (fun i => (switchCarrierCode ⟨b,a⟩ i : ℝ))) =
      unequalFourier (b 0) l l' * exponentialCharacter ξ (fun i => (b i).val) := by
    unfold unequalFourier
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun a _ => NDS_switch_phase (by decide) (by decide) a l l' b u v)
  simp_rw [hs]
  exact NDS_unequal_digit_factor ξ (fun b => unequalFourier b l l')

/-- Genuine unequal-mass carrier spectrality in the q=4 grid. -/
theorem NDS_unequal_lift_gridPair :
    gridPair 4 unequalLiftCarrier unequalLiftSpectrum := by
  refine ⟨by decide,?_,?_,by rw [NDS_unequal_lift_carrier_card]; decide,
    NDS_unequal_lift_carrier_card.trans NDS_unequal_lift_spectrum_card.symm,?_⟩
  · intro a ha i
    change a ∈ (Finset.univ.sigma (fun b : SwitchDigit 11 2 =>
      unequalCarrier (b 0))).image switchCarrierCode at ha
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    have hh := NDS_unequal_carrier_bounds (p.1 0) p.2 (Finset.mem_sigma.mp hp).2 i
    have hd := (p.1 i).isLt
    change 2*p.2 i+(p.1 i).val < 4
    omega
  · intro a ha i
    change a ∈ ((Finset.univ : Finset (SwitchDigit 11 2)).sigma (fun u => unequalSpectrum (u 0))).image (switchFreqCode 2) at ha
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    have hh := NDS_unequal_spectrum_bounds (p.1 0) p.2 (Finset.mem_sigma.mp hp).2 i
    have hd := (p.1 i).isLt
    change 2*(p.1 i).val+p.2 i < 4
    omega
  · intro x hx y hy hne
    change x ∈ ((Finset.univ : Finset (SwitchDigit 11 2)).sigma (fun u => unequalSpectrum (u 0))).image (switchFreqCode 2) at hx
    change y ∈ ((Finset.univ : Finset (SwitchDigit 11 2)).sigma (fun u => unequalSpectrum (u 0))).image (switchFreqCode 2) at hy
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨p',hp',rfl⟩ := Finset.mem_image.mp hy
    rcases p with ⟨u,l⟩
    rcases p' with ⟨v,l'⟩
    have hl : l ∈ unequalSpectrum (u 0) := (Finset.mem_sigma.mp hp).2
    have hl' : l' ∈ unequalSpectrum (v 0) := (Finset.mem_sigma.mp hp').2
    change (∑ a ∈ unequalLiftCarrier, exponentialCharacter (fun i => ((switchFreqCode 2 ⟨u,l⟩ i : ℝ)-(switchFreqCode 2 ⟨v,l'⟩ i : ℝ))/4) (fun i => (a i : ℝ))) = 0
    rw [NDS_unequal_lift_fourier_factor u v l l']
    by_cases hbit : l 0 = l' 0
    · rw [NDS_unequal_axis_phase u v l l' hbit]
      by_cases huv : u 0 = v 0
      · rw [if_pos huv,mul_one]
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
          have hz := NDS_switch_fullDigit_zero (Fin.tail u) (Fin.tail v) huvt
          norm_num at hz
          rw [htail,hz,mul_zero]
        · rw [NDS_unequal_within_sum_zero (u 0) l l' hl (by rwa [huv]) hll hbit,zero_mul]
      · rw [if_neg huv]
        have he := NDS_unequal_cross_equal (u 0) (v 0) huv l l' hl hl' hbit
        rw [he]
        ring
    · rw [NDS_unequal_cross_axis_zero 0 _ _ l l' hl hl' hbit,
        NDS_unequal_cross_axis_zero 1 _ _ l l' hl hl' hbit,zero_mul,add_zero,zero_mul]

theorem NDS_unequal_lift_spectral :
    gridCyclotomicPair 4 unequalLiftCarrier unequalLiftSpectrum :=
  (NDS_gridPair_iff_cyclotomic _ _ _).mp NDS_unequal_lift_gridPair

/-- The two equal-low-residue frequencies separated only by the
old high first-axis digit have a nonzero inner product. -/
theorem NDS_unequal_old_axis_nonzero (u v : SwitchDigit 11 2)
    (l : GridIndex 11) (h0 : u 0 ≠ v 0) (htail : Fin.tail u = Fin.tail v) :
    (∑ a ∈ unequalLiftCarrier, exponentialCharacter
      (fun i => ((switchFreqCode 2 ⟨u,l⟩ i : ℝ)-
        (switchFreqCode 2 ⟨v,l⟩ i : ℝ))/4) (fun i => (a i : ℝ))) =
      (-16384 : ℂ) := by
  rw [NDS_unequal_lift_fourier_factor u v l l,NDS_unequal_axis_phase u v l l rfl,if_neg h0]
  have htail0 : (fun i : Fin 10 =>
      ((switchFreqCode 2 ⟨u,l⟩ i.succ : ℝ)-
        (switchFreqCode 2 ⟨v,l⟩ i.succ : ℝ))/4) = (fun _ => 0) := by
    funext i
    have h := congrFun htail i
    change u i.succ = v i.succ at h
    simp [switchFreqCode,h]
  rw [htail0]
  simp [unequalFourier,exponentialCharacter,NDS_unequal_cards.1,NDS_unequal_cards.2.1,
    Fintype.card_pi]
  norm_num

/-- The actual unequal carrier excludes this inherited pure Fourier
difference from EVERY possible spectrum, not just the selected one. -/
theorem NDS_unequal_no_old_pair (L : Finset (GridIndex 11))
    (hL : gridPair 4 unequalLiftCarrier L)
    (l : GridIndex 11) (u v : SwitchDigit 11 2)
    (h0 : u 0 ≠ v 0) (htail : Fin.tail u = Fin.tail v)
    (hu : switchFreqCode 2 ⟨u,l⟩ ∈ L)
    (hv : switchFreqCode 2 ⟨v,l⟩ ∈ L) : False := by
  have hne : switchFreqCode 2 ⟨u,l⟩ ≠ switchFreqCode 2 ⟨v,l⟩ := by
    intro he
    have hh := congrFun he 0
    change 2*(u 0).val+l 0 = 2*(v 0).val+l 0 at hh
    exact h0 (Fin.ext (by omega))
  have hz := hL.2.2.2.2.2 _ hu _ hv hne
  norm_num at hz
  rw [NDS_unequal_old_axis_nonzero u v l h0 htail] at hz
  norm_num at hz

/-- Every old residue class is missing a frequency in ANY spectral
pair on this unequal carrier. -/
theorem NDS_unequal_no_full_old_coset (L : Finset (GridIndex 11))
    (hL : gridPair 4 unequalLiftCarrier L) (l : GridIndex 11) :
    ∃ u : SwitchDigit 11 2, switchFreqCode 2 ⟨u,l⟩ ∉ L := by
  let u : SwitchDigit 11 2 := fun _ => 0
  let v : SwitchDigit 11 2 := Fin.cons 1 (fun _ => 0)
  by_cases hu : switchFreqCode 2 ⟨u,l⟩ ∈ L
  · refine ⟨v,?_⟩
    intro hv
    exact NDS_unequal_no_old_pair L hL l u v (by decide) (by rfl) hu hv
  · exact ⟨u,hu⟩

#print axioms NDS_unequal_lift_carrier_card
#print axioms NDS_unequal_digit_factor
#print axioms NDS_unequal_lift_spectral
#print axioms NDS_unequal_old_axis_nonzero
#print axioms NDS_unequal_no_old_pair
#print axioms NDS_unequal_no_full_old_coset

end NowhereDenseSpectralNative
