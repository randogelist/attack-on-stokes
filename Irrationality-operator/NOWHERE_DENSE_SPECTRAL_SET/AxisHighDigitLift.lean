import NOWHERE_DENSE_SPECTRAL_SET.AxisCrossEquality

/-! Exact high-digit-dependent spectrum, with arbitrary independent
carrier switching. Surjectivity onto the six-spectrum family removes
every complete old low-residue coset from the SELECTED spectrum.
An alternative periodic spectrum of the same carrier may still
exist; this is not persistent-hole existence. -/
set_option autoImplicit false
noncomputable section

namespace NowhereDenseSpectralNative

open scoped BigOperators
open Complex Polynomial

def axisLiftCarrier {k : ℕ} (chooseA : SwitchDigit 11 k → Fin 2) :
    Finset (GridIndex 11) := switchCarrier (fun b => axisCarrier (chooseA b))

def axisLiftSpectrum {k : ℕ} (chooseL : Fin k → Fin 6) :
    Finset (GridIndex 11) :=
  ((Finset.univ : Finset (SwitchDigit 11 k)).sigma
    (fun u => axisSpectrum (chooseL (u 0)))).image (switchFreqCode 2)

theorem NDS_axis_code_eq {k : ℕ} (p p' : Σ _ : SwitchDigit 11 k, GridIndex 11)
    (hp : ∀ i, p.2 i < 2) (hp' : ∀ i, p'.2 i < 2)
    (he : switchFreqCode 2 p = switchFreqCode 2 p') : p = p' := by
  have H (i : Fin 11) : p.1 i = p'.1 i ∧ p.2 i = p'.2 i := by
    have hh := congrFun he i
    change 2*(p.1 i).val+p.2 i = 2*(p'.1 i).val+p'.2 i at hh
    have h1 := hp i
    have h2 := hp' i
    exact ⟨Fin.ext (by omega),by omega⟩
  have h1 : p.1 = p'.1 := funext (fun i => (H i).1)
  have h2 : p.2 = p'.2 := funext (fun i => (H i).2)
  cases p
  cases p'
  simp_all

theorem NDS_axis_freq_inj {k : ℕ} (chooseL : Fin k → Fin 6) :
    Set.InjOn (switchFreqCode (k := k) 2)
      (↑((Finset.univ : Finset (SwitchDigit 11 k)).sigma
        (fun u => axisSpectrum (chooseL (u 0)))) : Set (Σ _ : SwitchDigit 11 k, GridIndex 11)) := by
  intro p hp p' hp' he
  apply NDS_axis_code_eq p p' ?_ ?_ he
  · exact (NDS_axis_family_spectral 0 (chooseL (p.1 0))).2.2.1 _
      (Finset.mem_sigma.mp hp).2
  · exact (NDS_axis_family_spectral 0 (chooseL (p'.1 0))).2.2.1 _
      (Finset.mem_sigma.mp hp').2

theorem NDS_axis_lift_spectrum_card {k : ℕ} (chooseL : Fin k → Fin 6) :
    (axisLiftSpectrum chooseL).card = k^11 * 24 := by
  rw [axisLiftSpectrum,Finset.card_image_of_injOn (NDS_axis_freq_inj chooseL),
    Finset.card_sigma]
  simp [NDS_axis_cards.2,Fintype.card_pi]

theorem NDS_axis_lift_carrier_card {k : ℕ} (hk : 0 < k)
    (chooseA : SwitchDigit 11 k → Fin 2) :
    (axisLiftCarrier chooseA).card = k^11 * 24 := by
  unfold axisLiftCarrier
  rw [NDS_switchCarrier_card hk _ (axisSpectrum 0)]
  · rw [NDS_axis_cards.2]
  · intro b
    rw [NDS_axis_cards.1,NDS_axis_cards.2]

/-- A single high digit suffices for cancellation when the low
frequency coordinate is identical on that axis. -/
theorem NDS_axis_digit_zero {k : ℕ} [NeZero k]
    (u v : SwitchDigit 11 k) (l l' : GridIndex 11)
    (huv : u 0 ≠ v 0) (hl : l 0 = l' 0) :
    (∑ b : SwitchDigit 11 k, exponentialCharacter
      (fun i => ((switchFreqCode 2 ⟨u,l⟩ i : ℝ)-
        (switchFreqCode 2 ⟨v,l'⟩ i : ℝ))/((k*2 : ℕ) : ℝ))
      (fun i => (b i).val)) = 0 := by
  let ξ : X 11 := fun i => ((switchFreqCode 2 ⟨u,l⟩ i : ℝ)-
      (switchFreqCode 2 ⟨v,l'⟩ i : ℝ))/((k*2 : ℕ) : ℝ)
  let f (i : Fin 11) (b : Fin k) : ℂ :=
    Complex.exp (2*Real.pi*Complex.I * (ξ i * b.val : ℝ))
  have hfac (b : SwitchDigit 11 k) : exponentialCharacter ξ (fun i => (b i).val) =
      ∏ i, f i (b i) := by
    unfold exponentialCharacter f
    rw [← Complex.exp_sum]
    congr 1
    rw [Complex.ofReal_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  change (∑ b : SwitchDigit 11 k, exponentialCharacter ξ (fun i => (b i).val)) = 0
  simp_rw [hfac]
  rw [← Fintype.prod_sum]
  have hξ : ξ 0 = ((u 0).val : ℝ)/k - ((v 0).val : ℝ)/k := by
    have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
    simp only [ξ,switchFreqCode]
    rw [hl]
    push_cast
    field_simp [hk] <;> ring
  apply Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 11))
  have he (b : Fin k) :
      f 0 b = Complex.exp (2*Real.pi*Complex.I *
        ((((u 0).val : ℝ)-(v 0).val)/k)*(b.val : ℝ)) := by
    unfold f
    rw [hξ]
    congr 1
    push_cast
    ring
  simp_rw [he]
  simpa only [Complex.ofReal_mul] using NDS_switch_digitSum_zero k (u 0) (v 0) huv

/-- This is not a fixed common-spectrum lift: chooseL can change
with the first high digit, while chooseA can vary over ALL digits.
The 316 equal cross coefficients permit this independence. -/
theorem NDS_axis_highdigit_gridPair {k : ℕ} (hk : 0 < k)
    (chooseA : SwitchDigit 11 k → Fin 2) (chooseL : Fin k → Fin 6) :
    gridPair (k*2) (axisLiftCarrier chooseA) (axisLiftSpectrum chooseL) := by
  letI : NeZero k := ⟨hk.ne'⟩
  have hc := NDS_axis_lift_carrier_card hk chooseA
  have hL := NDS_axis_lift_spectrum_card chooseL
  refine ⟨Nat.mul_pos hk (by decide),?_,?_,?_,hc.trans hL.symm,?_⟩
  · intro a ha i
    change a ∈ (Finset.univ.sigma (fun b => axisCarrier (chooseA b))).image switchCarrierCode at ha
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    have h := (NDS_axis_family_spectral (chooseA p.1) 0).2.1 _
      (Finset.mem_sigma.mp hp).2 i
    have hb := (p.1 i).isLt
    change k*p.2 i+(p.1 i).val < k*2
    have hcases : p.2 i = 0 ∨ p.2 i = 1 := by omega
    rcases hcases with he | he <;> rw [he] <;> omega
  · intro a ha i
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    have h := (NDS_axis_family_spectral 0 (chooseL (p.1 0))).2.2.1 _
      (Finset.mem_sigma.mp hp).2 i
    have hb := (p.1 i).isLt
    change 2*(p.1 i).val+p.2 i < k*2
    omega
  · rw [hc]
    positivity
  · intro x hx y hy hne
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨p',hp',rfl⟩ := Finset.mem_image.mp hy
    rcases p with ⟨u,l⟩
    rcases p' with ⟨v,l'⟩
    have hmem : l ∈ axisSpectrum (chooseL (u 0)) := (Finset.mem_sigma.mp hp).2
    have hmem' : l' ∈ axisSpectrum (chooseL (v 0)) := (Finset.mem_sigma.mp hp').2
    let ξ : X 11 := fun i => ((switchFreqCode 2 ⟨u,l⟩ i : ℝ)-
      (switchFreqCode 2 ⟨v,l'⟩ i : ℝ))/((k*2 : ℕ) : ℝ)
    let inner (b : SwitchDigit 11 k) : ℂ :=
      ∑ a ∈ axisCarrier (chooseA b), exponentialCharacter
        (fun i => ((l i : ℝ)-(l' i : ℝ))/2) (fun i => (a i : ℝ))
    change (∑ a ∈ axisLiftCarrier chooseA, exponentialCharacter ξ (fun i => (a i : ℝ))) = 0
    rw [axisLiftCarrier,switchCarrier,Finset.sum_image (NDS_switchCarrier_inj hk).injOn,
      Finset.sum_sigma]
    have hs (b : SwitchDigit 11 k) :
        (∑ a ∈ axisCarrier (chooseA b), exponentialCharacter ξ
          (fun i => (switchCarrierCode ⟨b,a⟩ i : ℝ))) =
        inner b * exponentialCharacter ξ (fun i => (b i).val) := by
      unfold inner
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun a _ => NDS_switch_phase (by decide) hk a l l' b u v)
    simp_rw [hs]
    by_cases hll : l = l'
    · subst l'
      have huv : u ≠ v := by
        intro he
        exact hne (by subst v; rfl)
      have hξ : ξ = fun i => ((u i).val : ℝ)/k-((v i).val : ℝ)/k := by
        funext i
        have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
        simp only [ξ,switchFreqCode]
        push_cast
        field_simp [hkr] <;> ring
      have hi (b : SwitchDigit 11 k) : inner b = (24:ℂ) := by
        simp [inner,exponentialCharacter,NDS_axis_cards.1]
      simp_rw [hi]
      rw [← Finset.mul_sum,hξ,NDS_switch_fullDigit_zero u v huv,mul_zero]
    · by_cases hsel : chooseL (u 0) = chooseL (v 0)
      · have hi (b : SwitchDigit 11 k) : inner b = 0 := by
          have hp := (NDS_gridPair_iff_cyclotomic _ _ _).mpr
            (NDS_axis_family_spectral (chooseA b) (chooseL (u 0)))
          exact hp.2.2.2.2.2 l hmem l' (by rwa [hsel]) hll
        simp [hi]
      · by_cases hbit : l 0 = l' 0
        · have huv : u 0 ≠ v 0 := fun h => hsel (congrArg chooseL h)
          let z : ℂ := ∑ a ∈ axisCarrier 0, exponentialCharacter
            (fun i => ((l i : ℝ)-(l' i : ℝ))/2) (fun i => (a i : ℝ))
          have hi (b : SwitchDigit 11 k) : inner b = z := by
            rcases (show ∀ t : Fin 2, t = 0 ∨ t = 1 from by decide) (chooseA b) with h | h
            · simp [inner,z,h]
            · simpa [inner,z,h] using
                (NDS_axis_cross_equal _ _ hsel l l' hmem hmem' hbit).symm
          simp_rw [hi]
          rw [← Finset.mul_sum,NDS_axis_digit_zero u v l l' huv hbit,mul_zero]
        · have hi (b : SwitchDigit 11 k) : inner b = 0 := by
            have hd := NDS_axis_cross_zero (chooseA b) _ _ l l' hmem hmem' hbit
            exact (NDS_gridMask_zero_iff 2 (by decide) _ l l'
              ((NDS_axis_family_spectral 0 (chooseL (v 0))).2.2.1 l' hmem')).mp hd
          simp [hi]

theorem NDS_axis_highdigit_spectral {k : ℕ} (hk : 0 < k)
    (chooseA : SwitchDigit 11 k → Fin 2) (chooseL : Fin k → Fin 6) :
    gridCyclotomicPair (k*2) (axisLiftCarrier chooseA) (axisLiftSpectrum chooseL) :=
  (NDS_gridPair_iff_cyclotomic _ _ _).mp (NDS_axis_highdigit_gridPair hk chooseA chooseL)

/-- The selected lift has no complete old low-residue class, exactly
because no base frequency lies in all six common spectra. -/
theorem NDS_axis_lift_omit_residue {k : ℕ} (chooseL : Fin k → Fin 6)
    (honto : Function.Surjective chooseL) (l : GridIndex 11) (hl : ∀ i, l i < 2) :
    ∃ u : SwitchDigit 11 k, switchFreqCode 2 ⟨u,l⟩ ∉ axisLiftSpectrum chooseL := by
  obtain ⟨s,hs⟩ := NDS_axis_empty_intersection l
  obtain ⟨b,hb⟩ := honto s
  let u : SwitchDigit 11 k := fun _ => b
  refine ⟨u,?_⟩
  intro hm
  obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hm
  have hpBound := (NDS_axis_family_spectral 0 (chooseL (p.1 0))).2.2.1 p.2
    (Finset.mem_sigma.mp hp).2
  have hh := NDS_axis_code_eq p ⟨u,l⟩ hpBound hl he
  rw [hh] at hp
  have hm' := (Finset.mem_sigma.mp hp).2
  apply hs
  simpa [u,hb] using hm'

/-- Concrete radix-six selected spectrum, with no inherited full
residue coset and independent Boolean carrier choice per digit. -/
theorem NDS_axis_radixSix (chooseA : SwitchDigit 11 6 → Fin 2) :
    gridCyclotomicPair 12 (axisLiftCarrier chooseA)
      (axisLiftSpectrum (fun b : Fin 6 => b)) ∧
    ∀ l : GridIndex 11, (∀ i, l i < 2) →
      ∃ u : SwitchDigit 11 6, switchFreqCode 2 ⟨u,l⟩ ∉
        axisLiftSpectrum (fun b : Fin 6 => b) := by
  exact ⟨NDS_axis_highdigit_spectral (by decide) chooseA _,
    fun l hl => NDS_axis_lift_omit_residue _ (fun s => ⟨s,rfl⟩) l hl⟩

#print axioms NDS_axis_digit_zero
#print axioms NDS_axis_highdigit_spectral
#print axioms NDS_axis_lift_omit_residue
#print axioms NDS_axis_radixSix

end NowhereDenseSpectralNative
