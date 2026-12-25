import NOWHERE_DENSE_SPECTRAL_SET.NonmonotoneArithmeticClosure
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Exact finite spectral fiber switching. No assertion of an infinite
hole-preserving tower. The phase factorization is the finite-ring
character-product identity, with the native DFT donor for full digits. -/
set_option autoImplicit false
noncomputable section

namespace NowhereDenseSpectralNative

open scoped BigOperators Matrix ENNReal
open Complex

abbrev SwitchDigit (d k : ℕ) := Fin d → Fin k

private theorem switch_digit_unique {k a a' b b' : ℕ}
    (hk : 0 < k) (hb : b < k) (hb' : b' < k)
    (h : k*a+b = k*a'+b') : a = a' ∧ b = b' := by
  have hm := congrArg (fun x : ℕ => x % k) h
  have hd : b = b' := by
    simpa only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hb,
      Nat.mod_eq_of_lt hb'] using hm
  have hdiv := congrArg (fun x : ℕ => x / k) h
  have ha : a = a' := by
    simpa only [Nat.mul_comm k a, Nat.mul_comm k a', Nat.mul_add_div hk,
      Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hb', add_zero] using hdiv
  exact ⟨ha,hd⟩

def switchCarrierCode {d k : ℕ} (p : Σ _ : SwitchDigit d k, GridIndex d) :
    GridIndex d := fun i => k*p.2 i+(p.1 i).val

def switchFreqCode {d k : ℕ} (q : ℕ)
    (p : Σ _ : SwitchDigit d k, GridIndex d) : GridIndex d :=
  fun i => q*(p.1 i).val+p.2 i

def switchCarrier {d k : ℕ} (A : SwitchDigit d k → Finset (GridIndex d)) :
    Finset (GridIndex d) :=
  (Finset.univ.sigma A).image switchCarrierCode

def switchSpectrum {d k : ℕ} (q : ℕ) (L : Finset (GridIndex d)) :
    Finset (GridIndex d) :=
  ((Finset.univ : Finset (SwitchDigit d k)).sigma (fun _ => L)).image
    (switchFreqCode q)

theorem NDS_switchCarrier_inj {d k : ℕ} (hk : 0 < k) :
    Function.Injective (switchCarrierCode (d := d) (k := k)) := by
  intro p p' h
  have H (i : Fin d) : p.2 i = p'.2 i ∧ (p.1 i).val = (p'.1 i).val :=
    switch_digit_unique hk (p.1 i).isLt (p'.1 i).isLt (congrFun h i)
  have he : p.1 = p'.1 := funext (fun i => Fin.ext (H i).2)
  have he' : p.2 = p'.2 := funext (fun i => (H i).1)
  cases p
  cases p'
  simp_all

theorem NDS_switchFreq_inj {d k q : ℕ} (hq : 0 < q)
    (L : Finset (GridIndex d)) (hL : ∀ l ∈ L, ∀ i, l i < q) :
    Set.InjOn (switchFreqCode (k := k) q)
      (↑((Finset.univ : Finset (SwitchDigit d k)).sigma (fun _ => L)) :
        Set (Σ _ : SwitchDigit d k, GridIndex d)) := by
  intro p hp p' hp' h
  have hpL : p.2 ∈ L := (Finset.mem_sigma.mp hp).2
  have hp'L : p'.2 ∈ L := (Finset.mem_sigma.mp hp').2
  have H (i : Fin d) : (p.1 i).val = (p'.1 i).val ∧ p.2 i = p'.2 i :=
    switch_digit_unique hq (hL _ hpL i) (hL _ hp'L i) (congrFun h i)
  have he : p.1 = p'.1 := funext (fun i => Fin.ext (H i).1)
  have he' : p.2 = p'.2 := funext (fun i => (H i).2)
  cases p
  cases p'
  simp_all

/-- Scalar native FRONTIER_WITNESS DFT orthogonality, without its normalization. -/
theorem NDS_switch_digitSum_zero (k : ℕ) [NeZero k] (u v : Fin k)
    (hne : u ≠ v) :
    (∑ b : Fin k, Complex.exp (2*Real.pi*Complex.I *
      ((((u.val : ℝ)-(v.val : ℝ))/k)*(b.val : ℝ) : ℝ))) = 0 := by
  let F := BugeaudDurand.PrimeDFT.fourier
    (BugeaudDurand.PrimeDFT.grid k 0)
  have hg := congrFun (congrFun (BugeaudDurand.PrimeDFT.gram_grid k 0) v) u
  change (Fᴴ * F) v u = (1 : Matrix (Fin k) (Fin k) ℂ) v u at hg
  rw [Matrix.one_apply_ne hne.symm, Matrix.mul_apply] at hg
  have hentry (b : Fin k) : Fᴴ v b * F b u =
      (k : ℂ)⁻¹ * Complex.exp (2*Real.pi*Complex.I *
        ((((u.val : ℝ)-(v.val : ℝ))/k)*(b.val : ℝ) : ℝ)) := by
    have hs : (↑(Real.sqrt (k : ℝ)) : ℂ)⁻¹ *
        (↑(Real.sqrt (k : ℝ)) : ℂ)⁻¹ = (k : ℂ)⁻¹ := by
      rw [← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg k),
        Complex.ofReal_natCast]
    simp only [F, BugeaudDurand.PrimeDFT.fourier, BugeaudDurand.PrimeDFT.grid,
      Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def, map_mul, map_inv₀,
      ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I, add_zero]
    rw [mul_mul_mul_comm, hs, ← Complex.exp_add]
    refine congrArg (fun z : ℂ => (k : ℂ)⁻¹ * Complex.exp z) ?_
    have hk : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
    push_cast
    field_simp [hk] <;> ring
  simp_rw [hentry, ← Finset.mul_sum] at hg
  exact (mul_eq_zero.mp hg).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne k)))

theorem NDS_switch_fullDigit_zero {d k : ℕ} [NeZero k]
    (u v : SwitchDigit d k) (hne : u ≠ v) :
    (∑ b : SwitchDigit d k, exponentialCharacter
      (fun i => ((u i).val : ℝ)/k-((v i).val : ℝ)/k)
      (fun i => (b i).val)) = 0 := by
  let f (i : Fin d) (b : Fin k) : ℂ :=
    Complex.exp (2*Real.pi*Complex.I *
      ((((u i).val : ℝ)-((v i).val : ℝ))/k*(b.val : ℝ) : ℝ))
  have hfac (b : SwitchDigit d k) : exponentialCharacter
      (fun i => ((u i).val : ℝ)/k-((v i).val : ℝ)/k)
      (fun i => (b i).val) = ∏ i, f i (b i) := by
    unfold exponentialCharacter f
    rw [← Complex.exp_sum]
    congr 1
    rw [Complex.ofReal_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  simp_rw [hfac]
  rw [← Fintype.prod_sum]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (NDS_switch_digitSum_zero k (u i) (v i) hi)

/-- Exact mixed-radix phase factorization; the cross term is an integer. -/
theorem NDS_switch_phase {d k q : ℕ} (hq : 0 < q) (hk : 0 < k)
    (a l l' : GridIndex d) (b u v : SwitchDigit d k) :
    exponentialCharacter
      (fun i => ((switchFreqCode q ⟨u,l⟩ i : ℝ)-
        (switchFreqCode q ⟨v,l'⟩ i : ℝ))/(k*q))
      (fun i => (switchCarrierCode ⟨b,a⟩ i : ℝ)) =
    exponentialCharacter (fun i => ((l i : ℝ)-(l' i : ℝ))/q)
      (fun i => (a i : ℝ)) *
    exponentialCharacter
      (fun i => ((switchFreqCode q ⟨u,l⟩ i : ℝ)-
        (switchFreqCode q ⟨v,l'⟩ i : ℝ))/(k*q))
      (fun i => (b i).val) := by
  have hqr : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  let z : ℤ := ∑ i, (((u i).val : ℤ)-((v i).val : ℤ))*(a i : ℤ)
  have H : (∑ i, ((switchFreqCode q ⟨u,l⟩ i : ℝ)-
        (switchFreqCode q ⟨v,l'⟩ i : ℝ))/(k*q) *
        (switchCarrierCode ⟨b,a⟩ i : ℝ)) =
      (∑ i, ((l i : ℝ)-(l' i : ℝ))/q*(a i : ℝ)) +
      (∑ i, ((switchFreqCode q ⟨u,l⟩ i : ℝ)-
        (switchFreqCode q ⟨v,l'⟩ i : ℝ))/(k*q)*(b i).val) + z := by
    simp only [z, Int.cast_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [switchFreqCode,switchCarrierCode]
    push_cast
    field_simp [hqr,hkr] <;> ring
  unfold exponentialCharacter
  rw [H]
  push_cast
  rw [mul_add,mul_add,Complex.exp_add,Complex.exp_add]
  have hz : Complex.exp (2*Real.pi*Complex.I*(z : ℂ)) = 1 := by
    rw [mul_comm]
    exact Complex.exp_int_mul_two_pi_mul_I z
  rw [hz,mul_one]

theorem NDS_switchCarrier_card {d k : ℕ} (hk : 0 < k)
    (A : SwitchDigit d k → Finset (GridIndex d)) (L : Finset (GridIndex d))
    (hcard : ∀ b, (A b).card = L.card) :
    (switchCarrier A).card = k^d * L.card := by
  rw [switchCarrier,Finset.card_image_of_injOn (NDS_switchCarrier_inj hk).injOn,
    Finset.card_sigma]
  simp [hcard,Fintype.card_pi]

theorem NDS_switchSpectrum_card {d k q : ℕ} (hq : 0 < q)
    (L : Finset (GridIndex d)) (hL : ∀ l ∈ L, ∀ i, l i < q) :
    (switchSpectrum (k := k) q L).card = k^d * L.card := by
  rw [switchSpectrum,Finset.card_image_of_injOn (NDS_switchFreq_inj hq L hL),
    Finset.card_sigma]
  simp [Fintype.card_pi]

/-- Every mixed-radix fiber may choose its own carrier with the same L.
Exact cyclotomic spectrality of the resulting finite grid. -/
theorem NDS_gridPair_fiberSwitch {d k q : ℕ} (hq : 0 < q) (hk : 0 < k)
    (A : SwitchDigit d k → Finset (GridIndex d)) (L : Finset (GridIndex d))
    (hp : ∀ b, gridPair q (A b) L) :
    gridPair (k*q) (switchCarrier A) (switchSpectrum (k := k) q L) := by
  letI : NeZero k := ⟨hk.ne'⟩
  let b₀ : SwitchDigit d k := fun _ => ⟨0,hk⟩
  have hL := (hp b₀).2.2.1
  have hpos : 0 < L.card := by
    rw [← (hp b₀).2.2.2.2.1]
    exact (hp b₀).2.2.2.1
  have hcard : ∀ b, (A b).card = L.card := fun b => (hp b).2.2.2.2.1
  have hc := NDS_switchCarrier_card hk A L hcard
  have hl := NDS_switchSpectrum_card (k := k) hq L hL
  refine ⟨Nat.mul_pos hk hq,?_,?_,?_,hc.trans hl.symm,?_⟩
  · intro x hx i
    obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp hx
    have ha := (hp p.1).2.1 p.2 (Finset.mem_sigma.mp hp').2 i
    have hb := (p.1 i).isLt
    change k*p.2 i+(p.1 i).val < k*q
    calc
      _ < k*p.2 i+k := Nat.add_lt_add_left hb _
      _ = k*(p.2 i+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt ha)
  · intro x hx i
    obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp hx
    have ha := hL p.2 (Finset.mem_sigma.mp hp').2 i
    have hb := (p.1 i).isLt
    change q*(p.1 i).val+p.2 i < k*q
    calc
      _ < q*(p.1 i).val+q := Nat.add_lt_add_left ha _
      _ = q*((p.1 i).val+1) := by ring
      _ ≤ q*k := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hb)
      _ = _ := Nat.mul_comm _ _
  · rw [hc]
    exact Nat.mul_pos (Nat.pow_pos hk) hpos
  · intro x hx y hy hne
    obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨p',hp'',rfl⟩ := Finset.mem_image.mp hy
    rcases p with ⟨u,l⟩
    rcases p' with ⟨v,l'⟩
    have hmem : l ∈ L := (Finset.mem_sigma.mp hp').2
    have hmem' : l' ∈ L := (Finset.mem_sigma.mp hp'').2
    let ξ : X d := fun i => ((switchFreqCode q ⟨u,l⟩ i : ℝ)-
      (switchFreqCode q ⟨v,l'⟩ i : ℝ))/(k*q)
    change (∑ a ∈ switchCarrier A, exponentialCharacter ξ (fun i => (a i : ℝ))) = 0
    rw [switchCarrier,Finset.sum_image (NDS_switchCarrier_inj hk).injOn,
      Finset.sum_sigma']
    have hsplit (b : SwitchDigit d k) :
        (∑ a ∈ A b, exponentialCharacter ξ
          (fun i => (switchCarrierCode ⟨b,a⟩ i : ℝ))) =
        (∑ a ∈ A b, exponentialCharacter
          (fun i => ((l i : ℝ)-(l' i : ℝ))/q) (fun i => (a i : ℝ))) *
          exponentialCharacter ξ (fun i => (b i).val) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun a _ => NDS_switch_phase hq hk a l l' b u v)
    simp_rw [hsplit]
    by_cases hll : l = l'
    · subst l'
      have huv : u ≠ v := by
        intro he
        exact hne (by subst v; rfl)
      have hξ : ξ = fun i => ((u i).val : ℝ)/k-((v i).val : ℝ)/k := by
        funext i
        have hqr : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
        have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
        simp only [ξ,switchFreqCode]
        push_cast
        field_simp [hqr,hkr] <;> ring
      have hinner (b : SwitchDigit d k) :
          (∑ a ∈ A b, exponentialCharacter
            (fun i => ((l i : ℝ)-(l i : ℝ))/q) (fun i => (a i : ℝ))) =
          (L.card : ℂ) := by
        simp [exponentialCharacter,hcard]
      simp_rw [hinner]
      rw [← Finset.mul_sum,hξ,NDS_switch_fullDigit_zero u v huv,mul_zero]
    · have hzero (b : SwitchDigit d k) :
          (∑ a ∈ A b, exponentialCharacter
            (fun i => ((l i : ℝ)-(l' i : ℝ))/q) (fun i => (a i : ℝ))) = 0 :=
        (hp b).2.2.2.2.2 l hmem l' hmem' hll
      simp [hzero]

theorem NDS_gridCyclotomic_fiberSwitch {d k q : ℕ} (hq : 0 < q) (hk : 0 < k)
    (A : SwitchDigit d k → Finset (GridIndex d)) (L : Finset (GridIndex d))
    (hp : ∀ b, gridCyclotomicPair q (A b) L) :
    gridCyclotomicPair (k*q) (switchCarrier A) (switchSpectrum (k := k) q L) :=
  (NDS_gridPair_iff_cyclotomic _ _ _).mp
    (NDS_gridPair_fiberSwitch hq hk A L
      (fun b => (NDS_gridPair_iff_cyclotomic _ _ _).mpr (hp b)))

#print axioms NDS_switch_digitSum_zero
#print axioms NDS_switch_fullDigit_zero
#print axioms NDS_switch_phase
#print axioms NDS_switchCarrier_card
#print axioms NDS_gridPair_fiberSwitch
#print axioms NDS_gridCyclotomic_fiberSwitch

end NowhereDenseSpectralNative
