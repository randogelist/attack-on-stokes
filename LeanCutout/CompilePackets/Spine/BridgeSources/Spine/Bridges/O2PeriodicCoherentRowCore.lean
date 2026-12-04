import Spine.Bridges.O2PeriodicHighShellCore
import Spine.Bridges.O2PeriodicFilteredFlux
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# O2: sign-sensitive coherent row core

Normalize the positive radially oriented native transfer by its
conservative/advective three-amplitude majorant. The positive part
of a capped transfer has the exact resulting coherence factor.
Finite rowwise Cauchy-Schwarz, with both large-frequency slots paid
separately, is the dimension-independent accumulation mechanism.

The full ordered native row partition and late-window realization
remain separate. See endpoints/O2_COHERENT_TRIAD_DIMENSION.md.
This is source preparation, not a native compiler receipt.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace AttackOnStokes.Bridges.O2PeriodicCoherentRowCore

open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators InnerProductSpace
open D3_QFB.EnergyPath WeakQFDimensional O2PeriodicSignedWork
open O2PeriodicTriadSwap O2PeriodicConvectionReadout
open O2PeriodicCappedEnergyCore O2PeriodicMixedShift

noncomputable section

def radialPositive (r s T : ℝ) : ℝ :=
  if s<r then max 0 T else if r<s then max 0 (-T) else 0

theorem radialPositive_nonneg (r s T : ℝ) :
    0 ≤ radialPositive r s T := by
  unfold radialPositive
  split_ifs <;> first | exact le_max_left _ _ | exact le_rfl

theorem radialPositive_le_abs (r s T : ℝ) :
    radialPositive r s T ≤ |T| := by
  unfold radialPositive
  split_ifs
  · exact max_le (abs_nonneg _) (le_abs_self _)
  · exact max_le (abs_nonneg _) (by linarith only [neg_abs_le T])
  · exact abs_nonneg _

theorem radialPositive_swap (r s T : ℝ) :
    radialPositive s r (-T)=radialPositive r s T := by
  rcases lt_trichotomy r s with h | h | h
  · simp [radialPositive,h,not_lt_of_ge h.le]
  · subst s
    simp [radialPositive]
  · simp [radialPositive,h,not_lt_of_ge h.le]

def coherence (r s T P : ℝ) : ℝ :=
  if 0<P then radialPositive r s T/P else 0

theorem coherence_nonneg (r s T P : ℝ) :
    0 ≤ coherence r s T P := by
  unfold coherence
  split_ifs with h
  · exact div_nonneg (radialPositive_nonneg r s T) h.le
  · exact le_rfl

theorem coherence_le_one {r s T P : ℝ} (h : |T| ≤ P) :
    coherence r s T P ≤ 1 := by
  unfold coherence
  split_ifs with hp
  · exact (div_le_iff₀ hp).mpr (by simpa using (radialPositive_le_abs r s T).trans h)
  · exact zero_le_one

theorem coherence_mul {r s T P : ℝ} (h : |T| ≤ P) :
    coherence r s T P*P=radialPositive r s T := by
  unfold coherence
  split_ifs with hp
  · exact div_mul_cancel₀ _ hp.ne'
  · have H := (radialPositive_le_abs r s T).trans h
    have H' := radialPositive_nonneg r s T
    simp only [zero_mul]
    linarith only [H,H',le_of_not_gt hp]

theorem coherence_swap (r s T P : ℝ) :
    coherence s r (-T) P=coherence r s T P := by
  unfold coherence
  rw [radialPositive_swap]

private theorem positive_mul {c x : ℝ} (hc : 0 ≤ c) :
    max 0 (c*x)=c*max 0 x := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_right (mul_nonneg hc hx),max_eq_right hx]
  · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos hc (le_of_not_ge hx)),
      max_eq_left (le_of_not_ge hx),mul_zero]

/-- The radial orientation is independent of the chosen cap radius.
Only increasing radial energy transfer is charged. -/
theorem positive_cap_factor (q : ℕ) {R r s T : ℝ}
    (hR : 0 ≤ R) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    max 0 ((1/2:ℝ)*(capWeight q R r-capWeight q R s)*T) =
      (|capWeight q R r-capWeight q R s|/2)*radialPositive r s T := by
  rcases lt_trichotomy r s with h | h | h
  · have H : capWeight q R r ≤ capWeight q R s :=
      min_le_min (pow_le_pow_left₀ hr h.le _) le_rfl
    have hd : 0 ≤ (capWeight q R s-capWeight q R r)/2 := by linarith
    have eq : (1/2:ℝ)*(capWeight q R r-capWeight q R s)*T =
        ((capWeight q R s-capWeight q R r)/2)*(-T) := by ring
    rw [eq,positive_mul hd,abs_of_nonpos (sub_nonpos.mpr H)]
    simp only [radialPositive,not_lt_of_ge h.le,h,if_false,if_true]
    ring
  · subst s
    simp [radialPositive]
  · have H : capWeight q R s ≤ capWeight q R r :=
      min_le_min (pow_le_pow_left₀ hs h.le _) le_rfl
    have hd : 0 ≤ (capWeight q R r-capWeight q R s)/2 := by linarith
    have eq : (1/2:ℝ)*(capWeight q R r-capWeight q R s)*T =
        ((capWeight q R r-capWeight q R s)/2)*T := by ring
    rw [eq,positive_mul hd,abs_of_nonneg (sub_nonneg.mpr H)]
    simp [radialPositive,h]

theorem positive_cap_coherence (q : ℕ) {R r s T P : ℝ}
    (hR : 0 ≤ R) (hr : 0 ≤ r) (hs : 0 ≤ s) (h : |T| ≤ P) :
    max 0 ((1/2:ℝ)*(capWeight q R r-capWeight q R s)*T) =
      (|capWeight q R r-capWeight q R s|/2)*(coherence r s T P*P) := by
  rw [coherence_mul h]
  exact positive_cap_factor q hR hr hs

/-- Finite Cauchy-Schwarz for a coherence row. G is its squared-count
radius, U is the actual available low-shell L2 amplitude. -/
theorem coherent_row_cauchy {ι : Type*} (F : Finset ι)
    (γ A : ι → ℝ) {G U : ℝ} (hG : 0 ≤ G) (hU : 0 ≤ U)
    (row : (∑ i ∈ F,γ i^2) ≤ G^2)
    (energy : (∑ i ∈ F,A i^2) ≤ U^2) :
    (∑ i ∈ F,γ i*A i) ≤ G*U := by
  have H := Finset.sum_mul_sq_le_sq_mul_sq F γ A
  have K := mul_le_mul row energy
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg G)
  have L : (∑ i ∈ F,γ i*A i)^2 ≤ (G*U)^2 := by
    rw [mul_pow]
    exact H.trans K
  exact le_of_sq_le_sq L (mul_nonneg hG hU)

/-- Pay one fixed-high-frequency fiber at a time. This avoids
multiplying the full high energy by every small-slot frequency. -/
theorem finite_coherent_fibers {ι κ : Type*} [DecidableEq κ]
    (P : Finset ι) (F : Finset κ) (v : ι → κ)
    (maps : ∀ i ∈ P,v i ∈ F)
    (γ A : ι → ℝ) (D : κ → ℝ) (hD : ∀ k,0 ≤ D k)
    {G U : ℝ} (hG : 0 ≤ G) (hU : 0 ≤ U)
    (row : ∀ k ∈ F,(∑ i ∈ P.filter (fun i => v i=k),γ i^2) ≤ G^2)
    (energy : ∀ k ∈ F,(∑ i ∈ P.filter (fun i => v i=k),A i^2) ≤ U^2) :
    (∑ i ∈ P,γ i*A i*D (v i)) ≤
      (G*U)*(∑ k ∈ F,D k) := by
  classical
  calc
    _ = ∑ k ∈ F,∑ i ∈ P.filter (fun i => v i=k),γ i*A i*D (v i) :=
      (Finset.sum_fiberwise_of_maps_to maps _).symm
    _ = ∑ k ∈ F,(∑ i ∈ P.filter (fun i => v i=k),γ i*A i)*D k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    _ ≤ ∑ k ∈ F,(G*U)*D k := Finset.sum_le_sum (fun k hk =>
      mul_le_mul_of_nonneg_right
        (coherent_row_cauchy _ γ A hG hU (row k hk) (energy k hk)) (hD k))
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- Both larger slots must have the row bound. There is no assumption
of critical Hilbert finiteness of the velocity. -/
theorem two_coherent_fibers {ι κ : Type*} [DecidableEq κ]
    (P : Finset ι) (F₁ F₂ : Finset κ) (v₁ v₂ : ι → κ)
    (maps₁ : ∀ i ∈ P,v₁ i ∈ F₁) (maps₂ : ∀ i ∈ P,v₂ i ∈ F₂)
    (γ A : ι → ℝ) (D : κ → ℝ) (hD : ∀ k,0 ≤ D k)
    {G U C : ℝ} (hG : 0 ≤ G) (hU : 0 ≤ U) (hC : 0 ≤ C)
    (row₁ : ∀ k ∈ F₁,(∑ i ∈ P.filter (fun i => v₁ i=k),γ i^2) ≤ G^2)
    (row₂ : ∀ k ∈ F₂,(∑ i ∈ P.filter (fun i => v₂ i=k),γ i^2) ≤ G^2)
    (energy₁ : ∀ k ∈ F₁,(∑ i ∈ P.filter (fun i => v₁ i=k),A i^2) ≤ U^2)
    (energy₂ : ∀ k ∈ F₂,(∑ i ∈ P.filter (fun i => v₂ i=k),A i^2) ≤ U^2)
    (W : ι → ℝ)
    (dom : ∀ i ∈ P,W i ≤ C*(γ i*A i*(D (v₁ i)+D (v₂ i)))) :
    (∑ i ∈ P,W i) ≤ C*(G*U)*((∑ k ∈ F₁,D k)+(∑ k ∈ F₂,D k)) := by
  classical
  have H₁ := finite_coherent_fibers P F₁ v₁ maps₁ γ A D hD hG hU row₁ energy₁
  have H₂ := finite_coherent_fibers P F₂ v₂ maps₂ γ A D hD hG hU row₂ energy₂
  calc
    _ ≤ ∑ i ∈ P,C*(γ i*A i*(D (v₁ i)+D (v₂ i))) :=
      Finset.sum_le_sum dom
    _ = C*((∑ i ∈ P,γ i*A i*D (v₁ i))+
      (∑ i ∈ P,γ i*A i*D (v₂ i))) := by
      rw [← Finset.mul_sum]
      simp only [mul_add,Finset.sum_add_distrib]
    _ ≤ C*((G*U)*(∑ k ∈ F₁,D k)+(G*U)*(∑ k ∈ F₂,D k)) :=
      mul_le_mul_of_nonneg_left (add_le_add H₁ H₂) hC
    _ = _ := by ring

/-- The actual transfer denominator keeps both derivative bounds.
This is a finite-dimensional coefficient identity, not a formal
unrestricted cubic series. -/
def nativeMajorant (d : ℕ) (u : Field (periodic d)) (x : Pair d) : ℝ :=
  2*min (waveRadius d x.1) (waveRadius d (x.1-x.2))*
    ‖torusFourier d u x.1‖*‖torusFourier d u x.2‖*
      ‖torusFourier d u (x.1-x.2)‖

theorem native_transfer_majorant {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) {t : ℝ} (ht : 0 ≤ t) (x : Pair d) :
    |transfer d (p.1 t) x| ≤ nativeMajorant d (p.1 t) x := by
  rcases x with ⟨k,j⟩
  let u := p.1 t
  have H : ‖forceTerm d u k j‖ ≤
      min (waveRadius d k) (waveRadius d (k-j))*
        (‖torusFourier d u j‖*‖torusFourier d u (k-j)‖) := by
    by_cases h : waveRadius d k ≤ waveRadius d (k-j)
    · rw [min_eq_left h]
      exact forceTerm_bound d u k j
    · rw [min_eq_right (le_of_not_ge h)]
      exact forceTerm_advective_bound p ht k j
  unfold transfer nativeMajorant
  simp only [Prod.fst,Prod.snd,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have K := norm_inner_le_norm (𝕜:=ℝ) (forceTerm d u k j) (torusFourier d u k)
  rw [Real.norm_eq_abs] at K
  calc
    _ ≤ 2*(‖forceTerm d u k j‖*‖torusFourier d u k‖) :=
      mul_le_mul_of_nonneg_left K (by norm_num)
    _ ≤ 2*((min (waveRadius d k) (waveRadius d (k-j))*
      (‖torusFourier d u j‖*‖torusFourier d u (k-j)‖))*‖torusFourier d u k‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right H (norm_nonneg _)) (by norm_num)
    _ = _ := by dsimp [u]; ring

def nativeCoherence (d : ℕ) (u : Field (periodic d)) (x : Pair d) : ℝ :=
  coherence (waveRadius d x.1) (waveRadius d (x.1-x.2))
    (transfer d u x) (nativeMajorant d u x)

theorem native_positive_cap_factor {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (q : ℕ) {t R : ℝ}
    (ht : 0 ≤ t) (hR : 0 ≤ R) (x : Pair d) :
    max 0 (capDifference d q R (p.1 t) x) =
      (|capWeight q R (waveRadius d x.1)-
          capWeight q R (waveRadius d (x.1-x.2))|/2)*
        (nativeCoherence d (p.1 t) x*nativeMajorant d (p.1 t) x) :=
  positive_cap_coherence q hR (waveRadius_nonneg d x.1)
    (waveRadius_nonneg d (x.1-x.2)) (native_transfer_majorant p ht x)

#check @positive_cap_coherence
#check @coherent_row_cauchy
#check @two_coherent_fibers
#check @native_positive_cap_factor

end
end AttackOnStokes.Bridges.O2PeriodicCoherentRowCore
