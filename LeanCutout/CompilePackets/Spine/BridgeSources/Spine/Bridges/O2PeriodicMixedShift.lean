import Spine.Bridges.O2PeriodicCapCalibration

/-!
# O2: finite mixed-frequency majorants independent of the cap

For each low mode, use a finite shift of the capped modal dissipation.
The estimates apply to the actual Fourier coefficients and require only
a genuine HasSum for the bounded capped dissipation. Zero modes are
omitted, as in the native mean-zero energy. All three mixed types are
estimated by nonnegative finite sums; no infinite cubic cancellation
or unbounded critical norm is assumed.

The identification of these majorants with the physical mixed signed
work uses finite-polynomial convolution and the solenoidal skew
identities, and remains a separate formal calibration. This module is
an uncompiled source candidate, not an O2 closure receipt.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace AttackOnStokes.Bridges.O2PeriodicMixedShift

open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators
open D3_QFB.EnergyPath WeakQFDimensional O2PeriodicSignedWork
open O2PeriodicKineticCalibration O2PeriodicCappedEnergyCore O2PeriodicCapCalibration

noncomputable section

def amp (d : ℕ) (u : Field (periodic d)) (k : Lattice d) : ℝ :=
  if k=0 then 0 else ‖torusFourier d u k‖

theorem amp_nonneg (d : ℕ) (u : Field (periodic d)) (k : Lattice d) :
    0 ≤ amp d u k := by
  classical
  by_cases hk : k=0 <;> simp [amp,hk]

abbrev dissMode (d q : ℕ) (R : ℝ) (u : Field (periodic d)) (k : Lattice d) :=
  capMode d q 2 R u k

theorem dissMode_formula (d q : ℕ) (R : ℝ) (u : Field (periodic d)) (k : Lattice d) :
    dissMode d q R u k =
      capWeight q R (waveRadius d k)*waveRadius d k^2*amp d u k^2 := by
  classical
  by_cases hk : k=0 <;> simp [capMode,modeSq,amp,hk,mul_assoc]

theorem waveRadius_add_le (d : ℕ) (k l : Lattice d) :
    waveRadius d (k+l) ≤ waveRadius d k+waveRadius d l := by
  have H : latticeVector d (k+l)=latticeVector d k+latticeVector d l := by
    ext i
    change ((k i+l i : ℤ):ℝ)=(k i : ℝ)+(l i : ℝ)
    exact Int.cast_add _ _
  unfold waveRadius
  rw [H,← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)

theorem amp_sq_le_diss (d q : ℕ) {R : ℝ} (hR : 1 ≤ R)
    (u : Field (periodic d)) (k : Lattice d) :
    amp d u k^2 ≤ dissMode d q R u k := by
  classical
  by_cases hk : k=0
  · simp [capMode,modeSq,amp,hk]
  · have hr := waveRadius_one d hk
    have hm : 1 ≤ capWeight q R (waveRadius d k) :=
      le_min (one_le_pow₀ hr) (one_le_pow₀ hR)
    have hsq : 1 ≤ waveRadius d k^2 := one_le_pow₀ hr
    have H : 1 ≤ capWeight q R (waveRadius d k)*waveRadius d k^2 :=
      one_le_mul_of_one_le_of_one_le hm hsq
    rw [dissMode_formula]
    exact le_mul_of_one_le_left (sq_nonneg _) H

/-- Scalar two-slot bound. The factor A permits either the differentiated
high mode (A=1) or the differentiated low mode (A=K). -/
theorem weighted_pair (q : ℕ) {R r s K a A x y : ℝ}
    (hR : 0 ≤ R) (hr : 1 ≤ r) (hs : 1 ≤ s) (hK : 0 ≤ K)
    (tri : r ≤ s+K) (ha : 0 ≤ a) (hA : 0 ≤ A) (haA : a ≤ A*s)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2*capWeight q R r*a*x*y ≤
      A*(1+K)^q*(capWeight q R s*s^2*x^2+capWeight q R r*r^2*y^2) := by
  let m := capWeight q R r
  let n := capWeight q R s
  let C := (1+K)^q
  have hm : 0 ≤ m := cap_nonneg q hR (zero_le_one.trans hr)
  have hn : 0 ≤ n := cap_nonneg q hR (zero_le_one.trans hs)
  have hC : 1 ≤ C := one_le_pow₀ (by linarith)
  have hmn : m ≤ C*n := cap_shift q hR (zero_le_one.trans hr) hs hK tri
  have hsq : 1 ≤ r^2 := one_le_pow₀ hr
  have hmr : m ≤ C*(m*r^2) := by
    calc
      m ≤ m*r^2 := le_mul_of_one_le_right hm hsq
      _ ≤ C*(m*r^2) := le_mul_of_one_le_left (mul_nonneg hm (sq_nonneg _)) hC
  have H : 2*(s*x)*y ≤ (s*x)^2+y^2 := by
    nlinarith only [sq_nonneg (s*x-y)]
  have H1 := mul_le_mul_of_nonneg_left H hm
  have H2 := mul_le_mul_of_nonneg_right hmn (sq_nonneg (s*x))
  have H3 := mul_le_mul_of_nonneg_right hmr (sq_nonneg y)
  have B : 2*m*s*x*y ≤ C*(n*s^2*x^2+m*r^2*y^2) := by
    nlinarith only [H1,H2,H3]
  calc
    _ = (2*m*x*y)*a := by dsimp [m]; ring
    _ ≤ (2*m*x*y)*(A*s) :=
      mul_le_mul_of_nonneg_left haA (by positivity)
    _ = A*(2*m*s*x*y) := by ring
    _ ≤ A*(C*(n*s^2*x^2+m*r^2*y^2)) := mul_le_mul_of_nonneg_left B hA
    _ = _ := by dsimp [C,n,m]; ring

/-- The native cap-shift majorant, including the zero-mode convention. -/
theorem physical_pair (d q : ℕ) {R K a A : ℝ} (hR : 0 ≤ R)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (ha : 0 ≤ a)
    (u : Field (periodic d)) (k l : Lattice d)
    (tri : waveRadius d k ≤ waveRadius d l+K)
    (haA : a ≤ A*waveRadius d l) :
    2*capWeight q R (waveRadius d k)*a*amp d u l*amp d u k ≤
      A*(1+K)^q*(dissMode d q R u l+dissMode d q R u k) := by
  classical
  have hD (j : Lattice d) : 0 ≤ dissMode d q R u j := capMode_nonneg d q 2 hR u j
  have hn : 0 ≤ A*(1+K)^q := mul_nonneg hA (pow_nonneg (by linarith) _)
  by_cases hk : k=0
  · simp only [amp,hk,if_true,mul_zero]
    exact mul_nonneg hn (add_nonneg (hD l) (hD k))
  by_cases hl : l=0
  · simp only [amp,hl,if_true,mul_zero,zero_mul]
    exact mul_nonneg hn (add_nonneg (hD l) (hD k))
  rw [dissMode_formula,dissMode_formula]
  exact weighted_pair q hR (waveRadius_one d hk) (waveRadius_one d hl)
    hK tri ha hA haA (amp_nonneg d u l) (amp_nonneg d u k)

/-- Any finite injective shift spends at most the full nonnegative
summable dissipation. -/
theorem finite_shift_le_total {ι κ : Type*} (F : Finset κ)
    (f : ι → ℝ) {D : ℝ} (hf : HasSum f D) (hn : ∀ k,0 ≤ f k)
    (e : κ ↪ ι) :
    (∑ k ∈ F,f (e k)) ≤ D := by
  rw [← Finset.sum_map F e f]
  exact sum_le_hasSum _ (fun k _ => hn k) hf

theorem finite_two_slots {ι κ : Type*} (F : Finset κ)
    (f : ι → ℝ) {D C : ℝ} (hf : HasSum f D) (hn : ∀ k,0 ≤ f k)
    (hC : 0 ≤ C) (e₁ e₂ : κ ↪ ι) (g : κ → ℝ)
    (dom : ∀ k ∈ F,g k ≤ C*(f (e₁ k)+f (e₂ k))) :
    (∑ k ∈ F,g k) ≤ 2*C*D := by
  calc
    _ ≤ ∑ k ∈ F,C*(f (e₁ k)+f (e₂ k)) := Finset.sum_le_sum dom
    _ = C*((∑ k ∈ F,f (e₁ k))+(∑ k ∈ F,f (e₂ k))) := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib]
    _ ≤ C*(D+D) := mul_le_mul_of_nonneg_left
      (add_le_add (finite_shift_le_total F f hf hn e₁)
        (finite_shift_le_total F f hf hn e₂)) hC
    _ = _ := by ring

def shiftSub (d : ℕ) (j : Lattice d) : Lattice d ↪ Lattice d where
  toFun k := k-j
  inj' := by
    intro k l h
    exact sub_right_inj.mp h

def shiftReverse (d : ℕ) (j : Lattice d) : Lattice d ↪ Lattice d where
  toFun k := j-k
  inj' := by
    intro k l h
    exact sub_left_inj.mp h

/-- High differentiation, with a fixed low advecting mode. -/
def advMajorant (d q : ℕ) (R : ℝ) (u : Field (periodic d))
    (j : Lattice d) (F : Finset (Lattice d)) : ℝ :=
  ∑ k ∈ F, 2*capWeight q R (waveRadius d k)*waveRadius d (k-j)*
    amp d u (k-j)*amp d u k

/-- Low differentiation, with a fixed low differentiated mode. -/
def diffMajorant (d q : ℕ) (R : ℝ) (u : Field (periodic d))
    (j : Lattice d) (F : Finset (Lattice d)) : ℝ :=
  ∑ k ∈ F, 2*capWeight q R (waveRadius d k)*waveRadius d j*
    amp d u (k-j)*amp d u k

/-- Low output after skew-symmetry moves differentiation onto that
low polynomial. The two other amplitudes can be restricted to high
frequencies; the larger full-field majorant is used here. -/
def outMajorant (d q : ℕ) (R : ℝ) (u : Field (periodic d))
    (j : Lattice d) (F : Finset (Lattice d)) : ℝ :=
  ∑ k ∈ F, 2*capWeight q R (waveRadius d j)*waveRadius d j*
    amp d u k*amp d u (j-k)

theorem advMajorant_bound (d q : ℕ) {R K D : ℝ}
    (hR : 1 ≤ R) (hK : 1 ≤ K) (u : Field (periodic d))
    (hD : HasSum (dissMode d q R u) D) (j : Lattice d)
    (hj : waveRadius d j ≤ K) (F : Finset (Lattice d)) :
    advMajorant d q R u j F ≤ 2*(1+K)^q*D := by
  have hR0 := zero_le_one.trans hR
  have hK0 := zero_le_one.trans hK
  unfold advMajorant
  apply finite_two_slots F (dissMode d q R u) hD
    (capMode_nonneg d q 2 hR0 u) (pow_nonneg (by linarith) _)
    (shiftSub d j) (Function.Embedding.refl _) 
  intro k _
  have tri : waveRadius d k ≤ waveRadius d (k-j)+K := by
    have h := waveRadius_add_le d (k-j) j
    rw [sub_add_cancel] at h
    linarith only [h,hj]
  have H := physical_pair d q hR0 hK0 (zero_le_one : (0:ℝ)≤1)
    (waveRadius_nonneg d (k-j)) u k (k-j) tri (by simp : waveRadius d (k-j) ≤ 1*waveRadius d (k-j))
  simpa [shiftSub] using H

theorem diffMajorant_bound (d q : ℕ) {R K D : ℝ}
    (hR : 1 ≤ R) (hK : 1 ≤ K) (u : Field (periodic d))
    (hD : HasSum (dissMode d q R u) D) (j : Lattice d)
    (hj : waveRadius d j ≤ K) (F : Finset (Lattice d)) :
    diffMajorant d q R u j F ≤ 2*(K*(1+K)^q)*D := by
  have hR0 := zero_le_one.trans hR
  have hK0 := zero_le_one.trans hK
  unfold diffMajorant
  apply finite_two_slots F (dissMode d q R u) hD
    (capMode_nonneg d q 2 hR0 u) (mul_nonneg hK0 (pow_nonneg (by linarith) _))
    (shiftSub d j) (Function.Embedding.refl _)
  intro k _
  by_cases hl : k-j=0
  · simp only [amp,hl,if_true,mul_zero,zero_mul]
    exact mul_nonneg (by positivity : 0 ≤ K*(1+K)^q)
      (add_nonneg (capMode_nonneg d q 2 hR0 u _) (capMode_nonneg d q 2 hR0 u _))
  have tri : waveRadius d k ≤ waveRadius d (k-j)+K := by
    have h := waveRadius_add_le d (k-j) j
    rw [sub_add_cancel] at h
    linarith only [h,hj]
  have haA : waveRadius d j ≤ K*waveRadius d (k-j) :=
    hj.trans (le_mul_of_one_le_right hK0 (waveRadius_one d hl))
  exact physical_pair d q hR0 hK0 hK0 (waveRadius_nonneg d j) u k (k-j) tri haA

theorem outMajorant_bound (d q : ℕ) {R K D : ℝ}
    (hR : 1 ≤ R) (hK : 1 ≤ K) (u : Field (periodic d))
    (hD : HasSum (dissMode d q R u) D) (j : Lattice d)
    (hj : waveRadius d j ≤ K) (F : Finset (Lattice d)) :
    outMajorant d q R u j F ≤ 2*K^(q+1)*D := by
  have hR0 := zero_le_one.trans hR
  have hK0 := zero_le_one.trans hK
  have hj0 := waveRadius_nonneg d j
  have Hc : capWeight q R (waveRadius d j)*waveRadius d j ≤ K^(q+1) := by
    calc
      _ ≤ waveRadius d j^q*waveRadius d j :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hj0
      _ = waveRadius d j^(q+1) := (pow_succ _ _).symm
      _ ≤ _ := pow_le_pow_left₀ hj0 hj _
  unfold outMajorant
  apply finite_two_slots F (dissMode d q R u) hD
    (capMode_nonneg d q 2 hR0 u) (pow_nonneg hK0 _)
    (Function.Embedding.refl _) (shiftReverse d j)
  intro k _
  let x := amp d u k
  let y := amp d u (j-k)
  have hx : 0 ≤ x := amp_nonneg d u k
  have hy : 0 ≤ y := amp_nonneg d u (j-k)
  have hxy : 2*x*y ≤ dissMode d q R u k+dissMode d q R u (j-k) := by
    have H : 2*x*y ≤ x^2+y^2 := by nlinarith only [sq_nonneg (x-y)]
    exact H.trans (add_le_add (amp_sq_le_diss d q hR u k)
      (amp_sq_le_diss d q hR u (j-k)))
  change _ ≤ K^(q+1)*(dissMode d q R u k+dissMode d q R u (j-k))
  calc
    _ = (capWeight q R (waveRadius d j)*waveRadius d j)*(2*x*y) := by dsimp [x,y]; ring
    _ ≤ K^(q+1)*(2*x*y) := mul_le_mul_of_nonneg_right Hc (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hxy (pow_nonneg hK0 _)

def mixedMajorant (d q : ℕ) (R : ℝ) (u : Field (periodic d))
    (J F : Finset (Lattice d)) : ℝ :=
  ∑ j ∈ J, amp d u j*(advMajorant d q R u j F+
    diffMajorant d q R u j F+outMajorant d q R u j F)

/-- All three mixed types have one cap-independent low-frequency
coefficient. The finite sets can be arbitrarily large in their
high-frequency slots. -/
theorem mixedMajorant_bound (d q : ℕ) {R K D : ℝ}
    (hR : 1 ≤ R) (hK : 1 ≤ K) (u : Field (periodic d))
    (hD : HasSum (dissMode d q R u) D)
    (J F : Finset (Lattice d)) (low : ∀ j ∈ J,waveRadius d j ≤ K) :
    mixedMajorant d q R u J F ≤
      4*(1+K)^(q+1)*(∑ j ∈ J,amp d u j)*D := by
  have hD0 : 0 ≤ D := by
    have H := sum_le_hasSum (∅ : Finset (Lattice d))
      (fun k _ => capMode_nonneg d q 2 (zero_le_one.trans hR) u k) hD
    simpa using H
  have hp : K^(q+1) ≤ (1+K)^(q+1) :=
    pow_le_pow_left₀ (zero_le_one.trans hK) (by linarith) _
  have hm := mul_le_mul_of_nonneg_right hp (show 0 ≤ 2*D by positivity)
  have H (j : Lattice d) (hj : j ∈ J) :
      advMajorant d q R u j F+diffMajorant d q R u j F+
        outMajorant d q R u j F ≤ 4*(1+K)^(q+1)*D := by
    have ha := advMajorant_bound d q hR hK u hD j (low j hj) F
    have hb := diffMajorant_bound d q hR hK u hD j (low j hj) F
    have hc := outMajorant_bound d q hR hK u hD j (low j hj) F
    rw [pow_succ] at hm ⊢
    nlinarith only [ha,hb,hc,hm]
  unfold mixedMajorant
  calc
    _ ≤ ∑ j ∈ J,amp d u j*(4*(1+K)^(q+1)*D) :=
      Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (H j hj) (amp_nonneg d u j))
    _ = _ := by rw [← Finset.sum_mul]; ring

#check @weighted_pair
#check @finite_two_slots
#check @mixedMajorant_bound

end
end AttackOnStokes.Bridges.O2PeriodicMixedShift
