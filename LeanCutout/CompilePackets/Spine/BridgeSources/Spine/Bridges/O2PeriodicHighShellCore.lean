import Spine.Bridges.O2PeriodicUnweightedShellBudget
import Spine.Bridges.O2PeriodicMixedWork

/-!
# O2: high-shell amplitude absorption core

The two largest slots of an ordered Fourier triad are comparable.
A cap-independent pair inequality pays them with their bounded capped
dissipation. Finite injective row sums and the dyadic geometric sum
supply the scalar block accumulation estimate.

This module prepares the elementary inequalities for the on-paper
O2_HIGH_SHELL_AMPLITUDE_ABSORPTION derivation. The full native partition
and summation of highCapWork, and late-window realization of the
shell-amplitude hypothesis, remain separate. Uncompiled source.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace AttackOnStokes.Bridges.O2PeriodicHighShellCore

open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators
open D3_QFB.EnergyPath WeakQFDimensional O2PeriodicSignedWork
open O2PeriodicCappedEnergyCore O2PeriodicCapCalibration O2PeriodicMixedShift
open O2PeriodicMixedWork O2PeriodicTriadSwap O2PeriodicShellInjection

noncomputable section

/-- Cap comparison under a multiplicative change of radius.
The constant is independent of the cap. -/
theorem cap_ratio (q : ℕ) {R r s c : ℝ}
    (hR : 0 ≤ R) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hc : 1 ≤ c) (h : r ≤ c*s) :
    capWeight q R r ≤ c^q*capWeight q R s := by
  have H : r^q ≤ c^q*s^q := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hr h q
  have K : R^q ≤ c^q*R^q :=
    le_mul_of_one_le_left (pow_nonneg hR _) (one_le_pow₀ hc)
  unfold capWeight
  by_cases b : s^q ≤ R^q
  · rw [min_eq_left b]
    exact (min_le_left _ _).trans H
  · rw [min_eq_right (le_of_not_ge b)]
    exact (min_le_right _ _).trans K

/-- If the middle shell is r and the largest shell is m, the
triangle inequality precludes m>=r+2. No smoothness is used. -/
theorem top_shells_adjacent {n r m : ℕ} (hnr : n ≤ r)
    {x y z : ℝ} (hx : x < radius (n+1)) (hy : y < radius (r+1))
    (hz : radius m ≤ z) (tri : z ≤ x+y) :
    m ≤ r+1 := by
  by_contra! h
  have H := radius_mono (show r+2 ≤ m by omega)
  have E : radius (r+2)=4*radius r := by
    unfold radius
    rw [pow_add]
    norm_num
    <;> ring
  have E' : radius (r+1)=2*radius r := by
    unfold radius
    rw [pow_succ]
    ring
  have L := radius_mono (Nat.succ_le_succ hnr)
  rw [E] at H
  rw [E'] at hy L
  linarith only [H,L,hx,hy,hz,tri]

/-- At scale L the two larger radii are at least L/2, and the
output radius is at most 2L. Pay the two larger amplitudes from the
actual cap-weighted dissipation. -/
theorem high_pair (q : ℕ) {R L r s z x y : ℝ}
    (hR : 0 ≤ R) (hL : 0 < L)
    (hr : L/2 ≤ r) (hs : L/2 ≤ s)
    (hz : 0 ≤ z) (hzL : z ≤ 2*L)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    4*L*capWeight q R z*x*y ≤
      (8*(4:ℝ)^q/L)*
        (capWeight q R r*r^2*x^2+capWeight q R s*s^2*y^2) := by
  let M := capWeight q R z
  let A := capWeight q R r
  let B := capWeight q R s
  let C := (4:ℝ)^q
  have hr0 : 0 ≤ r := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hM : 0 ≤ M := cap_nonneg q hR hz
  have hA : 0 ≤ A := cap_nonneg q hR hr0
  have hB : 0 ≤ B := cap_nonneg q hR hs0
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hMA : M ≤ C*A :=
    cap_ratio q hR hz hr0 (by norm_num) (by linarith)
  have hMB : M ≤ C*B :=
    cap_ratio q hR hz hs0 (by norm_num) (by linarith)
  have hr2 : L^2 ≤ 4*r^2 := by
    have H := pow_le_pow_left₀ (show 0 ≤ L/2 by positivity) hr 2
    nlinarith only [H]
  have hs2 : L^2 ≤ 4*s^2 := by
    have H := pow_le_pow_left₀ (show 0 ≤ L/2 by positivity) hs 2
    nlinarith only [H]
  have HX : M*L^2*x^2 ≤ 4*C*(A*r^2*x^2) := calc
    _ ≤ (C*A)*L^2*x^2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hMA (sq_nonneg L)) (sq_nonneg x)
    _ ≤ (C*A)*(4*r^2)*x^2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hr2 (mul_nonneg hC hA)) (sq_nonneg x)
    _ = _ := by ring
  have HY : M*L^2*y^2 ≤ 4*C*(B*s^2*y^2) := calc
    _ ≤ (C*B)*L^2*y^2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hMB (sq_nonneg L)) (sq_nonneg y)
    _ ≤ (C*B)*(4*s^2)*y^2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs2 (mul_nonneg hC hB)) (sq_nonneg y)
    _ = _ := by ring
  have Hxy : 2*x*y ≤ x^2+y^2 := by
    nlinarith only [sq_nonneg (x-y)]
  have HP := mul_le_mul_of_nonneg_left Hxy
    (show 0 ≤ 2*L^2*M by positivity)
  have H : 4*L^2*M*x*y ≤ 8*C*(A*r^2*x^2+B*s^2*y^2) := by
    nlinarith only [HP,HX,HY]
  change 4*L*M*x*y ≤ (8*C/L)*(A*r^2*x^2+B*s^2*y^2)
  calc
    _ ≤ (8*C*(A*r^2*x^2+B*s^2*y^2))/L :=
      (le_div_iff₀ hL).2 (by nlinarith only [H])
    _ = _ := by ring

/-- Two injective shifts whose images lie in designated high shells
spend those shell dissipations, not the full dissipation for every
smallest-slot frequency. -/
theorem finite_two_bands {ι κ : Type*} (P : Finset ι)
    (F G : Finset κ) (e f : ι ↪ κ) (D : κ → ℝ)
    (hD : ∀ k,0 ≤ D k)
    (he : ∀ i ∈ P,e i ∈ F) (hf : ∀ i ∈ P,f i ∈ G)
    (w : ι → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (dom : ∀ i ∈ P,w i ≤ C*(D (e i)+D (f i))) :
    (∑ i ∈ P,w i) ≤ C*((∑ k ∈ F,D k)+(∑ k ∈ G,D k)) := by
  classical
  have E : (∑ i ∈ P,D (e i)) ≤ ∑ k ∈ F,D k := by
    rw [← Finset.sum_map P e D]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun k _ _ => hD k)
    intro k hk
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hk
    exact he i hi
  have H : (∑ i ∈ P,D (f i)) ≤ ∑ k ∈ G,D k := by
    rw [← Finset.sum_map P f D]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun k _ _ => hD k)
    intro k hk
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hk
    exact hf i hi
  calc
    _ ≤ ∑ i ∈ P,C*(D (e i)+D (f i)) := Finset.sum_le_sum dom
    _ = C*((∑ i ∈ P,D (e i))+(∑ i ∈ P,D (f i))) := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add E H) hC

/-- The native three-amplitude bound, allowing an arbitrary ordering
of its three amplitude slots. The equality of products is supplied
by the particular permutation, and no new regularity assumption
is made. -/
theorem ordered_weighted_transfer {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (q : ℕ) {R L t : ℝ}
    (hR : 0 ≤ R) (hL : 0 < L) (ht : 0 ≤ t)
    (k j lo hi₁ hi₂ : Lattice d)
    (hr : L/2 ≤ waveRadius d hi₁) (hs : L/2 ≤ waveRadius d hi₂)
    (hz : waveRadius d k ≤ 2*L)
    (perm : amp d (p.1 t) k*amp d (p.1 t) j*amp d (p.1 t) (k-j) =
      amp d (p.1 t) lo*amp d (p.1 t) hi₁*amp d (p.1 t) hi₂) :
    weightedAbs d q R (p.1 t) (k,j) ≤
      (8*(4:ℝ)^q/L)*amp d (p.1 t) lo*
        (dissMode d q R (p.1 t) hi₁+dissMode d q R (p.1 t) hi₂) := by
  let u := p.1 t
  have H := outTerm_bound p q hR ht (k,j)
  have H' : weightedAbs d q R u (k,j) ≤
      (2*capWeight q R (waveRadius d k)*waveRadius d k)*
        (amp d u k*amp d u j*amp d u (k-j)) := by
    apply H.trans_eq
    unfold outTerm
    simp only [Prod.fst,Prod.snd]
    ring
  have hm := cap_nonneg q hR (waveRadius_nonneg d k)
  have HA := mul_le_mul_of_nonneg_left hz
    (show 0 ≤ 2*capWeight q R (waveRadius d k) by positivity)
  rw [perm] at H'
  have HP := high_pair q hR hL hr hs (waveRadius_nonneg d k) hz
    (amp_nonneg d u hi₁) (amp_nonneg d u hi₂)
  rw [← dissMode_formula,← dissMode_formula] at HP
  calc
    _ ≤ (2*capWeight q R (waveRadius d k)*waveRadius d k)*
        (amp d u lo*amp d u hi₁*amp d u hi₂) := H'
    _ ≤ (4*L*capWeight q R (waveRadius d k))*
        (amp d u lo*amp d u hi₁*amp d u hi₂) :=
      mul_le_mul_of_nonneg_right (HA.trans_eq (by ring))
        (mul_nonneg (mul_nonneg (amp_nonneg d u lo) (amp_nonneg d u hi₁))
          (amp_nonneg d u hi₂))
    _ = amp d u lo*(4*L*capWeight q R (waveRadius d k)*
        amp d u hi₁*amp d u hi₂) := by ring
    _ ≤ amp d u lo*((8*(4:ℝ)^q/L)*
        (dissMode d q R u hi₁+dissMode d q R u hi₂)) :=
      mul_le_mul_of_nonneg_left HP (amp_nonneg d u lo)
    _ = _ := by ring

theorem dyadic_prefix_sum (m : ℕ) :
    (∑ n ∈ Finset.range (m+1),radius n) ≤ 2*radius m := by
  induction m with
  | zero => norm_num [radius]
  | succ m ih =>
      rw [Finset.sum_range_succ]
      have E : radius (m+1)=2*radius m := by
        unfold radius
        rw [pow_succ]
        ring
      change (∑ n ∈ Finset.range (m+1),radius n)+radius (m+1) ≤
        2*radius (m+1)
      rw [E]
      linarith only [ih]

/-- The smallest-shell factors sum to at most two at any fixed
largest shell, even after extending a partial set to the prefix. -/
theorem dyadic_ratio_sum (m : ℕ) :
    (∑ n ∈ Finset.range (m+1),radius n/radius m) ≤ 2 := by
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  have h := dyadic_prefix_sum m
  have H := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (radius_pos m).le)
  calc
    _ ≤ (2*radius m)*(radius m)⁻¹ := H
    _ = 2 := by field_simp [ne_of_gt (radius_pos m)]

/-- The two neighboring possibilities r=m and r=m-1 spend at most
four times the total nonnegative shell dissipation. -/
theorem adjacent_band_budget (I : Finset ℕ) (D : ℕ → ℝ) (total : ℝ)
    (hn : ∀ n,0 ≤ D n) (hD : HasSum D total) :
    (∑ m ∈ I,3*D m+(if m=0 then 0 else D (m-1))) ≤ 4*total := by
  classical
  let J := I.filter (fun m => m≠0)
  have inj : Set.InjOn (fun m : ℕ => m-1) (↑J : Set ℕ) := by
    intro m hm n hn' he
    have hm' := (Finset.mem_filter.mp (show m∈J from hm)).2
    have hn'' := (Finset.mem_filter.mp (show n∈J from hn')).2
    omega
  have H : (∑ m ∈ I,if m=0 then 0 else D (m-1)) ≤ total := calc
    _ = ∑ m ∈ J,D (m-1) := by
      unfold J
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro m _
      by_cases hm : m=0 <;> simp [hm]
    _ = ∑ n ∈ J.image (fun m => m-1),D n :=
      (Finset.sum_image inj).symm
    _ ≤ total := sum_le_hasSum _ (fun n _ => hn n) hD
  have K := sum_le_hasSum I (fun n _ => hn n) hD
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  linarith only [H,K]

/-- Scalar geometric accumulation of the ordered high blocks.
Together with the factor eight from high_pair and at most six
orderings, this supplies the nonsharp constant 384*4^q. -/
theorem geometric_band_budget (I : Finset ℕ) (D : ℕ → ℝ) (total : ℝ)
    (hn : ∀ n,0 ≤ D n) (hD : HasSum D total) :
    (∑ m ∈ I,(∑ n ∈ Finset.range (m+1),radius n/radius m)*
      (3*D m+(if m=0 then 0 else D (m-1)))) ≤ 8*total := by
  have hpos (m : ℕ) : 0 ≤ 3*D m+(if m=0 then 0 else D (m-1)) := by
    apply add_nonneg (mul_nonneg (by norm_num) (hn m))
    split <;> simp [hn]
  calc
    _ ≤ ∑ m ∈ I,2*(3*D m+(if m=0 then 0 else D (m-1))) :=
      Finset.sum_le_sum (fun m _ =>
        mul_le_mul_of_nonneg_right (dyadic_ratio_sum m) (hpos m))
    _ = 2*(∑ m ∈ I,3*D m+(if m=0 then 0 else D (m-1))) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ 2*(4*total) :=
      mul_le_mul_of_nonneg_left (adjacent_band_budget I D total hn hD) (by norm_num)
    _ = _ := by ring

#check @cap_ratio
#check @top_shells_adjacent
#check @high_pair
#check @finite_two_bands
#check @ordered_weighted_transfer
#check @geometric_band_budget

end
end AttackOnStokes.Bridges.O2PeriodicHighShellCore
