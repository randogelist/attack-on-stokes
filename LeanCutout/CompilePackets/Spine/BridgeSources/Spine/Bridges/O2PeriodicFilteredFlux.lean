import Spine.Bridges.O2PeriodicCappedAdmission

/-!
# O2: signed filtered flux and low-slot cancellation core

Use the Lipschitz ramp cutoff, with compact spectral support on the
native lattice. The exact signed flux identity follows from absolutely
summable finite-output rows and the original triadic involution.

The scalar low-advector and low-tested-slot bounds are the elementary
commutator estimates for the on-paper O2_SIGNED_ANNULAR_FLUX.md.
The native summation of all IR/UV masks and the integrated annular
receiver are separate obligations. Uncompiled source candidate.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace AttackOnStokes.Bridges.O2PeriodicFilteredFlux

open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators InnerProductSpace
open D3_QFB.EnergyPath WeakQFDimensional O2PeriodicSignedWork
open O2PeriodicTriadSwap O2PeriodicCappedAdmission
open O2PeriodicMixedShift O2PeriodicMixedWork

noncomputable section

def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

theorem clamp_nonneg (x : ℝ) : 0 ≤ clamp01 x := le_max_left _ _

theorem clamp_le_one (x : ℝ) : clamp01 x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem clamp_le_add (x y h : ℝ) (hh : 0 ≤ h) (hxy : x ≤ y+h) :
    clamp01 x ≤ clamp01 y+h := by
  have H : min 1 x ≤ min 1 y+h := by
    by_cases hy : y ≤ 1
    · rw [min_eq_right hy]
      exact (min_le_right _ _).trans hxy
    · rw [min_eq_left (le_of_not_ge hy)]
      exact (min_le_left _ _).trans (by linarith)
  unfold clamp01
  exact max_le (add_nonneg (le_max_left _ _) hh)
    (H.trans (add_le_add_right (le_max_right _ _) h))

theorem clamp_abs_sub (x y : ℝ) :
    |clamp01 x-clamp01 y| ≤ |x-y| := by
  have H := clamp_le_add x y |x-y| (abs_nonneg _)
    (by linarith only [le_abs_self (x-y)])
  have K := clamp_le_add y x |x-y| (abs_nonneg _)
    (by linarith only [neg_abs_le (x-y)])
  exact abs_le.mpr ⟨by linarith only [K],by linarith only [H]⟩

def cutoff (L r : ℝ) : ℝ := clamp01 (2-r/L)

theorem cutoff_nonneg (L r : ℝ) : 0 ≤ cutoff L r :=
  clamp_nonneg _

theorem cutoff_le_one (L r : ℝ) : cutoff L r ≤ 1 :=
  clamp_le_one _

theorem cutoff_one {L r : ℝ} (hL : 0 < L) (hr : r ≤ L) :
    cutoff L r=1 := by
  have H : r/L ≤ 1 := (div_le_iff₀ hL).mpr (by linarith)
  unfold cutoff clamp01
  rw [min_eq_left (show 1 ≤ 2-r/L by linarith),max_eq_right zero_le_one]

theorem cutoff_zero {L r : ℝ} (hL : 0 < L) (hr : 2*L ≤ r) :
    cutoff L r=0 := by
  have H : 2 ≤ r/L := (le_div_iff₀ hL).mpr hr
  unfold cutoff clamp01
  rw [min_eq_right (show 2-r/L ≤ 1 by linarith),
    max_eq_left (show 2-r/L ≤ 0 by linarith)]

theorem cutoff_abs_sub {L : ℝ} (hL : 0 < L) (r s : ℝ) :
    |cutoff L r-cutoff L s| ≤ |r-s|/L := by
  unfold cutoff
  apply (clamp_abs_sub _ _).trans_eq
  rw [show (2-r/L)-(2-s/L)=(s-r)/L by ring,
    abs_div,abs_of_pos hL,abs_sub_comm]

theorem cutoff_difference_support {L r s : ℝ} (hL : 0 < L)
    (h : cutoff L r ≠ cutoff L s) :
    L < max r s ∧ min r s < 2*L := by
  constructor
  · by_contra! H
    exact h ((cutoff_one hL ((le_max_left r s).trans H)).trans
      (cutoff_one hL ((le_max_right r s).trans H)).symm)
  · by_contra! H
    exact h ((cutoff_zero hL (H.trans (min_le_left r s))).trans
      (cutoff_zero hL (H.trans (min_le_right r s))).symm)

theorem cutoff_difference_le_one (L r s : ℝ) :
    |cutoff L r-cutoff L s| ≤ 1 := by
  have hr := cutoff_nonneg L r
  have hs := cutoff_nonneg L s
  have Hr := cutoff_le_one L r
  have Hs := cutoff_le_one L s
  exact abs_le.mpr ⟨by linarith only [hr,Hs],by linarith only [hs,Hr]⟩

/-- Scalar signed low-advector bound. The cutoff difference contributes
the low radius h, even when both tested radii are large. -/
theorem low_advector_commutator {L r s h a x y T : ℝ}
    (hL : 0 < L) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hh : 0 ≤ h) (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (gap : |r-s| ≤ h)
    (bound : |T| ≤ 2*min r s*a*x*y) :
    |(1/2:ℝ)*(cutoff L s-cutoff L r)*T| ≤ h*a*(x^2+y^2) := by
  by_cases H : cutoff L r=cutoff L s
  · rw [H,sub_self,mul_zero,zero_mul,abs_zero]
    positivity
  have hmin := (cutoff_difference_support hL H).2.le
  have hdiff : |cutoff L s-cutoff L r| ≤ h/L := by
    rw [abs_sub_comm]
    exact (cutoff_abs_sub hL r s).trans
      (div_le_div_of_nonneg_right gap hL.le)
  have hT : |T| ≤ 4*L*a*x*y := by
    apply bound.trans
    have H' := mul_le_mul_of_nonneg_right hmin
      (show 0 ≤ 2*a*x*y by positivity)
    convert H' using 1 <;> ring
  have Hxy : 2*x*y ≤ x^2+y^2 := by nlinarith only [sq_nonneg (x-y)]
  have Hprod := mul_le_mul hdiff hT (abs_nonneg T) (div_nonneg hh hL.le)
  calc
    _ = (1/2:ℝ)*(|cutoff L s-cutoff L r|*|T|) := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
      ring
    _ ≤ (1/2:ℝ)*((h/L)*(4*L*a*x*y)) :=
      mul_le_mul_of_nonneg_left Hprod (by norm_num)
    _ = h*a*(2*x*y) := by field_simp [hL.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left Hxy (mul_nonneg hh ha)

/-- For a low tested slot, incompressibility supplies its derivative
directly. The same scalar bound applies to infrared and ultraviolet
masks, depending on which frequencies are fixed. -/
theorem low_tested_commutator {L r s h a x y T : ℝ}
    (hh : 0 ≤ h) (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (bound : |T| ≤ 2*h*a*x*y) :
    |(1/2:ℝ)*(cutoff L s-cutoff L r)*T| ≤ (h*a/2)*(x^2+y^2) := by
  have H := mul_le_mul (cutoff_difference_le_one L s r) bound
    (abs_nonneg T) zero_le_one
  have Hxy : 2*x*y ≤ x^2+y^2 := by nlinarith only [sq_nonneg (x-y)]
  calc
    _ = (1/2:ℝ)*(|cutoff L s-cutoff L r|*|T|) := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
      ring
    _ ≤ (1/2:ℝ)*(1*(2*h*a*x*y)) :=
      mul_le_mul_of_nonneg_left H (by norm_num)
    _ = (h*a/2)*(2*x*y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left Hxy
      (div_nonneg (mul_nonneg hh ha) (by norm_num))

/-- The actual flux is a finite sum of physical output rows. -/
def outwardFlux (d : ℕ) (L : ℝ) (u : Field (periodic d)) : ℝ :=
  ∑ k ∈ capCover d (2*L),
    (-cutoff L (waveRadius d k))*
      (2*⟪convForce d u k,torusFourier d u k⟫_ℝ)

def fluxTerm (d : ℕ) (L : ℝ) (u : Field (periodic d)) (x : Pair d) : ℝ :=
  (1/2:ℝ)*(cutoff L (waveRadius d (x.1-x.2))-cutoff L (waveRadius d x.1))*
    transfer d u x

theorem finite_filtered_abs (d : ℕ) {L : ℝ} (hL : 0 < L)
    (u : Field (periodic d)) :
    Summable (fun x : Pair d => ‖(-cutoff L (waveRadius d x.1))*transfer d u x‖) := by
  apply finite_rows_abs (capCover d (2*L))
  · intro x hx
    rw [cutoff_zero hL (capCover_spec d (2*L) x.1 hx),neg_zero,zero_mul]
  · intro k
    simpa only [norm_mul] using
      (transfer_row_abs d u k).mul_left ‖-cutoff L (waveRadius d k)‖

theorem finite_filtered_hasSum (d : ℕ) {L : ℝ} (hL : 0 < L)
    (u : Field (periodic d)) :
    HasSum (fun x : Pair d => (-cutoff L (waveRadius d x.1))*transfer d u x)
      (outwardFlux d L u) := by
  let f (x : Pair d) := (-cutoff L (waveRadius d x.1))*transfer d u x
  let g (k : Lattice d) := (-cutoff L (waveRadius d k))*
      (2*⟪convForce d u k,torusFourier d u k⟫_ℝ)
  have hf : Summable f := Summable.of_norm (finite_filtered_abs d hL u)
  have row (k : Lattice d) : HasSum (fun j => f (k,j)) (g k) :=
    (transfer_row_hasSum d u k).mul_left _
  have off (k : Lattice d) (hk : k ∉ capCover d (2*L)) : g k=0 := by
    unfold g
    rw [cutoff_zero hL (capCover_spec d (2*L) k hk),neg_zero,zero_mul]
  have H : (∑' x,f x)=outwardFlux d L u := calc
    _ = ∑' k : Lattice d,∑' j : Lattice d,f (k,j) := hf.tsum_prod
    _ = ∑' k,g k := tsum_congr (fun k => (row k).tsum_eq)
    _ = ∑ k ∈ capCover d (2*L),g k := tsum_eq_sum off
    _ = _ := rfl
  rw [← H]
  exact hf.hasSum

/-- Exact native signed cutoff pairing; no assumption of absolute
summability of the unrestricted cubic transfer. -/
theorem native_filtered_flux_hasSum {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) {t L : ℝ} (ht : 0 ≤ t) (hL : 0 < L) :
    HasSum (fluxTerm d L (p.1 t)) (outwardFlux d L (p.1 t)) := by
  have H := paired_difference (swapTriad d)
    (fun x : Pair d => -cutoff L (waveRadius d x.1))
    (transfer d (p.1 t)) _ (transfer_swap p ht)
    (finite_filtered_hasSum d hL (p.1 t))
  apply H.congr_fun
  intro x
  unfold fluxTerm
  change _ = (1/2:ℝ)*(-cutoff L (waveRadius d x.1)-
    (-cutoff L (waveRadius d (x.1-x.2))))*transfer d (p.1 t) x
  ring

theorem native_filtered_flux_abs {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) {t L : ℝ} (ht : 0 ≤ t) (hL : 0 < L) :
    Summable (fun x => ‖fluxTerm d L (p.1 t) x‖) := by
  have H := paired_difference_abs (swapTriad d)
    (fun x : Pair d => -cutoff L (waveRadius d x.1))
    (transfer d (p.1 t)) (transfer_swap p ht)
    (finite_filtered_abs d hL (p.1 t))
  apply H.congr
  intro x
  congr 1
  unfold fluxTerm
  change _ = (1/2:ℝ)*(-cutoff L (waveRadius d x.1)-
    (-cutoff L (waveRadius d (x.1-x.2))))*transfer d (p.1 t) x
  ring

#check @low_advector_commutator
#check @low_tested_commutator
#check @native_filtered_flux_hasSum
#check @native_filtered_flux_abs

end
end AttackOnStokes.Bridges.O2PeriodicFilteredFlux
