import KTheta6N.Spine.N3RateCell
import KTheta6N.Spine.MRateAE
import KTheta6N.Spine.P9Profile

/-!
# Prime-number-theorem limit for one affine profile cell

If the profile on a cell has form A + B/x, the sampled weight is n*A+B*p.
This file proves its actual normalized prime-window limit from the project's
already audited Chebyshev PNT and prime moment estimates.  The prime window is
half-open in p and its inverse-ratio cell is half-open in the opposite
orientation. This does not show that the actual profile has that shape, that
finitely many cells cover its full domain, or that endpoint choices are harmless
in an assembled global sum. Candidate for external Lean compilation and audit.
-/

open Finset Filter Topology MeasureTheory intervalIntegral
open scoped BigOperators
namespace KTheta.RatePrimeClose
noncomputable section

/-- Sum the affine weight that arises from sampling A + B/x on the inverse
prime window n/d < p ≤ n/c. Nonprime terms vanish inside `cPrime`. -/
def affineCellSum (n : ℕ) (c d A B : ℝ) : ℝ :=
  ∑ p ∈ Finset.Ioc ⌊(n : ℝ)/d⌋₊ ⌊(n : ℝ)/c⌋₊,
    (A*(n : ℝ) + B*(p : ℝ)) * Stage2High.cPrime p

/-- Exact finite decomposition into the zeroth and first prime moments. -/
theorem affineCellSum_eq (n : ℕ) (c d A B : ℝ)
    (hc : 0 < c) (hcd : c < d) :
    affineCellSum n c d A B =
      A*(n : ℝ) * (Chebyshev.theta ((n : ℝ)/c) -
        Chebyshev.theta ((n : ℝ)/d)) +
      B * Stage2High.wsum ((n : ℝ)/d) ((n : ℝ)/c) := by
  have hle : (n : ℝ)/d ≤ (n : ℝ)/c :=
    div_le_div_of_nonneg_left (by positivity) hc hcd.le
  have hsum :
      (∑ p ∈ Finset.Ioc ⌊(n : ℝ)/d⌋₊ ⌊(n : ℝ)/c⌋₊,
        (A*(n : ℝ) + B*(p : ℝ)) * Stage2High.cPrime p) =
      (A*(n : ℝ)) *
        (∑ p ∈ Finset.Ioc ⌊(n : ℝ)/d⌋₊ ⌊(n : ℝ)/c⌋₊,
          Stage2High.cPrime p) +
      B * (∑ p ∈ Finset.Ioc ⌊(n : ℝ)/d⌋₊ ⌊(n : ℝ)/c⌋₊,
          (p : ℝ) * Stage2High.cPrime p) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    ring
  unfold affineCellSum
  rw [hsum, ← Stage3.High.theta_difference _ _ hle]
  all_goals rfl

/-- Normalization of the finite identity. -/
theorem affineCellSum_normalized (n : ℕ) (hn : n ≠ 0)
    (c d A B : ℝ) (hc : 0 < c) (hcd : c < d) :
    affineCellSum n c d A B / (n : ℝ)^2 =
      A * ((Chebyshev.theta ((n : ℝ)/c) -
        Chebyshev.theta ((n : ℝ)/d)) / (n : ℝ)) +
      B * (Stage2High.wsum ((n : ℝ)/d) ((n : ℝ)/c) / (n : ℝ)^2) := by
  rw [affineCellSum_eq n c d A B hc hcd]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp [hnR] <;> ring

/-- Each single affine cell has the expected prime-number-theorem limit.
No profile-shape or analytic-limit assumption is needed for this window. -/
theorem affineCellSum_tendsto (c d A B : ℝ) (hc : 0 < c) (hcd : c < d) :
    Tendsto (fun n : ℕ => affineCellSum n c d A B / (n : ℝ)^2) atTop
      (𝓝 (A*(1/c-1/d) + B*((1/c^2-1/d^2)/2))) := by
  have hd : 0 < d := hc.trans hcd
  have htheta_c : Tendsto (fun n : ℕ =>
      Chebyshev.theta ((n : ℝ)/c) / (n : ℝ)) atTop (𝓝 (1/c)) := by
    simpa only [Function.comp_def, div_eq_mul_inv, one_mul, one_div] using
      (Stage2High.theta_scale Stage3.pnt (inv_pos.mpr hc)).comp
        tendsto_natCast_atTop_atTop
  have htheta_d : Tendsto (fun n : ℕ =>
      Chebyshev.theta ((n : ℝ)/d) / (n : ℝ)) atTop (𝓝 (1/d)) := by
    simpa only [Function.comp_def, div_eq_mul_inv, one_mul, one_div] using
      (Stage2High.theta_scale Stage3.pnt (inv_pos.mpr hd)).comp
        tendsto_natCast_atTop_atTop
  have hm := (Stage2High.wsum_tendsto Stage3.pnt hc hcd).comp
    tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ =>
      A * ((Chebyshev.theta ((n : ℝ)/c) -
        Chebyshev.theta ((n : ℝ)/d)) / (n : ℝ)) +
      B * (Stage2High.wsum ((n : ℝ)/d) ((n : ℝ)/c) / (n : ℝ)^2)) atTop
      (𝓝 (A*(1/c-1/d) + B*((1/c^2-1/d^2)/2))) := by
    simpa only [Function.comp_def, sub_div] using
      ((tendsto_const_nhds.mul (htheta_c.sub htheta_d)).add
        (tendsto_const_nhds.mul hm))
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn0 : n ≠ 0 := by omega
  exact (affineCellSum_normalized n hn0 c d A B hc hcd).symm

/-- Any fixed finite collection of affine windows has the sum of the
individual PNT limits. Disjointness is required separately when identifying
this algebraic sum with one global prime window. -/
theorem affineCells_tendsto {ι : Type*} (S : Finset ι)
    (c d A B : ι → ℝ)
    (hc : ∀ i ∈ S, 0 < c i) (hcd : ∀ i ∈ S, c i < d i) :
    Tendsto (fun n : ℕ => ∑ i ∈ S,
      affineCellSum n (c i) (d i) (A i) (B i) / (n : ℝ)^2) atTop
      (𝓝 (∑ i ∈ S, (A i * (1/(c i)-1/(d i)) +
        B i * ((1/(c i)^2-1/(d i)^2)/2)))) := by
  apply tendsto_finsetSum
  intro i hi
  exact affineCellSum_tendsto (c i) (d i) (A i) (B i) (hc i hi) (hcd i hi)

/-- Every natural prime-window index corresponds to the inverse-ratio cell
[c,d). In particular the lower and upper endpoint orientations are explicit. -/
theorem window_ratio_mem (n p : ℕ) (c d : ℝ)
    (hc : 0 < c) (hcd : c < d)
    (hp : p ∈ Finset.Ioc ⌊(n : ℝ)/d⌋₊ ⌊(n : ℝ)/c⌋₊) :
    (n : ℝ)/p ∈ Set.Ico c d := by
  have hd : 0 < d := hc.trans hcd
  have hn : 0 ≤ (n : ℝ) := by positivity
  have hlo : 0 ≤ (n : ℝ)/d := div_nonneg hn hd.le
  have hhi : 0 ≤ (n : ℝ)/c := div_nonneg hn hc.le
  have hwindow := (Phase9.Profile.mem_floor_window_iff
    ((n : ℝ)/d) ((n : ℝ)/c) p hlo hhi).mp hp
  have hp0 : 0 < (p : ℝ) := hlo.trans_lt hwindow.1
  have h1 : (p : ℝ)*c ≤ (n : ℝ) := (le_div_iff₀ hc).mp hwindow.2
  have h2 : (n : ℝ) < (p : ℝ)*d := (div_lt_iff₀ hd).mp hwindow.1
  constructor
  · apply (le_div_iff₀ hp0).2
    nlinarith
  · apply (div_lt_iff₀ hp0).2
    nlinarith

/-- The full model window is exactly the actual middle-band test, including
its strict lower and weak upper endpoints. The prime predicate is imposed
separately by `cPrime` or by `CustomPrimeSum.primeSupport`. -/
theorem full_middle_window (n p : ℕ) :
    p ∈ Finset.Ioc ⌊(n : ℝ)/(108 : ℝ)⌋₊ ⌊(n : ℝ)/(1/3 : ℝ)⌋₊ ↔
      n < 108*p ∧ p ≤ 3*n := by
  have hnonneg : 0 ≤ (n : ℝ) := by positivity
  have hlo : 0 ≤ (n : ℝ)/(108 : ℝ) := by positivity
  have hhi : 0 ≤ (n : ℝ)/(1/3 : ℝ) := by positivity
  rw [Phase9.Profile.mem_floor_window_iff _ _ p hlo hhi]
  have hup : (n : ℝ)/(1/3 : ℝ) = 3*(n : ℝ) := by ring
  rw [hup]
  constructor
  · rintro ⟨h1,h2⟩
    have h1' : (n : ℝ) < 108*(p : ℝ) := by
      have h := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 108)).mp h1
      nlinarith
    constructor
    · exact_mod_cast h1'
    · exact_mod_cast h2
  · rintro ⟨h1,h2⟩
    have h1' : (n : ℝ) < 108*(p : ℝ) := by exact_mod_cast h1
    have h2' : (p : ℝ) ≤ 3*(n : ℝ) := by exact_mod_cast h2
    constructor
    · apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 108)).2
      nlinarith
    · exact h2'

/-- The sampled actual profile over one inverse-ratio cell, with the
same half-open prime window used in the exact PNT calculation. -/
def profileCellSum (n : ℕ) (c d : ℝ) : ℝ :=
  ∑ p ∈ Finset.Ioc ⌊(n : ℝ)/d⌋₊ ⌊(n : ℝ)/c⌋₊,
    Advance.Rate.sampledProfile n p * Stage2High.cPrime p

/-- If the actual profile has the model shape throughout a cell, its
prime sum agrees exactly with the affine model at every nonzero scale. -/
theorem profileCellSum_eq_affine (n : ℕ) (hn : n ≠ 0)
    (c d A B : ℝ) (hc : 0 < c) (hcd : c < d)
    (hshape : ∀ x ∈ Set.Ico c d, NextProof.Rate.profile x = A + B/x) :
    profileCellSum n c d = affineCellSum n c d A B := by
  unfold profileCellSum affineCellSum
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  apply Finset.sum_congr rfl
  intro p hp
  have hp0 : p ≠ 0 := by
    have hh := (Finset.mem_Ioc.mp hp).1
    omega
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp0
  rw [Advance.Rate.sampledProfile,
    hshape ((n : ℝ)/p) (window_ratio_mem n p c d hc hcd hp)]
  congr 1
  field_simp [hnR, hpR] <;> ring

/-- PNT limit for the actual sampled profile on one proved affine cell.
The shape hypothesis is local and explicit; this is not a global limit. -/
theorem profileCellSum_tendsto (c d A B : ℝ) (hc : 0 < c) (hcd : c < d)
    (hshape : ∀ x ∈ Set.Ico c d, NextProof.Rate.profile x = A + B/x) :
    Tendsto (fun n : ℕ => profileCellSum n c d / (n : ℝ)^2) atTop
      (𝓝 (A*(1/c-1/d) + B*((1/c^2-1/d^2)/2))) := by
  apply (affineCellSum_tendsto c d A B hc hcd).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn0 : n ≠ 0 := by omega
  rw [profileCellSum_eq_affine n hn0 c d A B hc hcd hshape]

/-- Under an exact half-open affine profile shape, the prime-cell limit is
its actual analytic profile integral. The local shape remains explicit. -/
theorem profileCellSum_tendsto_integral (c d A B : ℝ)
    (hc : 0 < c) (hcd : c < d)
    (hshape : ∀ x ∈ Set.Ico c d, NextProof.Rate.profile x = A + B/x) :
    Tendsto (fun n : ℕ => profileCellSum n c d / (n : ℝ)^2) atTop
      (𝓝 (∫ x in c..d, NextProof.Rate.profile x / x^2)) := by
  have hopen : ∀ x ∈ Set.Ioo c d, NextProof.Rate.profile x = A + B/x := by
    intro x hx
    exact hshape x ⟨hx.1.le, hx.2⟩
  have hint := NextStage.RateAE.profile_cell_integral_Ioo hc hcd hopen
  rw [hint]
  have hr : A*(1/c-1/d) + B*((1/c^2-1/d^2)/2) =
      A*(1/c-1/d) + (B/2)*(1/c^2-1/d^2) := by ring
  rw [← hr]
  exact profileCellSum_tendsto c d A B hc hcd hshape

end
end KTheta.RatePrimeClose
