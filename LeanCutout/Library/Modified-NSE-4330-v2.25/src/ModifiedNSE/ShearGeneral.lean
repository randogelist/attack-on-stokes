import ModifiedNSE.Dynamics
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A coordinate-polarized cosine shear in dimension d. Its two modes
satisfy the projected ODE and the finite-window Fourier bound at every cutoff. -/

set_option autoImplicit false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
open scoped BigOperators

noncomputable section
namespace ModifiedNSE.ShearGeneral

variable {d : ℕ}

private def pair (w : Mode d) : Finset (Mode d) := {w, -w}

private theorem mem_pair_neg (w k : Mode d) : -k ∈ pair w ↔ k ∈ pair w := by
  simp only [pair, Finset.mem_insert, Finset.mem_singleton, neg_eq_iff_eq_neg, neg_neg]
  exact or_comm

private theorem coordinate_zero (e : Fin d) (w : Mode d) (hw : w e = 0) {k : Mode d}
    (hk : k ∈ pair w) : k e = 0 := by
  change k ∈ insert w ({-w} : Finset (Mode d)) at hk
  rcases Finset.mem_insert.mp hk with h | h
  · simpa [h] using hw
  · have heq : k = -w := Finset.mem_singleton.mp h
    simp [heq, hw]

private theorem latticeSq_neg (k : Mode d) : latticeSq (-k) = latticeSq k := by
  simp [latticeSq]

private theorem neg_mem_unitModes {N : ℕ} {k : Mode d} (hk : k ∈ unitModes d N) :
    -k ∈ unitModes d N := by
  classical
  unfold unitModes at hk ⊢
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hk ⊢
  obtain ⟨⟨q, rfl⟩, hn, hsq⟩ := hk
  refine ⟨⟨fun i => ⟨2 * N - (q i).val, by have hi := (q i).isLt; omega⟩, ?_⟩,
    neg_ne_zero.mpr hn, ?_⟩
  · funext i
    change ((2 * N - (q i).val : ℕ) : ℤ) - (N : ℤ) =
      -(((q i).val : ℤ) - (N : ℤ))
    have hi := (q i).isLt
    omega
  · rwa [latticeSq_neg]

private theorem mem_unitModes_neg (N : ℕ) (k : Mode d) :
    -k ∈ unitModes d N ↔ k ∈ unitModes d N :=
  ⟨fun h => by simpa only [neg_neg] using neg_mem_unitModes h, neg_mem_unitModes⟩

/-- For a nonzero wave vector these are the two Fourier coefficients of
the real datum A cos(2π w·x) e. -/
def cosineDatum (e : Fin d) (w : Mode d) (A : ℝ) : Coeff d :=
  fun k i => if k ∈ pair w ∧ i = e then ((A / 2 : ℝ) : ℂ) else 0

theorem cosineDatum_at_wave (e : Fin d) (w : Mode d) (A : ℝ) :
    cosineDatum e w A w e = ((A / 2 : ℝ) : ℂ) := by simp [cosineDatum, pair]

theorem cosineDatum_mean_zero (e : Fin d) {w : Mode d} (hw : w ≠ 0) (A : ℝ) (i : Fin d) :
    cosineDatum e w A 0 i = 0 := by
  have hn : (0 : Mode d) ≠ -w := fun h => hw (neg_eq_zero.mp h.symm)
  simp [cosineDatum, pair, Ne.symm hw, hn]

theorem cosineDatum_ne_zero (e : Fin d) (w : Mode d) {A : ℝ} (hA : A ≠ 0) :
    cosineDatum e w A ≠ 0 := by
  intro h
  have hv : ((A / 2 : ℝ) : ℂ) = 0 :=
    (cosineDatum_at_wave e w A).symm.trans (congrFun (congrFun h w) e)
  have hreal : A / 2 = 0 := by exact_mod_cast hv
  exact hA (by linarith)

private def rate (ν : ℝ) (k : Mode d) : ℝ :=
  ν * (2 * Real.pi) ^ 2 * (latticeSq k : ℝ)

private def heat (r A t : ℝ) : ℝ := Real.exp (-r * t) * (A / 2)

private theorem heat_derivative (r A t : ℝ) :
    HasDerivAt (fun s : ℝ => (heat r A s : ℂ)) (-((r : ℂ)) * (heat r A t : ℂ)) t := by
  have h := (((hasDerivAt_id t).const_mul (-r)).exp.mul_const (A / 2)).ofReal_comp
  convert h using 1 <;> simp [heat, Complex.ofReal_mul] <;> ring

def coefficients (e : Fin d) (ν : ℝ) (w : Mode d) (A : ℝ) : Family d := fun N t k i =>
  if k ∈ unitModes d N then
    if k ∈ pair w ∧ i = e then (heat (rate ν k) A t : ℂ) else 0
  else 0

private theorem transport_zero (e : Fin d) (ν : ℝ) (w : Mode d) (hw : w e = 0) (A t : ℝ)
    (N : ℕ) (k : Mode d) : transportMode N (coefficients e ν w A N t) k = 0 := by
  funext i
  unfold transportMode
  apply Finset.sum_eq_zero
  intro p _
  by_cases hq : k - p ∈ pair w
  · have h0 : k e - p e = 0 := coordinate_zero e w hw hq
    have hdot : (∑ j : Fin d, coefficients e ν w A N t p j * ((k j - p j : ℤ) : ℂ)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j = e
      · subst j
        simp [h0]
      · simp [coefficients, hj]
    simp only [hdot, zero_mul]
  · simp [coefficients, hq]

/-- The projected ODE has this explicit two-mode solution for every cutoff. -/
def cosineTower (e : Fin d) (ν : ℝ) (w : Mode d) (hw : w e = 0) (A : ℝ) :
    PeriodicGalerkinTower ν (cosineDatum e w A) where
  coeff := coefficients e ν w A
  support := by
    intro N t _ k hk i
    simp [coefficients, hk]
  reality := by
    intro N t _ k i
    by_cases hk : k ∈ unitModes d N <;> by_cases hki : k ∈ pair w ∧ i = e <;>
      simp [coefficients, mem_unitModes_neg, mem_pair_neg, hk, hki, rate, latticeSq_neg]
  solenoidal := by
    intro N t _ k
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : k ∈ pair w ∧ j = e
    · obtain ⟨hk, hj⟩ := h
      subst j
      simp [coordinate_zero e w hw hk]
    · simp [coefficients, h]
  initial := by
    intro N k i
    simp [coefficients, cosineDatum, heat]
  equation := by
    intro N t _ k hk i
    have hrhs : periodicGalerkinRhs ν N (coefficients e ν w A N t) k i =
        -((rate ν k : ℝ) : ℂ) * coefficients e ν w A N t k i := by
      rw [periodicGalerkinRhs, transport_zero e ν w hw A t N k]
      by_cases hz : k = 0 <;> simp [lerayMode, hz, rate]
    rw [hrhs]
    by_cases hki : k ∈ pair w ∧ i = e
    · simpa only [coefficients, if_pos hk, if_pos hki] using
        (heat_derivative (rate ν k) A t).hasDerivWithinAt (s := Set.Ici 0)
    · simpa [coefficients, hk, hki] using
        (hasDerivAt_const t (0 : ℂ)).hasDerivWithinAt (s := Set.Ici 0)

private theorem normSq_bound (e : Fin d) (ν : ℝ) (hν : 0 ≤ ν) (w : Mode d) (A : ℝ)
    (N : ℕ) (t : ℝ) (ht : 0 ≤ t) (k : Mode d) (i : Fin d) :
    Complex.normSq (coefficients e ν w A N t k i) ≤ (A / 2) ^ 2 := by
  have hs : 0 ≤ latticeSq k := Finset.sum_nonneg (fun j _ => sq_nonneg (k j))
  have hr : 0 ≤ rate ν k := by
    unfold rate
    exact mul_nonneg (mul_nonneg hν (sq_nonneg _)) (by exact_mod_cast hs)
  have hexp : Real.exp (-rate ν k * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) ht)
  have hsquare : Real.exp (-rate ν k * t) ^ 2 ≤ 1 :=
    pow_le_one₀ (Real.exp_pos _).le hexp
  by_cases hk : k ∈ unitModes d N
  · by_cases hi : k ∈ pair w ∧ i = e
    · rw [coefficients, if_pos hk, if_pos hi, Complex.normSq_ofReal,
        ← pow_two (heat (rate ν k) A t), heat, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg (A / 2)) hsquare
    · rw [coefficients, if_pos hk, if_neg hi, Complex.normSq_zero]
      exact sq_nonneg _
  · rw [coefficients, if_neg hk, Complex.normSq_zero]
    exact sq_nonneg _

/-- At each cutoff the homogeneous Sobolev charge at nonnegative time is
bounded by the charge of the truncated initial coefficients. -/
theorem spectralSquare_le_initial (e : Fin d) (ν : ℝ) (hν : 0 ≤ ν)
    (w : Mode d) (A : ℝ) (N : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    spectralSquare (unitModes d N) (coefficients e ν w A N t) ≤
      spectralSquare (unitModes d N) (cosineDatum e w A) := by
  unfold spectralSquare
  apply Finset.sum_le_sum
  intro k hk
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (frequencyWeight_nonneg k)
  by_cases hi : k ∈ pair w ∧ i = e
  · simpa only [cosineDatum, if_pos hi, Complex.normSq_ofReal, ← pow_two] using
      (normSq_bound e ν hν w A N t ht k i)
  · simp only [coefficients, if_pos hk, if_neg hi, cosineDatum, le_refl]

private theorem truncated_le_pair (e : Fin d) (w : Mode d) (A : ℝ) (N : ℕ) :
    spectralSquare (unitModes d N) (cosineDatum e w A) ≤
      spectralSquare (pair w) (cosineDatum e w A) := by
  classical
  let row : Mode d → ℝ := fun k => ∑ i : Fin d,
    frequencyWeight k * Complex.normSq (cosineDatum e w A k i)
  change (∑ k ∈ unitModes d N, row k) ≤ ∑ k ∈ pair w, row k
  have hrestrict : (∑ k ∈ unitModes d N ∩ pair w, row k) =
      ∑ k ∈ unitModes d N, row k := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro k hk hmiss
    have hout : k ∉ pair w := fun h => hmiss (Finset.mem_inter.mpr ⟨hk, h⟩)
    simp [row, cosineDatum, hout]
  rw [← hrestrict]
  apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
  intro k _ _
  exact Finset.sum_nonneg (fun i _ =>
    mul_nonneg (frequencyWeight_nonneg k) (Complex.normSq_nonneg _))

private theorem pair_charge (e : Fin d) (w : Mode d) (hw : w ≠ 0) (A : ℝ) :
    spectralSquare (pair w) (cosineDatum e w A) = frequencyWeight w * A ^ 2 / 2 := by
  classical
  have hne : w ≠ -w := by
    intro h
    apply hw
    funext j
    have hj := congrFun h j
    change w j = -(w j) at hj
    change w j = 0
    omega
  have hrow (k : Mode d) (hk : k ∈ pair w) :
      (∑ i : Fin d, frequencyWeight k * Complex.normSq (cosineDatum e w A k i)) =
        frequencyWeight k * (A / 2) ^ 2 := by
    rw [Finset.sum_eq_single e]
    · have active : k ∈ pair w ∧ e = e := ⟨hk, rfl⟩
      rw [cosineDatum, if_pos active, Complex.normSq_ofReal, pow_two]
    · intro i _ hi
      simp [cosineDatum, hi]
    · simp
  have hplus : w ∈ pair w := by simp [pair]
  have hminus : -w ∈ pair w := by simp [pair]
  have hnot : w ∉ ({-w} : Finset (Mode d)) := by simpa using hne
  unfold spectralSquare
  rw [show pair w = insert w ({-w} : Finset (Mode d)) from rfl,
    Finset.sum_insert hnot, Finset.sum_singleton, hrow w hplus, hrow (-w) hminus]
  simp only [frequencyWeight, latticeSq_neg]
  ring

/-- A cutoff-independent quadratic bound with no dimension-dependent loss
from summing over the inactive polarization coordinates. -/
theorem cosineTower_charge_le (e : Fin d) (ν : ℝ) (hν : 0 ≤ ν)
    (w : Mode d) (hw : w e = 0) (hw0 : w ≠ 0) (A : ℝ)
    (N : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    spectralSquare (unitModes d N) ((cosineTower e ν w hw A).coeff N t) ≤
      frequencyWeight w * A ^ 2 / 2 := by
  exact (spectralSquare_le_initial e ν hν w A N t ht).trans
    ((truncated_le_pair e w A N).trans_eq (pair_charge e w hw0 A))

theorem cosineTower_finiteCharge (e : Fin d) (ν : ℝ) (hν : 0 ≤ ν) (w : Mode d)
    (hw : w e = 0) (A : ℝ) : (cosineTower e ν w hw A).finiteCharge := by
  intro H
  refine ⟨spectralSquare (pair w) (cosineDatum e w A), ?_⟩
  intro N t ht _
  exact (spectralSquare_le_initial e ν hν w A N t ht).trans (truncated_le_pair e w A N)

/-- Every dimension at least two has a nonzero, mean-zero datum and an
actual projected ODE tower, at each prescribed nonzero amplitude. -/
theorem exists_nonzero_finiteCharge (hd : 2 ≤ d) (ν : ℝ) (hν : 0 ≤ ν)
    (A : ℝ) (hA : A ≠ 0) :
    ∃ (a : Coeff d) (g : PeriodicGalerkinTower ν a),
      a ≠ 0 ∧ (∀ i, a 0 i = 0) ∧
      (∃ (w : Mode d) (e : Fin d), w ≠ 0 ∧ a w e = ((A / 2 : ℝ) : ℂ)) ∧
      g.finiteCharge := by
  let e : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hej : e ≠ j := by
    intro h
    have hv := congrArg Fin.val h
    change (0 : ℕ) = 1 at hv
    omega
  let w : Mode d := fun i => if i = j then 1 else 0
  have hw : w e = 0 := by simp [w, hej]
  have hw0 : w ≠ 0 := by
    intro h
    have hj := congrFun h j
    simpa [w] using hj
  exact ⟨cosineDatum e w A, cosineTower e ν w hw A,
    cosineDatum_ne_zero e w hA, cosineDatum_mean_zero e hw0 A,
    ⟨w, e, hw0, cosineDatum_at_wave e w A⟩, cosineTower_finiteCharge e ν hν w hw A⟩

end ModifiedNSE.ShearGeneral
end
