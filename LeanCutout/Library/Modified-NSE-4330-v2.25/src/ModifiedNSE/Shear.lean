import ModifiedNSE.Dynamics
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A real cosine shear polarized in the first coordinate. Its two modes
satisfy the projected ODE and its finite-window Fourier bound at every cutoff. -/

set_option autoImplicit false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
open scoped BigOperators

noncomputable section
namespace ModifiedNSE.Shear

private def pair (w : Mode 3) : Finset (Mode 3) := {w, -w}

private theorem mem_pair_neg (w k : Mode 3) : -k ∈ pair w ↔ k ∈ pair w := by
  simp only [pair, Finset.mem_insert, Finset.mem_singleton, neg_eq_iff_eq_neg, neg_neg]
  exact or_comm

private theorem first_zero (w : Mode 3) (hw : w 0 = 0) {k : Mode 3}
    (hk : k ∈ pair w) : k 0 = 0 := by
  change k ∈ insert w ({-w} : Finset (Mode 3)) at hk
  rcases Finset.mem_insert.mp hk with h | h
  · simpa [h] using hw
  · have e : k = -w := Finset.mem_singleton.mp h
    simp [e, hw]

private theorem latticeSq_neg {d : ℕ} (k : Mode d) : latticeSq (-k) = latticeSq k := by
  simp [latticeSq]

private theorem neg_mem_unitModes {d N : ℕ} {k : Mode d} (hk : k ∈ unitModes d N) :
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

private theorem mem_unitModes_neg (N : ℕ) (k : Mode 3) :
    -k ∈ unitModes 3 N ↔ k ∈ unitModes 3 N :=
  ⟨fun h => by simpa only [neg_neg] using neg_mem_unitModes h, neg_mem_unitModes⟩

/-- For a nonzero wave vector these are the two Fourier coefficients of
the real datum A cos(2π w·x) e₀. -/
def cosineDatum (w : Mode 3) (A : ℝ) : Coeff 3 :=
  fun k i => if k ∈ pair w ∧ i = 0 then ((A / 2 : ℝ) : ℂ) else 0

theorem cosineDatum_at_wave (w : Mode 3) (A : ℝ) :
    cosineDatum w A w 0 = ((A / 2 : ℝ) : ℂ) := by simp [cosineDatum, pair]

theorem cosineDatum_mean_zero {w : Mode 3} (hw : w ≠ 0) (A : ℝ) (i : Fin 3) :
    cosineDatum w A 0 i = 0 := by
  have hn : (0 : Mode 3) ≠ -w := fun h => hw (neg_eq_zero.mp h.symm)
  simp [cosineDatum, pair, Ne.symm hw, hn]

theorem cosineDatum_ne_zero (w : Mode 3) {A : ℝ} (hA : A ≠ 0) :
    cosineDatum w A ≠ 0 := by
  intro h
  have hv : ((A / 2 : ℝ) : ℂ) = 0 :=
    (cosineDatum_at_wave w A).symm.trans (congrFun (congrFun h w) 0)
  have hreal : A / 2 = 0 := by exact_mod_cast hv
  exact hA (by linarith)

private def rate (ν : ℝ) (k : Mode 3) : ℝ :=
  ν * (2 * Real.pi) ^ 2 * (latticeSq k : ℝ)

private def heat (r A t : ℝ) : ℝ := Real.exp (-r * t) * (A / 2)

private theorem heat_derivative (r A t : ℝ) :
    HasDerivAt (fun s : ℝ => (heat r A s : ℂ)) (-((r : ℂ)) * (heat r A t : ℂ)) t := by
  have h := (((hasDerivAt_id t).const_mul (-r)).exp.mul_const (A / 2)).ofReal_comp
  convert h using 1 <;> simp [heat, Complex.ofReal_mul] <;> ring

def coefficients (ν : ℝ) (w : Mode 3) (A : ℝ) : Family 3 := fun N t k i =>
  if k ∈ unitModes 3 N then
    if k ∈ pair w ∧ i = 0 then (heat (rate ν k) A t : ℂ) else 0
  else 0

private theorem transport_zero (ν : ℝ) (w : Mode 3) (hw : w 0 = 0) (A t : ℝ)
    (N : ℕ) (k : Mode 3) : transportMode N (coefficients ν w A N t) k = 0 := by
  funext i
  unfold transportMode
  apply Finset.sum_eq_zero
  intro p _
  by_cases hq : k - p ∈ pair w
  · have h0 : k 0 - p 0 = 0 := first_zero w hw hq
    have hdot : (∑ j : Fin 3, coefficients ν w A N t p j * ((k j - p j : ℤ) : ℂ)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j = 0
      · subst j
        simp [h0]
      · simp [coefficients, hj]
    simp only [hdot, zero_mul]
  · simp [coefficients, hq]

/-- The projected ODE has this explicit two-mode solution for every cutoff. -/
def cosineTower (ν : ℝ) (w : Mode 3) (hw : w 0 = 0) (A : ℝ) :
    PeriodicGalerkinTower ν (cosineDatum w A) where
  coeff := coefficients ν w A
  support := by
    intro N t _ k hk i
    simp [coefficients, hk]
  reality := by
    intro N t _ k i
    by_cases hk : k ∈ unitModes 3 N <;> by_cases hki : k ∈ pair w ∧ i = 0 <;>
      simp [coefficients, mem_unitModes_neg, mem_pair_neg, hk, hki, rate, latticeSq_neg]
  solenoidal := by
    intro N t _ k
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : k ∈ pair w ∧ j = 0
    · obtain ⟨hk, rfl⟩ := h
      simp [first_zero w hw hk]
    · simp [coefficients, h]
  initial := by
    intro N k i
    simp [coefficients, cosineDatum, heat]
  equation := by
    intro N t _ k hk i
    have hrhs : periodicGalerkinRhs ν N (coefficients ν w A N t) k i =
        -((rate ν k : ℝ) : ℂ) * coefficients ν w A N t k i := by
      rw [periodicGalerkinRhs, transport_zero ν w hw A t N k]
      by_cases hz : k = 0 <;> simp [lerayMode, hz, rate]
    rw [hrhs]
    by_cases hki : k ∈ pair w ∧ i = 0
    · simpa only [coefficients, if_pos hk, if_pos hki] using
        (heat_derivative (rate ν k) A t).hasDerivWithinAt (s := Set.Ici 0)
    · simpa [coefficients, hk, hki] using
        (hasDerivAt_const t (0 : ℂ)).hasDerivWithinAt (s := Set.Ici 0)

private theorem normSq_bound (ν : ℝ) (hν : 0 ≤ ν) (w : Mode 3) (A : ℝ)
    (N : ℕ) (t : ℝ) (ht : 0 ≤ t) (k : Mode 3) (i : Fin 3) :
    Complex.normSq (coefficients ν w A N t k i) ≤ (A / 2) ^ 2 := by
  have hs : 0 ≤ latticeSq k := Finset.sum_nonneg (fun j _ => sq_nonneg (k j))
  have hr : 0 ≤ rate ν k := by
    unfold rate
    exact mul_nonneg (mul_nonneg hν (sq_nonneg _)) (by exact_mod_cast hs)
  have hexp : Real.exp (-rate ν k * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) ht)
  have hsquare : Real.exp (-rate ν k * t) ^ 2 ≤ 1 :=
    pow_le_one₀ (Real.exp_pos _).le hexp
  by_cases hk : k ∈ unitModes 3 N
  · by_cases hi : k ∈ pair w ∧ i = 0
    · rw [coefficients, if_pos hk, if_pos hi, Complex.normSq_ofReal,
        ← pow_two (heat (rate ν k) A t), heat, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg (A / 2)) hsquare
    · rw [coefficients, if_pos hk, if_neg hi, Complex.normSq_zero]
      exact sq_nonneg _
  · rw [coefficients, if_neg hk, Complex.normSq_zero]
    exact sq_nonneg _

/-- One finite constant controls every cutoff and every nonnegative time,
for arbitrary amplitude and any nonnegative viscosity. -/
theorem cosineTower_finiteCharge (ν : ℝ) (hν : 0 ≤ ν) (w : Mode 3)
    (hw : w 0 = 0) (A : ℝ) : (cosineTower ν w hw A).finiteCharge := by
  classical
  intro H
  refine ⟨∑ k ∈ pair w, ∑ _i : Fin 3, frequencyWeight k * (A / 2) ^ 2, ?_⟩
  intro N t ht _
  let row : Mode 3 → ℝ := fun k => ∑ i : Fin 3,
    frequencyWeight k * Complex.normSq (coefficients ν w A N t k i)
  change (∑ k ∈ unitModes 3 N, row k) ≤ _
  have hrestrict : (∑ k ∈ unitModes 3 N ∩ pair w, row k) =
      ∑ k ∈ unitModes 3 N, row k := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro k hk hmiss
    have hout : k ∉ pair w := fun h => hmiss (Finset.mem_inter.mpr ⟨hk, h⟩)
    simp [row, coefficients, hk, hout]
  rw [← hrestrict]
  apply le_trans (b := ∑ k ∈ pair w, row k)
  · apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    intro k _ _
    exact Finset.sum_nonneg (fun i _ =>
      mul_nonneg (frequencyWeight_nonneg k) (Complex.normSq_nonneg _))
  · apply Finset.sum_le_sum
    intro k _
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (normSq_bound ν hν w A N t ht k i)
      (frequencyWeight_nonneg k)

end ModifiedNSE.Shear
end
