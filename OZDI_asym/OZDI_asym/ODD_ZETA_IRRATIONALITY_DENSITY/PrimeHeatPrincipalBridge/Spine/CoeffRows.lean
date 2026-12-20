import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.Spine.CoeffSpace
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.Spine.ShiftNorm
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.Spine.FiniteEnergy
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.Spine.ScalarTail

/-! The row families are explicit shifts in a single complex coefficient space.
Only scalar coefficient identities are requested from the Laguerre model. -/
set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge

open Filter

/-- Coefficients of 1 − z U b_X at X = N⁴, from the ordinary Laguerre
integrals on the finite interval. -/
def cutCoeff (N : ℕ) : ℕ → ℂ
  | 0 => 1
  | k+1 => -((∫ y in (0:ℝ)..Real.log ((N:ℝ)^4),
      fractional y * ordinaryLaguerre k y * Real.exp (-y) : ℝ) : ℂ)

/-- The only analytic identifications at this cutoff. The lag condition
is needed for k < N only, including the diagonal k = 0. -/
structure CutParseval (N : ℕ) : Prop where
  lagSum : ∀ k : ℕ, k < N →
    HasSum (fun j => (star (cutCoeff N j) * cutCoeff N (j+k)).re) (lag N k)
  tailSum : HasSum (fun j => ‖baseCoeff j - cutCoeff N j‖^2) (exactMass - lag N 0)

def LaguerreData : Prop :=
  ∀ N : ℕ, 0 < N → CutParseval N

theorem cutCoeff_one_succ (j : ℕ) : cutCoeff 1 (j+1) = 0 := by
  simp [cutCoeff]

/-- At the first cutoff the sole lag is the mass of the coordinate at 0.
The tail assertion is exactly Parseval for the base series. -/
theorem firstCut_iff_energy : CutParseval 1 ↔ BaseEnergy exactMass := by
  have ht :
      HasSum (fun j => ‖baseCoeff j - cutCoeff 1 j‖^2) (exactMass - lag 1 0) ↔
      BaseEnergy exactMass := by
    unfold BaseEnergy
    rw [← hasSum_nat_add_iff' (f := fun j => ‖baseCoeff j - cutCoeff 1 j‖^2) 1,
      ← hasSum_nat_add_iff' (f := fun j => ‖baseCoeff j‖^2) 1]
    have h0 : cutCoeff 1 0 = 1 := rfl
    simp [Finset.sum_range_one, h0, baseCoeff_zero, cutCoeff_one_succ, lag_one_zero]
  constructor
  · intro h
    exact ht.mp h.tailSum
  · intro h
    refine ⟨?_, ht.mpr h⟩
    intro k hk
    have he : k = 0 := by omega
    subst k
    rw [lag_one_zero]
    apply (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr_fun
    intro j
    cases j with
    | zero => simp [cutCoeff]
    | succ j => simp [cutCoeff]

theorem LaguerreData.energy (h : LaguerreData) : BaseEnergy exactMass :=
  firstCut_iff_energy.mp (h 1 Nat.one_pos)

variable {N : ℕ}

theorem CutParseval.energy (h : CutParseval N) (hn : 0 < N) :
    HasSum (fun j => ‖cutCoeff N j‖^2) (lag N 0) := by
  apply (h.lagSum 0 hn).congr_fun
  intro j
  simp only [Nat.add_zero, Complex.sq_norm, Complex.normSq_apply, Complex.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem CutParseval.mass_le (h : CutParseval N) : lag N 0 ≤ exactMass := by
  apply sub_nonneg.mp
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds h.tailSum.tendsto_sum_nat
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

def shiftedRows (N : ℕ) (c : ℕ → ℂ) {A : ℝ}
    (hc : HasSum (fun j => ‖c j‖^2) A) (i : Fin N) : CoeffSpace :=
  ofSequence (shiftCoeff c i.val) (shift_norm_hasSum hc i.val).summable

variable {A : ℝ} {c : ℕ → ℂ}

theorem shiftedRows_norm (hc : HasSum (fun j => ‖c j‖^2) A) (i : Fin N) :
    ‖shiftedRows N c hc i‖^2 = A :=
  (coeff_norm (shiftedRows N c hc i)).unique (shift_norm_hasSum hc i.val)

theorem shiftedRows_first (hc : HasSum (fun j => ‖c j‖^2) A) (hc0 : c 0 = 1)
    (hn : 0 < N) (q : Fin N → ℝ) :
    combine (shiftedRows N c hc) q 0 = (q ⟨0,hn⟩ : ℂ) := by
  rw [coeff_combine]
  change (∑ i : Fin N, (q i : ℂ) * shiftCoeff c i.val 0) = _
  rw [Finset.sum_eq_single (⟨0,hn⟩ : Fin N)]
  · simp [shiftCoeff, hc0]
  · intro i _ hi
    have hpos : ¬ i.val ≤ 0 := by
      intro he
      apply hi
      apply Fin.ext
      exact Nat.eq_zero_of_le_zero he
    rw [shiftCoeff, if_neg hpos, mul_zero]
  · exact fun h => False.elim (h (Finset.mem_univ _))

theorem shiftedRows_constant (hc : HasSum (fun j => ‖c j‖^2) A) (hc0 : c 0 = 1)
    (hn : 0 < N) (q : Fin N → ℝ) :
    (q ⟨0,hn⟩)^2 ≤ ‖combine (shiftedRows N c hc) q‖^2 := by
  have he := sum_le_hasSum ({0} : Finset ℕ) (fun _ _ => sq_nonneg _)
    (coeff_norm (combine (shiftedRows N c hc) q))
  rw [Finset.sum_singleton, shiftedRows_first hc hc0 hn, Complex.norm_real,
    Real.norm_eq_abs, sq_abs] at he
  exact he

theorem shiftedRows_lag (hc : HasSum (fun j => ‖c j‖^2) A)
    (hl : ∀ k : ℕ, k < N → HasSum (fun j => (star (c j) * c (j+k)).re) (lag N k))
    (i j : Fin N) :
    (inner ℂ (shiftedRows N c hc i) (shiftedRows N c hc j)).re = finiteGramX N i j := by
  have hk : (i.val-j.val)+(j.val-i.val) < N := by omega
  exact (coeff_inner (shiftedRows N c hc i) (shiftedRows N c hc j)).unique
    (shift_inner_hasSum (c := c) i.val j.val (hl _ hk))

theorem shiftedRows_tail (ha : BaseEnergy exactMass)
    (h : CutParseval N) (hn : 0 < N) (i : Fin N) :
    ‖shiftedRows N baseCoeff ha i - shiftedRows N (cutCoeff N) (h.energy hn) i‖^2 =
      exactMass - lag N 0 := by
  apply (coeff_norm _).unique
  apply (shift_norm_hasSum (c := fun j => baseCoeff j - cutCoeff N j)
    h.tailSum i.val).congr_fun
  intro k
  simp only [lp.coeFn_sub, Pi.sub_apply, shiftedRows, ofSequence_apply, shift_diff]

/-- At each index the two vectors are the actual coefficient shifts.
The Gram relation, constant domination and every polynomial series
are conclusions, with no row family or polynomial witness supplied. -/
theorem rows_of_parseval (ha : BaseEnergy exactMass)
    (h : CutParseval N) (hn : 0 < N) :
    Rows hn (shiftedRows N baseCoeff ha)
      (shiftedRows N (cutCoeff N) (h.energy hn)) := by
  constructor
  · intro i
    exact (shiftedRows_norm (c := baseCoeff) ha i).trans_le scalar_le_two
  · intro i
    exact (shiftedRows_norm (h.energy hn) i).trans_le (h.mass_le.trans scalar_le_two)
  · intro i
    rw [shiftedRows_tail ha h hn]
    exact scalar_lag_tail N hn
  · exact coeff_gram (shiftedRows_lag (h.energy hn) h.lagSum)
  · exact shiftedRows_constant (h.energy hn) (by rfl) hn
  · intro q
    let U := shiftedRows N baseCoeff ha
    refine ⟨fun k => combine U q k, shiftedRows_first (c := baseCoeff) ha
      baseCoeff_zero hn q, coeff_norm (combine U q), ?_⟩
    intro s hs
    have hp := product_hasSum q (disk_norm_lt_one hs)
    rw [diskProfile_eq hs] at hp
    apply hp.congr_fun
    intro k
    exact congrArg (fun z : ℂ => z * ((s - 1) / s) ^ k) (coeff_combine U q k)

theorem realizes_of_laguerre (h : LaguerreData) : Realizes CoeffSpace := by
  intro n hn
  exact ⟨_, _, rows_of_parseval h.energy (h n hn) hn⟩

end PrimeRadialHeatIsometry.PrincipalBridge

end
