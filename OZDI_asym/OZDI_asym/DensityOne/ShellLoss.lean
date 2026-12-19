import OZDI_asym.DensityOne.FrameMass
import OZDI_asym.DensityOne.SmallPrimes

/-!
# A common loss bound for detection on a dyadic shell

The grid size and the factorial mass estimates fit in a common exponential
budget. Even after all derivative steps its logarithmic cost is below the
allowance supplied by the dyadic shell.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

open Filter

def inverseBudget (s : ℕ) : ℝ := Real.exp ((s : ℝ) ^ 9)

private theorem loss_grid {t s : ℕ} (ht : ((t + 2) ^ 6) ^ (t + 1) ≤ s) :
    t ≤ s ∧ (grid t).card ≤ s := by
  have h : (t + 1) ^ 2 ≤ s := by
    calc
      _ ≤ (t + 2) ^ 2 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (t + 2) ^ 6 := pow_le_pow_right₀ (by omega : 1 ≤ t + 2) (by decide)
      _ = ((t + 2) ^ 6) ^ 1 := (pow_one _).symm
      _ ≤ ((t + 2) ^ 6) ^ (t + 1) :=
        pow_le_pow_right₀ (one_le_pow₀ (by omega : 1 ≤ t + 2)) (by omega)
      _ ≤ s := ht
  constructor
  · exact le_trans (by nlinarith [Nat.zero_le t] : t ≤ (t + 1) ^ 2) h
  · simpa only [grid, Finset.card_product, Finset.card_range, pow_two] using h

private theorem loss_rate {t s : ℕ} (hs : 12 ≤ s) (hc : jetMassConstant ≤ s)
    (ht : t ≤ s) :
    (s : ℝ) ≤ inverseBudget s ∧
      (jetMassConstant * (Nat.factorial t : ℝ)) ^ s ≤ inverseBudget s := by
  have h2 : (2 : ℝ) ≤ s := by exact_mod_cast (show 2 ≤ s by omega)
  have h1 : (1 : ℝ) ≤ s := by linarith
  have he : (s : ℝ) ≤ Real.exp s := by linarith [Real.add_one_le_exp (s : ℝ)]
  have hf : (Nat.factorial t : ℝ) ≤ Real.exp ((s : ℝ) * s) := by
    have h : (Nat.factorial t : ℝ) ≤ (s : ℝ) ^ s := by
      exact_mod_cast (Nat.factorial_le ht).trans (Nat.factorial_le_pow s)
    rw [Real.exp_nat_mul]
    exact h.trans (pow_le_pow_left₀ (Nat.cast_nonneg s) he s)
  have hb : jetMassConstant * (Nat.factorial t : ℝ) ≤ Real.exp (s + (s : ℝ) * s) := by
    rw [Real.exp_add]
    exact mul_le_mul (hc.trans he) hf (Nat.cast_nonneg _) (Real.exp_pos _).le
  unfold inverseBudget
  constructor
  · refine he.trans (Real.exp_monotone ?_)
    simpa only [pow_one] using pow_le_pow_right₀ h1 (by decide : (1 : ℕ) ≤ 9)
  · refine (pow_le_pow_left₀ (zero_le_one.trans (jetMassRate_ge_one t)) hb s).trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_monotone
    have hs2 : (s : ℝ) ≤ (s : ℝ) ^ 2 := by
      simpa only [pow_one] using pow_le_pow_right₀ h1 (by decide : (1 : ℕ) ≤ 2)
    calc
      _ ≤ (s : ℝ) * (2 * (s : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [hs2]) (Nat.cast_nonneg _)
      _ ≤ (s : ℝ) * ((s : ℝ) * (s : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
          (Nat.cast_nonneg _)
      _ = (s : ℝ) ^ 4 := by ring
      _ ≤ _ := pow_le_pow_right₀ h1 (by decide : (4 : ℕ) ≤ 9)

private theorem loss_coeff (P : Test) (n : ℕ) :
    ‖coefficients P n‖ ≤ ∑' l : ℕ, ‖coefficients P (l + 1)‖ := by
  cases n with
  | zero =>
    rw [ArithmeticFunction.map_zero, norm_zero]
    exact tsum_nonneg fun _ => norm_nonneg _
  | succ l =>
    simpa only [Finset.sum_singleton] using
      (coefficients_summable P).sum_le_tsum ({l} : Finset ℕ) (fun _ _ => norm_nonneg _)

private theorem loss_dyadic {i : ℕ} (hi : 4 ≤ i) : i ^ 2 ≤ 2 ^ i := by
  induction i, hi using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    calc
      (i + 1) ^ 2 ≤ i ^ 2 * 2 := by nlinarith only [hi, Nat.mul_le_mul_right i hi]
      _ ≤ 2 ^ i * 2 := Nat.mul_le_mul_right _ ih
      _ = 2 ^ (i + 1) := (pow_succ _ _).symm

private theorem loss_strict {i s t : ℕ} (hi : 4 ≤ i) (hs : 12 ≤ s)
    (ht : t ≤ s) (hsi : s ^ 16 ≤ i) :
    Real.exp (-shellU (2 ^ i) s) * inverseBudget s ^ ((8 * s + 4) * t) < 1 := by
  have hbudget : ((8 * s + 4) * t) * s ^ 9 < s ^ 26 := by
    have h8 : 8 * s + 4 ≤ s ^ 2 := by nlinarith only [hs, Nat.mul_le_mul_right s hs]
    calc
      _ ≤ (s ^ 2 * s) * s ^ 9 := Nat.mul_le_mul_right _ (Nat.mul_le_mul h8 ht)
      _ = s ^ 12 := by ring
      _ < _ := pow_lt_pow_right₀ (by omega : 1 < s) (by decide : 12 < 26)
  have hpower : s ^ 26 * s ^ 6 ≤ 2 ^ i := by
    calc
      _ = (s ^ 16) ^ 2 := by rw [← pow_add, ← pow_mul]
      _ ≤ i ^ 2 := Nat.pow_le_pow_left hsi _
      _ ≤ 2 ^ i := loss_dyadic hi
  have hu : (s : ℝ) ^ 26 ≤ shellU (2 ^ i) s := by
    have hp : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
    unfold shellU
    apply (le_div_iff₀ (pow_pos hp 6)).mpr
    exact_mod_cast hpower
  have hc : (((8 * s + 4) * t : ℕ) : ℝ) * (s : ℝ) ^ 9 < (s : ℝ) ^ 26 := by
    exact_mod_cast hbudget
  rw [inverseBudget, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_lt_one_iff]
  linarith only [hc, hu]

theorem shell_losses : ∀ᶠ i : ℕ in atTop,
    let s := shellSize i
    let t := shellDegree i
    let B := inverseBudget s
    2 ≤ B ∧ ((grid t).card : ℝ) ≤ B ∧ (s : ℝ) ≤ B ∧
    (∀ j ∈ grid t, ∀ n : ℕ, ‖jetAF j n‖ ≤ B) ∧
    ((t + 2) ^ 6) ^ t ≤ s ∧ ((colExps t).card : ℝ) ≤ B ∧
    (∀ e ∈ colExps t, ‖coefficients (colTest e) 1‖ ≤ B) ∧
    Real.exp (-shellU (2 ^ i) s) * B ^ ((8 * s + 4) * t) < 1 := by
  have hg : Tendsto (fun i : ℕ => (shellSize i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp shellSize_tendsto
  filter_upwards [eventually_ge_atTop (4 : ℕ), shellSize_tendsto.eventually_ge_atTop 12,
    hg.eventually_ge_atTop jetMassConstant, shellDegree_bound, shellDegree_monomials,
    shell_prime_power_bound] with i hi hs hc hd hm hp
  let t := shellDegree i
  let s := shellSize i
  obtain ⟨ht, hgrid⟩ := loss_grid hd
  obtain ⟨hb, hr⟩ := loss_rate hs hc ht
  have h2 : (2 : ℝ) ≤ s := by exact_mod_cast (show 2 ≤ s by unfold s; omega)
  refine ⟨h2.trans hb, (Nat.cast_le.mpr hgrid).trans hb, hb, ?_, hp _ le_rfl,
    (Nat.cast_le.mpr ((card_colExps t).trans hm)).trans hb, ?_,
    loss_strict hi hs ht (shellSize_pow_le i)⟩
  · intro j hj n
    rw [grid] at hj
    have hjet : j.2 ≤ t :=
      Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hj).2)
    have hterm : ‖jetAF j n‖ ≤ jetMassConstant * (Nat.factorial j.2 : ℝ) := by
      simpa only [coefficients, MvPolynomial.aeval_X] using
        (loss_coeff (MvPolynomial.X j) n).trans (coefficients_X_mass j)
    have hfac : (Nat.factorial j.2 : ℝ) ≤ Nat.factorial t :=
      Nat.cast_le.mpr (Nat.factorial_le hjet)
    have hrate := hterm.trans (mul_le_mul_of_nonneg_left hfac
      (zero_le_one.trans jetMassConstant_ge_one))
    refine hrate.trans (le_trans ?_ hr)
    simpa only [pow_one] using
      pow_le_pow_right₀ (jetMassRate_ge_one t) (show 1 ≤ shellSize i by omega)
  · intro e he
    have hj : Encodable.encode e ∈ monoCols t := by
      rw [monoCols]
      exact Finset.mem_image_of_mem Encodable.encode he
    have hm' := monoBasis_mass hj
    rw [monoBasis, monoExp_encode] at hm'
    exact (loss_coeff (colTest e) 1).trans
      (hm'.trans ((pow_le_pow_right₀ (jetMassRate_ge_one t) ht).trans hr))

end Secondgen.Admission.OZDIAsym.DensityOne

end
