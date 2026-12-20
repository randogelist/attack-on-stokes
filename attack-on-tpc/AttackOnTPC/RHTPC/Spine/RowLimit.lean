import AttackOnTPC.RHTPC.Spine.AbelGap

/-!
# Distribution of the von Mangoldt function at cube cutoffs

Only the residue class −2 for odd moduli up to k is used. At X = k³
the sum of the unweighted errors o(X / log k) suffices. The two
changes of support are bounded before taking the limit.
-/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

namespace AttackOnTPC.RHTPC

def psiRow (X d : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ioc 0 X).filter (fun n => d ∣ n + 2), ArithmeticFunction.vonMangoldt n

def cubePsiError (k : ℕ) : ℝ :=
  ∑ d ∈ (Finset.Icc 1 k).filter Odd,
    |psiRow (k^3) d - ((k^3 : ℕ) : ℝ) / (Nat.totient d : ℝ)|

/-- The fixed-residue cube specialization of Bombieri–Vinogradov. -/
def CubeBV : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    Real.log k * cubePsiError k ≤ ε * ((k^3 : ℕ) : ℝ)

private def rowTail (X : ℕ) : ℝ :=
  Real.log 2 + (Chebyshev.psi X - Chebyshev.theta X)

/-- The discarded mass is bounded by the prime 2 and all proper prime powers. -/
private theorem row_psi_error (X d : ℕ) :
    |row X d - psiRow X d| ≤ rowTail X := by
  let A := (Finset.Ioc 0 X).filter (fun n => d ∣ n + 2)
  let P := (starts X).filter (fun p => d ∣ p + 2)
  let f : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n
  have hf (n : ℕ) : 0 ≤ f n := ArithmeticFunction.vonMangoldt_nonneg
  have hrow : row X d = ∑ n ∈ P, f n := by
    unfold row
    refine Finset.sum_congr rfl fun n hn => ?_
    have hp : n.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
    exact (ArithmeticFunction.vonMangoldt_apply_prime hp).symm
  have hsub : P ⊆ A := by
    intro n hn
    simp only [P, starts, Finset.mem_filter, Finset.mem_Icc] at hn
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le (by decide : 0 < 3) hn.1.1.1, hn.1.1.2⟩, hn.2⟩
  have hlow : (∑ n ∈ P, f n) ≤ ∑ n ∈ A, f n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hf n)
  have hpr : A.filter Nat.Prime ⊆ insert 2 P := by
    intro n hn
    simp only [A, Finset.mem_filter, Finset.mem_Ioc] at hn
    rcases eq_or_ne n 2 with he | he
    · exact Finset.mem_insert.mpr (Or.inl he)
    have hn2 := hn.2.two_le
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hn.1.1.2⟩, hn.2⟩, hn.1.2⟩))
  have htwo : 2 ∉ P := by simp [P, starts]
  have hprime : (∑ n ∈ A.filter Nat.Prime, f n) ≤ Real.log 2 + ∑ n ∈ P, f n := by
    have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := f) hpr (fun n _ _ => hf n)
    have ht : f 2 = Real.log 2 := by
      simpa only [Nat.cast_two] using ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two
    rwa [Finset.sum_insert htwo, ht] at hh
  have hproper : (∑ n ∈ A.filter (fun n => ¬n.Prime), f n) ≤
      Chebyshev.psi X - Chebyshev.theta X := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => hf n)
    intro n hn
    obtain ⟨ha, hp⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, hp⟩
  rw [hrow, abs_sub_comm]
  change |(∑ n ∈ A, f n) - ∑ n ∈ P, f n| ≤ rowTail X
  rw [abs_of_nonneg (sub_nonneg.mpr hlow), rowTail]
  linarith only [Finset.sum_filter_add_sum_filter_not A Nat.Prime f, hprime, hproper]

private theorem cube_moduli_subset {k : ℕ} (hk : 1 ≤ k) :
    smallModuli (k^3) ⊆ (Finset.Icc 1 k).filter Odd := by
  intro d hd
  simp only [smallModuli, Finset.mem_filter, Finset.mem_Icc] at hd
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd.1.1, ?_⟩, hd.2.2⟩
  by_contra! hlt
  have hpow : (k+1)^3 ≤ k^3 + 2 := (Nat.pow_le_pow_left hlt 3).trans hd.2.1
  nlinarith

private theorem meanError_cube_le {k : ℕ} (hk : 1 ≤ k) :
    meanError (k^3) ≤ cubePsiError k + (k : ℝ) * rowTail (k^3) := by
  have htail : 0 ≤ rowTail (k^3) := (abs_nonneg _).trans (row_psi_error (k^3) 1)
  have hcard : (smallModuli (k^3)).card ≤ k := by
    have hc := Finset.card_le_card ((cube_moduli_subset hk).trans
      (Finset.filter_subset Odd (Finset.Icc 1 k)))
    rwa [Nat.card_Icc, Nat.add_sub_cancel] at hc
  unfold meanError
  calc
    _ ≤ ∑ d ∈ smallModuli (k^3),
        (|psiRow (k^3) d - ((k^3 : ℕ) : ℝ) / (Nat.totient d : ℝ)| + rowTail (k^3)) := by
      refine Finset.sum_le_sum fun d _ => ?_
      rw [add_comm]
      exact (abs_sub_le _ (psiRow (k^3) d) _).trans
        (add_le_add (row_psi_error (k^3) d) le_rfl)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      unfold cubePsiError
      exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (cube_moduli_subset hk)
        (fun _ _ _ => abs_nonneg _)) (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) htail)

private theorem signedRow_cube_bound {k : ℕ} (hk : 1 ≤ k) :
    |signedRowError (k^3)| ≤ Real.log k * cubePsiError k +
      Real.log k * ((k : ℝ) * rowTail (k^3)) := by
  have hs := smallMain_discrepancy (k^3)
  rw [smallMain_eq_sub_signed, sub_right_comm, sub_self, zero_sub, abs_neg] at hs
  refine hs.trans ?_
  rw [← mul_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (meanError_cube_le hk)
    (Real.log_nonneg (by exact_mod_cast hk : (1 : ℝ) ≤ k)))
  rw [bvError, meanError, Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd => ?_
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp (cube_moduli_subset hk hd)).1
  exact mul_le_mul_of_nonneg_right
    (Real.log_le_log (Nat.cast_pos.mpr hl) (Nat.cast_le.mpr hu)) (abs_nonneg _)

private theorem rowTail_small (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      Real.log k * ((k : ℝ) * rowTail (k^3)) ≤ ε * ((k^3 : ℕ) : ℝ) := by
  obtain ⟨C, hC, hbig⟩ := Chebyshev.isBigO_psi_sub_theta_sqrt.exists_pos
  obtain ⟨Y, hY⟩ := eventually_atTop.1 hbig.bound
  obtain ⟨Z, hZ⟩ := eventually_atTop.1
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (by positivity : 0 < ε / (C + 1)))
  obtain ⟨N, hN⟩ := exists_nat_gt (max Y Z)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (1 : ℕ)] with k hk hk1
  have hk3 : k ≤ k^3 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hk1 (by decide : 1 ≤ (3 : ℕ)))
  have hmax := hN.le.trans (Nat.cast_le.mpr hk)
  let x : ℝ := ((k^3 : ℕ) : ℝ)
  have hx : 1 ≤ x := by unfold x; exact_mod_cast (hk1.trans hk3)
  have hx1 : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  have hb := hY x (((le_max_left Y Z).trans hmax).trans (Nat.cast_le.mpr hk3))
  change ‖Chebyshev.psi x - Chebyshev.theta x‖ ≤ C * ‖Real.sqrt x‖ at hb
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hb
  have htail : rowTail (k^3) ≤ (C+1) * Real.sqrt x := by
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    change Real.log 2 + (Chebyshev.psi x - Chebyshev.theta x) ≤ _
    linarith only [h2, hx1, (le_abs_self _).trans hb]
  have hlog := Real.log_nonneg (by exact_mod_cast hk1 : (1 : ℝ) ≤ k)
  have hl := hZ k ((le_max_right Y Z).trans hmax)
  change ‖Real.log k‖ ≤ ε / (C + 1) * ‖(k : ℝ) ^ (1 / 2 : ℝ)‖ at hl
  rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg hlog,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), div_mul_eq_mul_div] at hl
  have hfactor := (le_div_iff₀ (by positivity : 0 < C + 1)).mp hl
  have hsqrt : Real.sqrt x = (k : ℝ) * Real.sqrt k := by
    unfold x
    rw [Nat.cast_pow, pow_succ (k : ℝ) 2, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (Nat.cast_nonneg k)]
  calc
    _ ≤ Real.log k * ((k : ℝ) * ((C+1) * Real.sqrt x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg k)) hlog
    _ = (Real.log k * (C+1)) * ((k : ℝ)^2 * Real.sqrt k) := by rw [hsqrt]; ring
    _ ≤ (ε * Real.sqrt k) * ((k : ℝ)^2 * Real.sqrt k) :=
      mul_le_mul_of_nonneg_right hfactor (by positivity)
    _ = ε * (k : ℝ)^2 * (Real.sqrt k * Real.sqrt k) := by ring
    _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg k), Nat.cast_pow]; ring

theorem normalizedRow_tendsto (h : CubeBV) : Tendsto normalizedRow atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have ht : 0 < ε / 3 := by positivity
  filter_upwards [h _ ht, rowTail_small _ ht, eventually_ge_atTop (1 : ℕ)] with k hv hr hk
  have hx : 0 < ((k^3 : ℕ) : ℝ) := by positivity
  rw [Real.dist_eq, sub_zero, normalizedRow, abs_div, abs_of_pos hx, div_lt_iff₀ hx]
  linarith only [signedRow_cube_bound hk, hv, hr, mul_pos he hx]

end AttackOnTPC.RHTPC
