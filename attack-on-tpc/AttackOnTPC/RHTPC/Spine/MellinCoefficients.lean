import AttackOnTPC.RHTPC.Spine.PacketCutoff

/-!
# Two coefficient estimates without a test cutoff

The same normalized Mellin series is evaluated at frequency zero and
at one fixed real frequency. Absolute convergence and the passage back
to finite packets are proved here.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology

namespace AttackOnTPC.RHTPC

private def countK : ℝ := 1 + (h 2)⁻¹ + (Real.log 2)⁻¹

private theorem countK_ge : 1 ≤ countK := by
  have hh := inv_nonneg.mpr (h_nonneg 2)
  have hl := inv_nonneg.mpr (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  unfold countK
  linarith

private theorem discrepancy_quadratic (n : ℕ) : |U n| ≤ countK * (n:ℝ)^2 := by
  have hK := countK_ge
  have hp := zero_le_one.trans hK
  apply abs_le.mpr
  constructor
  · have hl := (le_max_right 0 (-U n)).trans (negative_U_le n)
    linarith only [hl, le_mul_of_one_le_left (sq_nonneg (n:ℝ)) hK]
  · unfold U
    calc
      _ ≤ ∑ _m ∈ Finset.Icc 2 n, countK * (n:ℝ) := by
        refine Finset.sum_le_sum fun m hm => ?_
        obtain ⟨hm2,hmn⟩ := Finset.mem_Icc.mp hm
        have hC : 0 ≤ C m :=
          Finset.sum_nonneg fun j _ => inv_nonneg.mpr (h_nonneg j)
        refine (sub_le_self _ (Nat.cast_nonneg _)).trans ((Nat.floor_le hC).trans ?_)
        have hl : (h 2)⁻¹ ≤ countK := by
          unfold countK
          linarith only [inv_nonneg.mpr (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
        have hj : (Real.log 2)⁻¹ ≤ countK := by
          unfold countK
          linarith only [inv_nonneg.mpr (h_nonneg 2)]
        calc
          C m ≤ ∑ _i ∈ Finset.Icc 2 m, countK := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi2 := (Finset.mem_Icc.mp hi).1
            by_cases he : i = 2
            · simpa only [he] using hl
            · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
              have hj2 : 2 ≤ j := by omega
              have hg := Real.log_le_log (by norm_num : (0:ℝ) < 2)
                (by exact_mod_cast hj2 : (2:ℝ) ≤ j)
              exact (inv_anti₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))
                (hg.trans (log_le_h_succ hj2))).trans hj
          _ ≤ _ := by
            rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, mul_comm countK]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hp
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
        refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show n + 1 - 2 ≤ n by omega))
          (mul_nonneg hp (Nat.cast_nonneg _))).trans_eq ?_
        ring

def packetTerm (b τ : ℝ) (m n : ℕ) : ℂ :=
  ((U n * logPacket b m n : ℝ) : ℂ) * (n : ℂ)^(-(τ : ℂ) * Complex.I)

def packetCoeff (b τ : ℝ) (m : ℕ) : ℂ := ∑' n : ℕ, packetTerm b τ m n

private theorem packetTerm_small {n : ℕ} (hn : n < 2) (b τ : ℝ) (m : ℕ) :
    packetTerm b τ m n = 0 := by
  simp [packetTerm, U, Finset.Icc_eq_empty_of_lt hn]

theorem packetTerm_summable {u : ℝ} (hu : 0 < u) (t : ℕ) (τ : ℝ) (m : ℕ) :
    Summable (packetTerm (u + t + 4) τ m) := by
  let R := (u + t + 4) / u
  have hr : 0 < R := by unfold R; positivity
  have hk := zero_le_one.trans countK_ge
  have hz : Summable (fun n : ℕ => (n : ℝ)^(-(2:ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  refine Summable.of_norm_bounded (hz.mul_left (countK * R^m)) fun n => ?_
  by_cases hn : 2 ≤ n
  · have hb : 0 < u + (t : ℝ) + 4 := by positivity
    have hp := (logPacket_bounds hb m hn).1
    rw [packetTerm, norm_mul, packet_zero_phase τ hn, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have ht := Real.rpow_le_one_of_one_le_of_nonpos hn'
      (neg_nonpos.mpr (Nat.cast_nonneg (α := ℝ) t))
    refine (mul_le_mul_of_nonneg_right (discrepancy_quadratic n) hp).trans ?_
    rw [mul_assoc, packet_rescale (by omega) t m hu, mul_assoc countK (R^m)]
    refine mul_le_mul_of_nonneg_left ?_ hk
    refine (mul_le_of_le_one_right (by positivity) (logPacket_bounds hu m hn).2).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) ht) (by positivity)
  · rw [packetTerm_small (by omega) _ _ _, norm_zero]
    positivity

theorem packetCoeff_limit {u : ℝ} (hu : 0 < u) (t : ℕ) (τ : ℝ) (m : ℕ) :
    Tendsto (fun Y : ℕ => ∑ n ∈ Finset.Icc 2 Y, packetTerm (u + t + 4) τ m n)
      atTop (𝓝 (packetCoeff (u + t + 4) τ m)) := by
  have ht : Tendsto (fun Y : ℕ => Y+1) atTop atTop := by
    refine tendsto_atTop.2 fun N => ?_
    filter_upwards [eventually_ge_atTop N] with Y hY
    exact hY.trans (Nat.le_succ Y)
  refine ((packetTerm_summable hu t τ m).hasSum.tendsto_sum_nat.comp ht).congr fun Y => ?_
  symm
  refine Finset.sum_subset ?_ ?_
  · intro n hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hn).2)
  · intro n hn he
    have hp := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    exact packetTerm_small (lt_of_not_ge (fun h => he (Finset.mem_Icc.mpr ⟨h,hp⟩))) _ _ _

theorem packetGap_limit {u : ℝ} (hu : 0 < u) (t : ℕ) (τ : ℝ) (m : ℕ) :
    Tendsto (fun Y : ℕ => packetGap (u + t + 4) τ m Y)
      atTop (𝓝 (‖packetCoeff (u + t + 4) τ m‖ - (packetCoeff (u + t + 4) 0 m).re)) := by
  have ht := (packetCoeff_limit hu t τ m).norm
  have h0 := (Complex.continuous_re.tendsto _).comp (packetCoeff_limit hu t 0 m)
  refine (ht.sub h0).congr fun Y => ?_
  simp [Function.comp_apply, packetTerm, packetGap, Complex.re_sum]

/-- Two estimates of full normalized coefficients, independent of X.
The exponential bases may be chosen strictly inside the two growth rates. -/
def MellinCoefficients : Prop :=
  ¬ _root_.RiemannHypothesis →
    ∃ (t : ℕ) (u c A τ : ℝ), 0 < t ∧ 0 < u ∧ 0 < c ∧ 0 < A ∧
      5 / 2 < c * Real.log A ∧ c * Real.log (((u + t + 4) / u) / A) < t ∧
      ∀ᶠ k : ℕ in atTop, ∃ m : ℕ, m ≤ k ∧
        ‖packetCoeff (u + t + 4) 0 m‖ ≤ A^k ∧
        2 * A^k < ‖packetCoeff (u + t + 4) τ m‖

theorem packetGap_of_coefficients (h : MellinCoefficients) : MellinPacketGap := by
  intro hf
  obtain ⟨t,u,c,A,τ,ht,hu,hc,hA,ha,hr,hgap⟩ := h hf
  refine ⟨t,u,c,A,τ,ht,hu,hc,hA,ha,hr,?_⟩
  filter_upwards [hgap] with k hk
  obtain ⟨m,hm,hreal,hshift⟩ := hk
  have hre := (Complex.re_le_norm _).trans hreal
  have hlim := packetGap_limit hu t τ m
  have hev := (tendsto_order.1 hlim).1 (A^k) (by linarith only [hre,hshift])
  exact ⟨m,hm,(hev.mono fun _ hy => hy.le).frequently⟩

theorem deficitTest_of_coefficients (h : MellinCoefficients) : DeficitTest :=
  deficitTest_of_packetGap (packetGap_of_coefficients h)

end AttackOnTPC.RHTPC
