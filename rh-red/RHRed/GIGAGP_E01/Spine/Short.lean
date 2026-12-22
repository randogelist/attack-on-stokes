import New.Endgame.LongForms

/-!
GIGA_GP E01 · Short
Adapted from the New/ sources in the compact GRH proof by Levent Alpöge
with Claude, copyright 2026 Anthropic, PBC. Licensed under Apache 2.0.
Source revision 3038dd369aadc77de952249f68bc0b729c222e5c, attack-on-stokes.
The E01 variants keep pointwise bounds and a common comparison scalar.
-/

set_option autoImplicit true

-- New/Endgame/ShortAndEnough.lean L130–168. Record the index function.
section
open Finset Module Parameters Real Stirling Submodule LevelPlaces.LevelForm
variable {P} (D : Data P)

noncomputable def Data.gpIndexPower (nt p : ℕ) : ℕ :=
  nt * ⌊D.allowedLoss p * finrank ℂ D.Column⌋₊

noncomputable def Data.gpIndex (nt p : ℕ) : ℝ :=
  (D.gpIndexPower nt p : ℝ) * log p

lemma Data.gpIndex_le (nt p : ℕ) :
    D.gpIndex nt p ≤ nt * (finrank ℂ D.Column : ℝ) * (D.allowedLoss p * log p) := by
  have hn : 0 ≤ D.allowedLoss p * (finrank ℂ D.Column : ℝ) := by
    unfold Data.allowedLoss Data.loss
    split_ifs <;> positivity
  rw [gpIndex, gpIndexPower, Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.floor_le hn) (Nat.cast_nonneg nt)) (log_natCast_nonneg p)).trans_eq (by ac_rfl)

def Data.GPIndexLe {n} (y : Fin n → D.rows) (nt : ℕ) δ := let e := D.gpIndex nt; (∀ U, ∑ l ∈ U, e l ≤ δ) ∧
  ∀ l [Fact l.Prime] (ι : PadicPlace l) ϑ, l.Coprime ϑ.levelNorm → ∃ u :
  Matrix _ _ embValRing, (-e l).exp ≤ ‖ιₚ u.det‖ ∧ ∀ i, D.Θ ϑ (∑ k, u i k • y k) ∈ integralForms ι

lemma Data.gp_short_forms_tight : ∃ q > (0 : ℚ), ∃ B, B = (q : ℂ) • D.projectedPoincare ∧ (∃ S ⊆
  D.integralRamified, span ℂ S = ⊤ ∧ ∀ φ ∈ S, ∀ s σ, (D.Θ 1 (B s φ)).normSqAt σ ≤ exp (D.mainHeight
  - D.m * D.remainder + (D.x ^ 99 + 5 * D.budget))) ∧ ∀ (t : Finset D.G) n (y : Fin n → _), (∀ i, y i ∈
  Set.image2 (B ·) t D.integralRamified) → D.GPIndexLe y (#t) (#t * finrank ℂ D.Column * D.budget) := by
  -- `q` divides out the gains, less the allowed losses
  obtain ⟨q, q0, e, v⟩ := exists_rat_log_eq_and_padic_norm_eq (D.nonsplitPrimes ∪ {D.N})
    (fun l ↦ ⌊D.allowedLoss l - ite (l ∈ D.nonsplitPrimes)
    (D.gain l) 0⌋) (by grind [N_prime]) (by grind [allowedLoss, Int.floor_zero])
  choose Ψ G S using D.seesaw.choose_spec
  refine ⟨q, q0, _, rfl, ⟨_, fun φ k l _ _ ↦ ⟨φ.1.2, k.1 l⟩, D.span_short_ramifiedColumns,
    fun φ k s σ ↦ (map_smul (D.projectedPoincare s) .. ▸ normSqAt_goodProjTranslate_le
    (S .. ▸ weylNormSq_Bmu_le (B := 2 * log q + D.budget)
    (G 1) (by simpa [two_mul, exp_add, exp_log, q0, sq] using k.2 σ ·) ·)).trans (by
    grw [e, heightPerRow_le, Int.floor_le]
    simp [sub_mul, -mem_filter, -union_singleton]
    grw [sum_allowedLoss_mul_log_le] <;> first | rfl | exact le_of_eq (by ring_nf))⟩, fun t n y h ↦
    ⟨fun U ↦ by
      refine (sum_le_sum (fun p _ ↦ D.gpIndex_le _ p)).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (D.sum_allowedLoss_mul_log_le U) (by positivity), fun l _ ι ϑ c ↦
    (exists_indexDvd_Bmu_divisible (Int.ceil_lt_add_one _)).elim fun n a ↦ a.2.elim fun _ b ↦
    (IndexDvd.sup (N' := (integralForms ι).comap ((D.Θ ϑ).restrictScalars embValRing)) (f :=
    ((q : ℂ) • D.projectedPoincare · |>.restrictScalars embValRing)) (fun s ↦ b.1.comap
    (D.ramifiedColumns.subtype.restrictScalars _) le_rfl fun φ _ h ↦ congr($((D.Θ ϑ).map_smul ..) ∈
    integralForms ι).mpr (goodProjTranslate_mem_integralForms ι (fun g ↦ by
    erw [weylGauge_smul, congr($(S ..).1 g)]
    simpa [v, weylGauge_smul, ← Int.floor_neg] using (b.2 _ _ (G ϑ) c _ h φ.2).2 g) s)) t _ y
    fun k ↦ subset_span (.inl (Set.image2_subset_left (by exact fun _ ↦ (· l)) (h k)))).imp
    fun u ⟨k, h⟩ ↦ ⟨?_, h⟩⟩⟩
  · apply (Valuation.valuationSubring.integers _).le_of_dvd at k
    simp [norm_p_eq_inv, ← NNReal.coe_le_coe] at k
    grw [← k, ← le_log_iff_exp_le] <;> simp [NeZero.pos]
    have hfl : (n : ℝ) ≤ (⌊D.allowedLoss l * finrank ℂ D.Column⌋₊ : ℝ) :=
      Nat.cast_le.mpr (Nat.le_floor a.1)
    simp only [gpIndex, gpIndexPower, Nat.cast_mul]
    linarith [mul_le_mul_of_nonneg_right hfl (mul_nonneg (#t).cast_nonneg (log_natCast_nonneg l))]

lemma Data.gp_short_cost_le : D.x ^ 99 + 5 * D.budget ≤ D.logB * D.budget :=
  D.le_of_hasLogBound
end

-- New/Endgame/LongForms.lean L78–92
section
open Finset LinearMap Real Submodule LevelPlaces.LevelForm
lemma Data.gp_family_tight {P} (D : Data P) : ∃ n, ∃ y : Fin n → _, LinearIndependent ℂ y ∧
    (1 - 4 / D.b ^ 2) * D.rowDim ≤ n ∧
  (∃ nt, ∃ δ ≤ 5 * D.rowDim * log (1 + D.b ^ 2) * D.budget, D.GPIndexLe y nt δ) ∧ ∀ σ,
  covolumeSq (D.Θ 1 ∘ y) σ ≤ exp (n * (D.mainHeight - D.m * D.remainder + (D.x ^ 99 + 5 * D.budget))) := by
  obtain ⟨⟨q, q0, B, hB, ⟨S, hS, sp, size⟩, index⟩, -, -, t, ht, big⟩ :=
    D.gp_short_forms_tight, D.enough_forms
  -- the family: a basis among the translates
  let Y := Set.image2 (B ·) t S
  obtain ⟨y, hy, -, i⟩ := exists_fun_fin_finrank_span_eq ℂ Y
  rw [(by simp [Y, ← Set.iUnion_image_left, span_iUnion₂, sp]
          simp [hB, range_smul, q0.ne'] : iSup _ = span ℂ Y)] at big
  -- index and length
  exact ⟨_, y, i, big, ⟨#t, _, mul_le_mul_of_nonneg_right ht (HasLogBound.pos D).le, index t _ y
    (Set.image2_subset_left hS <| hy ·)⟩, fun σ ↦ covolumeSq_le
    (have ⟨s, _, φ, h, e⟩ := hy ·; by simpa [e] using size φ h s σ)⟩
end

-- New/Endgame/LongForms.lean L19–32, prior to the final coarse estimate.
section
open Finset LinearMap Real Submodule LevelPlaces.LevelForm
variable {P} {D : Data P}

/-- Keep the exact square cost. The single-lift theorem remains unchanged. -/
lemma Data.gp_tight_volume_sq {θ} (o : D.IsFitFamily θ) : HeightLe (2 * D.rowDim *
  (D.logB * D.budget - D.mainHeight + (D.m : ℝ)^2 * D.t * D.x^999))
    fun ι ↦ D.𝔷 (1 : D.MFoldTwist) ^ 2 / D.𝔷 (θ ι) ^ 2 := by
  -- `vol : 𝔷 ϑ = ‖c ϑ‖ ^ D ∏ⱼ λⱼ ϑ`
  choose c const _ vol using D.volume_iota_eq_prod_liftVolume
  -- each of the `m` lifts has height `D k (log b B₀ - 𝖴)`; `m k B₀ = budget` and `m k 𝖴 = h_main`
  have lifts : HeightLe (D.rowDim * (D.logB * D.budget - D.mainHeight))
      (∏ j ∈ Icc 1 D.m, fun ι ↦ D.liftVolume 1 j / D.liftVolume (θ ι) j) := (HeightLe.prod
    fun j h ↦ by exact heightLe_liftVolume_ratio o ⟨j, mem_Icc.1 h⟩).mono
    (by simp [mainHeight]; field_simp [(HasLogBound.pos D).ne']; rfl) fun _ ↦ le_rfl
  exact ((lifts.pow 2).mul ((const θ o).pow D.rowDim)).mono
    (by apply le_of_eq; push_cast; ring) fun ι ↦
    (congrArg (‖ι.2 ·‖) (by simp [vol, mul_pow, div_pow, ← pow_mul]; ring)).le
end
