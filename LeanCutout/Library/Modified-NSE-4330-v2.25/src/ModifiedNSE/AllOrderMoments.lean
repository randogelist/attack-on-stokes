import ModifiedNSE.MonsterTheorem

/-! Uniform propagation of all polynomial Fourier moments at the single
viscosity assigned to the initial field. -/

set_option autoImplicit false

namespace ModifiedNSE.AllOrderMoments
noncomputable section
open scoped BigOperators

variable {d : ℕ}

private def length (k : Mode d) : ℝ := ∑ j : Fin d, |(k j : ℝ)|

private theorem length_nonneg (k : Mode d) : 0 ≤ length k :=
  Finset.sum_nonneg fun j _ => abs_nonneg _

private theorem length_add_le (p q : Mode d) : length (p + q) ≤ length p + length q := by
  unfold length
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  simpa only [Pi.add_apply, Int.cast_add] using abs_add_le (p j : ℝ) (q j : ℝ)

private def scaled (m : ℕ) (s : ℝ) (k : Mode d) : ℝ := (1 + s * length k) ^ m

private theorem scaled_nonneg (m : ℕ) {s : ℝ} (hs : 0 ≤ s) (k : Mode d) :
    0 ≤ scaled m s k :=
  pow_nonneg (add_nonneg zero_le_one (mul_nonneg hs (length_nonneg k))) m

private theorem scaled_mul (m : ℕ) {s : ℝ} (hs : 0 ≤ s) (p q : Mode d) :
    scaled m s (p + q) ≤ scaled m s p * scaled m s q := by
  unfold scaled
  rw [← mul_pow]
  apply pow_le_pow_left₀ (add_nonneg zero_le_one (mul_nonneg hs (length_nonneg _)))
  have ht := mul_le_mul_of_nonneg_left (length_add_le p q) hs
  have hpq := mul_nonneg (mul_nonneg hs (length_nonneg p)) (mul_nonneg hs (length_nonneg q))
  nlinarith only [ht, hpq]

private theorem scaled_pow_le {s x : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hx : 0 ≤ x)
    (m : ℕ) : (1 + s * x) ^ m ≤ 1 + s * ((1 + x) ^ m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : 0 ≤ (1 + x) ^ m - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
    have hsm : 1 + s * ((1 + x) ^ m - 1) ≤ (1 + x) ^ m := by
      linarith only [mul_le_mul_of_nonneg_right hs1 hm]
    simp only [pow_succ]
    calc
      _ ≤ (1 + s * ((1 + x) ^ m - 1)) * (1 + s * x) :=
        mul_le_mul_of_nonneg_right ih (add_nonneg zero_le_one (mul_nonneg hs hx))
      _ = 1 + s * ((1 + x) ^ m - 1) + (s * x) * (1 + s * ((1 + x) ^ m - 1)) := by ring
      _ ≤ 1 + s * ((1 + x) ^ m - 1) + (s * x) * (1 + x) ^ m :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hsm (mul_nonneg hs hx))
      _ = _ := by ring

private theorem scaled_upper (m : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (k : Mode d) :
    scaled m s k ≤ LatticeMoments.wienerWeight d k + s * LatticeMoments.wienerWeight m k := by
  have h₁ : 1 ≤ (1 + length k) ^ d := one_le_pow₀ (by linarith [length_nonneg k])
  change (1 + s * length k) ^ m ≤ (1 + length k) ^ d + s * (1 + length k) ^ m
  linarith only [scaled_pow_le hs hs1 (length_nonneg k) m, h₁, hs]

private theorem scaled_lower (m : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (k : Mode d) :
    s ^ m * LatticeMoments.wienerWeight m k ≤ scaled m s k := by
  change s ^ m * (1 + length k) ^ m ≤ (1 + s * length k) ^ m
  rw [← mul_pow]
  apply pow_le_pow_left₀ (mul_nonneg hs (by linarith [length_nonneg k]))
  linarith only [hs1]

/-- Absolute initial Fourier moment of an arbitrary integer order. -/
def initialMoment (m : ℕ) (a : Physical.Field d) : ℝ :=
  ∑ i : Fin d, ∑' k : Mode d, LatticeMoments.wienerWeight m k * ‖Physical.coeff a k i‖

theorem initialMoment_nonneg (a : Physical.Field d) (m : ℕ) : 0 ≤ initialMoment m a :=
  Finset.sum_nonneg (fun i _ => tsum_nonneg (fun k =>
    mul_nonneg (LatticeMoments.weight_nonneg m k) (norm_nonneg _)))

private theorem initial_cutoff_le (a : Physical.Field d) (ha : Periodic.Admissible a)
    (m N : ℕ) :
    Wiener.X N (LatticeMoments.wienerWeight m) (Physical.coeff a) ≤ initialMoment m a := by
  unfold Wiener.X Wiener.mass initialMoment
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun i _ =>
    (LatticeMoments.physical_moment_summable a ha m i).sum_le_tsum _ (fun k _ =>
      mul_nonneg (LatticeMoments.weight_nonneg m k) (norm_nonneg _)))

/-- The viscosity is fixed before the moment order is chosen. Each order has
its own finite bound, uniform over all cutoffs, forward times and towers. -/
theorem all_orders (a : Physical.Field d) (ha : Periodic.Admissible a) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (g : PeriodicGalerkinTower (Monster.viscosity a) (Physical.coeff a))
        (N : ℕ) (t : ℝ), 0 ≤ t →
        Wiener.X N (LatticeMoments.wienerWeight m) (g.coeff N t) ≤ B := by
  let M := initialMoment m a
  let D := Wiener.C d
  have hD : 0 ≤ D := (Wiener.C_pos d).le
  have hM : 0 ≤ M := initialMoment_nonneg a m
  have hden : 0 < 1 + D * M := by linarith [mul_nonneg hD hM]
  let s : ℝ := 1 / (1 + D * M)
  have hs : 0 < s := one_div_pos.mpr hden
  have hs1 : s ≤ 1 := (div_le_one hden).mpr (by linarith [mul_nonneg hD hM])
  let A := ViscosityUnion.initialMoment a + s * M
  have hA : 0 ≤ A := add_nonneg (ViscosityUnion.initialMoment_nonneg a) (mul_nonneg hs.le hM)
  have hsmall : Wiener.C d * A ≤ Monster.viscosity a := by
    change D * (ViscosityUnion.initialMoment a + (1 / (1 + D * M)) * M) ≤
      D * ViscosityUnion.initialMoment a + 1
    calc
      _ = D * ViscosityUnion.initialMoment a + (D * M) / (1 + D * M) := by ring
      _ ≤ _ := add_le_add le_rfl ((div_le_one hden).mpr (by linarith))
  have hinit (N : ℕ) : Wiener.X N (scaled m s) (Physical.coeff a) ≤ A := by
    calc
      _ ≤ ∑ k ∈ unitModes d N, (LatticeMoments.wienerWeight d k +
          s * LatticeMoments.wienerWeight m k) * Wiener.mass (Physical.coeff a) k :=
        Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right
          (scaled_upper m hs.le hs1 k) (Wiener.mass_nonneg _ k))
      _ = Wiener.X N (LatticeMoments.wienerWeight d) (Physical.coeff a) +
          s * Wiener.X N (LatticeMoments.wienerWeight m) (Physical.coeff a) := by
        simp only [Wiener.X, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      _ ≤ A := add_le_add (ViscosityUnion.initial_X_le a ha N)
        (mul_le_mul_of_nonneg_left (initial_cutoff_le a ha m N) hs.le)
  refine ⟨A / s ^ m, div_nonneg hA (pow_nonneg hs.le m), ?_⟩
  intro g N t ht
  apply (le_div_iff₀ (pow_pos hs m)).mpr
  rw [mul_comm]
  calc
    _ = ∑ k ∈ unitModes d N, (s ^ m * LatticeMoments.wienerWeight m k) *
          Wiener.mass (g.coeff N t) k := by simp only [Wiener.X, Finset.mul_sum, mul_assoc]
    _ ≤ Wiener.X N (scaled m s) (g.coeff N t) :=
      Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right
        (scaled_lower m hs.le hs1 k) (Wiener.mass_nonneg _ k))
    _ ≤ A := Wiener.uniform_X g (scaled m s) (scaled_nonneg m hs.le) (scaled_mul m hs.le)
      (Monster.viscosity_pos a).le hsmall hinit N ht

/-- Every admissible datum has a single global Galerkin tower whose
coefficients satisfy all integer-order bounds at the explicit viscosity. -/
theorem exists_tower (a : Physical.Field d) (ha : Periodic.Admissible a) :
    ∃ g : PeriodicGalerkinTower (Monster.viscosity a) (Physical.coeff a),
      ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ (N : ℕ) (t : ℝ), 0 ≤ t →
        Wiener.X N (LatticeMoments.wienerWeight m) (g.coeff N t) ≤ B := by
  obtain ⟨g⟩ := periodicGalerkinTower_nonempty (Monster.viscosity_pos a).le (Physical.coeff a)
    (ViscosityUnion.physical_reality a) (DimensionInitial.physical_coeff_solenoidal a ha)
  refine ⟨g, fun m => ?_⟩
  obtain ⟨B, hB, hbound⟩ := all_orders a ha m
  exact ⟨B, hB, hbound g⟩

/-- Data with a single Galerkin evolution satisfying every polynomial moment
bound uniformly in cutoff and forward time. -/
def fourierClass (d : ℕ) (ν : ℝ) : Set (Physical.Field d) :=
  {a | Periodic.Admissible a ∧ ∃ g : PeriodicGalerkinTower ν (Physical.coeff a),
    ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ (N : ℕ) (t : ℝ), 0 ≤ t →
      Wiener.X N (LatticeMoments.wienerWeight m) (g.coeff N t) ≤ B}

/-- All smooth solenoidal mean-zero periodic fields are covered at every
order, with a viscosity and a tower chosen before the order. -/
theorem iUnion_fourierClass_eq_smoothData (d : ℕ) :
    (⋃ v : {ν : ℝ // 0 < ν}, fourierClass d v.val) = ViscosityUnion.smoothData d := by
  apply Set.Subset.antisymm
  · apply Set.iUnion_subset
    intro v a ha
    exact ha.1
  · intro a ha
    exact Set.mem_iUnion.mpr ⟨⟨Monster.viscosity a, Monster.viscosity_pos a⟩,
      ha, exists_tower a ha⟩

end
end ModifiedNSE.AllOrderMoments
