import MasterPackage.FixedHeightPoissonEdges_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.FinitePoissonResidualEdges

open AtomicHerglotzEncoding FixedHeightPoissonEdges

/-!
SOURCE ONLY — UNCOMPILED.

At budget K use the (K+1)-by-(K+1) finite Poisson matrix. In contrast
to a prefix of infinite probes, every matrix entry uses only finitely
many masses. The missing mass coordinates are controlled by their
common dyadic envelope. No convergence rate is assumed.

For E_K the maximum finite residual and S the supremum of all mass
errors, the exact a posteriori estimate is

    S <= max(weight(K+1), (4/3) E_K),
    E_K <= (5/4) S.

Thus any cofinal diagonal budget, including K(r)=r, detects the
original pointwise convergence by ONE finite real scalar per cutoff.
-/

theorem massWeight_antitone : Antitone massWeight := by
  intro m n hmn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hw : massWeight (m + k) = massWeight m * massWeight k := by
    simp [massWeight, pow_add]
  rw [hw]
  calc
    _ ≤ massWeight m * 1 :=
      mul_le_mul_of_nonneg_left (massWeight_le_one k) (massWeight_pos m).le
    _ = _ := mul_one _

theorem massWeight_tendsto_zero : Tendsto massWeight atTop (𝓝 0) := by
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

def residualAt (a b : ℕ → ℝ) (K m : ℕ) : ℝ :=
  |finiteProbe a m (K + 1) - finiteProbe b m (K + 1)|

def finiteResidual (a b : ℕ → ℝ) (K : ℕ) : ℝ :=
  (Finset.range (K + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K)⟩
    (residualAt a b K)

theorem residualAt_le_finiteResidual (a b : ℕ → ℝ) (K m : ℕ)
    (hm : m < K + 1) :
    residualAt a b K m ≤ finiteResidual a b K := by
  unfold finiteResidual
  exact Finset.le_sup' _ (Finset.mem_range.mpr hm)

theorem finiteResidual_nonneg (a b : ℕ → ℝ) (K : ℕ) :
    0 ≤ finiteResidual a b K :=
  (abs_nonneg _).trans (residualAt_le_finiteResidual a b K 0 (by omega))

theorem finiteResidual_le_of_forall (a b : ℕ → ℝ) (K : ℕ) (C : ℝ)
    (h : ∀ m : ℕ, m < K + 1 → residualAt a b K m ≤ C) :
    finiteResidual a b K ≤ C := by
  unfold finiteResidual
  exact Finset.sup'_le _ _ (fun m hm => h m (Finset.mem_range.mp hm))

/-- The diagonal of the finite matrix gives a lower estimate on a
mass coordinate, with the same off-diagonal constant as before. -/
theorem finite_massError_le_residual_add_quarter_sup
    (a b : ℕ → ℝ) (ha : MassBound a) (hb : MassBound b)
    (K m : ℕ) (hm : m < K + 1) :
    |a m - b m| ≤ finiteResidual a b K + massErrorSup a b / 4 := by
  have he := FINITE_FIXED_PROBE_ERROR a b (massErrorSup a b)
    (massError_le_sup a b ha hb) m (K + 1) hm
  let p := finiteProbe a m (K + 1) - finiteProbe b m (K + 1)
  let d := a m - b m
  change |p - d| ≤ massErrorSup a b / 4 at he
  have hp : |p| ≤ finiteResidual a b K :=
    residualAt_le_finiteResidual a b K m hm
  change |d| ≤ _
  have hid : d = p + -(p-d) := by ring
  calc
    |d| = |p + -(p-d)| := congrArg abs hid
    _ ≤ |p| + |-(p-d)| := abs_add_le _ _
    _ ≤ _ := by rw [abs_neg]; linarith

/-- A posteriori control of the ENTIRE infinite mass tower using just
the finite square matrix. Its missing rows are bounded by the envelope. -/
theorem FINITE_RESIDUAL_INVERSE_BOUND
    (a b : ℕ → ℝ) (ha : MassBound a) (hb : MassBound b) (K : ℕ) :
    massErrorSup a b ≤
      max (massWeight (K + 1)) ((4 / 3 : ℝ) * finiteResidual a b K) := by
  have h := massErrorSup_le_of_forall a b
    (max (massWeight (K + 1))
      (finiteResidual a b K + massErrorSup a b / 4)) (by
        intro m
        by_cases hm : m < K + 1
        · exact (finite_massError_le_residual_add_quarter_sup a b ha hb K m hm).trans
            (le_max_right _ _)
        · exact (massError_le_weight a b ha hb m).trans
            ((massWeight_antitone (le_of_not_gt hm)).trans (le_max_left _ _)))
  rcases le_max_iff.mp h with htail | hhead
  · exact htail.trans (le_max_left _ _)
  · have hh : massErrorSup a b ≤ (4 / 3 : ℝ) * finiteResidual a b K := by
      linarith
    exact hh.trans (le_max_right _ _)

/-- No loss growing with K in the forward bound. -/
theorem FINITE_RESIDUAL_FORWARD_BOUND
    (a b : ℕ → ℝ) (ha : MassBound a) (hb : MassBound b) (K : ℕ) :
    finiteResidual a b K ≤ (5 / 4 : ℝ) * massErrorSup a b := by
  apply finiteResidual_le_of_forall
  intro m hm
  have he := FINITE_FIXED_PROBE_ERROR a b (massErrorSup a b)
    (massError_le_sup a b ha hb) m (K + 1) hm
  let p := finiteProbe a m (K + 1) - finiteProbe b m (K + 1)
  let d := a m - b m
  change |p - d| ≤ massErrorSup a b / 4 at he
  have hd : |d| ≤ massErrorSup a b := massError_le_sup a b ha hb m
  change |p| ≤ _
  have hid : p = d + (p-d) := by ring
  calc
    |p| = |d + (p-d)| := congrArg abs hid
    _ ≤ |d| + |p-d| := abs_add_le _ _
    _ ≤ _ := by linarith

theorem INFINITE_MASS_CONVERGENCE_IFF_FINITE_DIAGONAL_RESIDUAL
    (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ)
    (ha : ∀ r, MassBound (a r)) (hb : MassBound b)
    (K : ℕ → ℕ) (hK : Tendsto K atTop atTop) :
    Tendsto (fun r => massErrorSup (a r) b) atTop (𝓝 0) ↔
      Tendsto (fun r => finiteResidual (a r) b (K r)) atTop (𝓝 0) := by
  constructor
  · intro h
    have hu : Tendsto (fun r => (5 / 4 : ℝ) * massErrorSup (a r) b)
        atTop (𝓝 0) := by
      simpa using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (5 / 4 : ℝ))
          atTop (𝓝 (5 / 4 : ℝ))).mul h
    exact squeeze_zero (fun r => finiteResidual_nonneg (a r) b (K r))
      (fun r => FINITE_RESIDUAL_FORWARD_BOUND (a r) b (ha r) hb (K r)) hu
  · intro h
    have hw : Tendsto (fun r => massWeight (K r)) atTop (𝓝 0) :=
      massWeight_tendsto_zero.comp hK
    have ht : Tendsto (fun r => massWeight (K r + 1)) atTop (𝓝 0) :=
      squeeze_zero (fun r => (massWeight_pos _).le)
        (fun r => massWeight_antitone (Nat.le_succ (K r))) hw
    have he : Tendsto (fun r => (4 / 3 : ℝ) * finiteResidual (a r) b (K r))
        atTop (𝓝 0) := by
      simpa using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (4 / 3 : ℝ))
          atTop (𝓝 (4 / 3 : ℝ))).mul h
    have hsum : Tendsto (fun r => massWeight (K r + 1) +
        (4 / 3 : ℝ) * finiteResidual (a r) b (K r)) atTop (𝓝 0) := by
      simpa using ht.add he
    refine squeeze_zero (fun r => massErrorSup_nonneg (a r) b (ha r) hb) ?_ hsum
    intro r
    have hbound := FINITE_RESIDUAL_INVERSE_BOUND (a r) b (ha r) hb (K r)
    refine hbound.trans (max_le ?_ ?_)
    · have h0 := finiteResidual_nonneg (a r) b (K r)
      linarith
    · have h0 := (massWeight_pos (K r + 1)).le
      linarith

theorem MASS_COORDINATES_IFF_UNIFORM_MASS_CONVERGENCE
    (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ)
    (ha : ∀ r, MassBound (a r)) (hb : MassBound b) :
    (∀ m, Tendsto (fun r => a r m) atTop (𝓝 (b m))) ↔
      Tendsto (fun r => massErrorSup (a r) b) atTop (𝓝 0) := by
  constructor
  · intro h
    exact FIXED_PROBES_TO_UNIFORM_MASS_CONVERGENCE a b ha hb
      (MASS_COORDINATES_TO_FIXED_PROBES a b ha hb h)
  · intro h m
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h) ε hε
    refine ⟨N, ?_⟩
    intro r hr
    have hsmall : massErrorSup (a r) b < ε := by
      simpa [Real.dist_eq, abs_of_nonneg (massErrorSup_nonneg (a r) b (ha r) hb)]
        using hN r hr
    simpa [Real.dist_eq] using
      (massError_le_sup (a r) b (ha r) hb m).trans_lt hsmall

theorem REAL_COORDINATES_IFF_FINITE_DIAGONAL_RESIDUAL
    (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ)
    (K : ℕ → ℕ) (hK : Tendsto K atTop atTop) :
    (∀ m, Tendsto (fun r => a r m) atTop (𝓝 (b m))) ↔
      Tendsto (fun r => finiteResidual (encodedMass (a r))
        (encodedMass b) (K r)) atTop (𝓝 0) := by
  have hcoord :
      (∀ m, Tendsto (fun r => a r m) atTop (𝓝 (b m))) ↔
      (∀ m, Tendsto (fun r => encodedMass (a r) m) atTop
        (𝓝 (encodedMass b m))) := by
    constructor
    · intro h m
      exact (ENCODED_MASS_CONVERGENCE_IFF a b m).mpr (h m)
    · intro h m
      exact (ENCODED_MASS_CONVERGENCE_IFF a b m).mp (h m)
  exact hcoord.trans
    ((MASS_COORDINATES_IFF_UNIFORM_MASS_CONVERGENCE
      (fun r => encodedMass (a r)) (encodedMass b)
      (fun r => encodedMass_bound _) (encodedMass_bound _)).trans
      (INFINITE_MASS_CONVERGENCE_IFF_FINITE_DIAGONAL_RESIDUAL
        (fun r => encodedMass (a r)) (encodedMass b)
        (fun r => encodedMass_bound _) (encodedMass_bound _) K hK))

/-! Coordinate-local raw decoding. No globally Lipschitz inverse of
the logistic map is asserted. -/

theorem logistic_strictMono : StrictMono logistic := by
  intro x y hxy
  unfold logistic
  have he : Real.exp x < Real.exp y := Real.exp_lt_exp.mpr hxy
  apply (div_lt_div_iff₀ (by positivity : 0 < 1 + Real.exp x)
    (by positivity : 0 < 1 + Real.exp y)).mpr
  nlinarith only [he]

def scalarMass (m : ℕ) (x : ℝ) : ℝ := massWeight m * logistic x

theorem scalarMass_strictMono (m : ℕ) : StrictMono (scalarMass m) := by
  intro x y hxy
  exact mul_lt_mul_of_pos_left (logistic_strictMono hxy) (massWeight_pos m)

def decodingGap (m : ℕ) (b δ : ℝ) : ℝ :=
  min (scalarMass m b - scalarMass m (b - δ))
      (scalarMass m (b + δ) - scalarMass m b)

theorem decodingGap_pos (m : ℕ) (b δ : ℝ) (hδ : 0 < δ) :
    0 < decodingGap m b δ := by
  unfold decodingGap
  exact lt_min
    (sub_pos.mpr (scalarMass_strictMono m (by linarith)))
    (sub_pos.mpr (scalarMass_strictMono m (by linarith)))

theorem RAW_ERROR_LT_OF_MASS_GAP
    (m : ℕ) (x b δ : ℝ)
    (h : |scalarMass m x - scalarMass m b| < decodingGap m b δ) :
    |x - b| < δ := by
  have hl : b - δ < x := by
    by_contra hn
    have hle := (scalarMass_strictMono m).monotone (le_of_not_gt hn)
    have hgap := min_le_left
      (scalarMass m b - scalarMass m (b - δ))
      (scalarMass m (b + δ) - scalarMass m b)
    change |scalarMass m x - scalarMass m b| < _ at h
    have he := neg_le_abs (scalarMass m x - scalarMass m b)
    unfold decodingGap at h
    linarith
  have hu : x < b + δ := by
    by_contra hn
    have hle := (scalarMass_strictMono m).monotone (le_of_not_gt hn)
    have hgap := min_le_right
      (scalarMass m b - scalarMass m (b - δ))
      (scalarMass m (b + δ) - scalarMass m b)
    have he := le_abs_self (scalarMass m x - scalarMass m b)
    unfold decodingGap at h
    linarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

def finiteErrorBudget (a b : ℕ → ℝ) (K : ℕ) : ℝ :=
  max (massWeight (K + 1)) ((4 / 3 : ℝ) * finiteResidual a b K)

theorem FINITE_RESIDUAL_TO_RAW_ERROR
    (a b : ℕ → ℝ) (K m : ℕ) (δ : ℝ)
    (h : finiteErrorBudget (encodedMass a) (encodedMass b) K <
      decodingGap m (b m) δ) :
    |a m - b m| < δ := by
  have he := massError_le_sup (encodedMass a) (encodedMass b)
    (encodedMass_bound a) (encodedMass_bound b) m
  have hB := FINITE_RESIDUAL_INVERSE_BOUND (encodedMass a) (encodedMass b)
    (encodedMass_bound a) (encodedMass_bound b) K
  apply RAW_ERROR_LT_OF_MASS_GAP m (a m) (b m) δ
  exact he.trans_lt (hB.trans_lt h)

end MasterPackage.FinitePoissonResidualEdges
