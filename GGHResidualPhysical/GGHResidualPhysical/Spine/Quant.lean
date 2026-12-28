import GGHResidualCH.main

/-!
# BX17–BX18. Extended actions and amplified energy tests

Use the r4 lift relation at the actual closed horizon. Missing lifts cost
infinity throughout. The tests allow arbitrary initial data and impose no
symmetry on the lifted trajectory. The family index j denotes j+1.
-/
noncomputable section
namespace GGHResidualPhysical.Quant
open GGHResidualCH GGHResidualCH.Window Set Filter MeasureTheory
open scoped ENNReal Topology
set_option autoImplicit false

variable {S Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
variable (P : Model S (ℝ → Z) budget)

/-- Extend a functional on full lifts by infinity at a missing lift.
The physical functionals below are nonnegative on their domain. -/
def value (a : S) (n : ℕ) (i : Option (ℝ → Z)) (f : P.Path → ℝ) : ℝ≥0∞ := by
  classical
  exact if h : ∃ v, P.lift a n (horizon n) i v then ENNReal.ofReal (f h.choose) else ∞

theorem value_eq {a : S} {n : ℕ} {i : Option (ℝ → Z)} {v : P.Path}
    (hv : P.lift a n (horizon n) i v) (f : P.Path → ℝ) :
    value P a n i f = ENNReal.ofReal (f v) := by
  have h : ∃ w, P.lift a n (horizon n) i w := ⟨v, hv⟩
  rw [value, dif_pos h, P.unique a n _ i v h.choose hv h.choose_spec]

theorem value_missing {a : S} {n : ℕ} {i : Option (ℝ → Z)}
    (h : ¬ ∃ v, P.lift a n (horizon n) i v) (f : P.Path → ℝ) :
    value P a n i f = ∞ := by
  rw [value, dif_neg h]

def J (a : S) (n : ℕ) (r : ℝ → Z) : ℝ≥0∞ := value P a n (some r) P.action
def A (a : S) (n : ℕ) : ℝ≥0∞ := value P a n none P.action

theorem A_top (a : S) (n : ℕ) : A P a n = ∞ ↔ ¬ Survives P a n := by
  constructor
  · rintro he ⟨v, hv⟩
    rw [A, value_eq P hv] at he
    exact ENNReal.ofReal_ne_top he
  · intro h
    exact value_missing P (a := a) (n := n) (i := none) h P.action

theorem J_gt {a : S} {n : ℕ} {r : ℝ → Z} {M : ℝ} (hM : 0 ≤ M) :
    ENNReal.ofReal M < J P a n r ↔ Above P a n r M := by
  constructor
  · intro h v hv
    rw [J, value_eq P hv] at h
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hM).mp h
  · intro h
    by_cases hw : ∃ w, P.lift a n (horizon n) (some r) w
    · obtain ⟨v, hv⟩ := hw
      rw [J, value_eq P hv]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hM).mpr (h v hv)
    · rw [J, value_missing P hw]
      exact ENNReal.ofReal_lt_top

/-- (24) for every filter of histories whose unit budgets tend to zero.
Both cases refer to the same unforced action. -/
theorem bx17_limit {ι : Type*} {l : Filter ι} {r : ι → ℝ → Z}
    (hr : Tendsto (fun j => budget (r j)) l (𝓝 0)) (a : S) (n : ℕ) :
    Tendsto (fun j => J P a n (r j)) l (𝓝 (A P a n)) := by
  by_cases hs : Survives P a n
  · obtain ⟨v, hv⟩ := hs
    rw [A, value_eq P hv]
    rw [tendsto_def]
    intro U hU
    have hu : ENNReal.ofReal ⁻¹' U ∈ 𝓝 (P.action v) :=
      (ENNReal.continuous_ofReal.tendsto (P.action v)) hU
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hu
    obtain ⟨δ, hδ, he⟩ := bx15_finite P (horizon_pos n) le_rfl hv ε hε
    change ∀ᶠ j in l, J P a n (r j) ∈ U
    filter_upwards [hr.eventually (Iio_mem_nhds hδ)] with j hj
    obtain ⟨w, hw, hdist⟩ := he (r j) hj
    rw [J, value_eq P hw]
    exact hb (show P.action w ∈ Metric.ball (P.action v) ε by
      rwa [Metric.mem_ball, Real.dist_eq])
  · rw [(A_top P a n).mpr hs]
    apply ENNReal.tendsto_nhds_top
    intro k
    obtain ⟨δ, hδ, he⟩ := bx15_infinite P hs (k : ℝ)
    filter_upwards [hr.eventually (Iio_mem_nhds hδ)] with j hj
    simpa only [ENNReal.ofReal_natCast] using
      (J_gt P (Nat.cast_nonneg k)).mpr (he (r j) hj)

/-- Equations (25) and (26) with the actual extended value. -/
theorem bx17_obstruction {Γ : Set (ℝ → Z)} (hΓ : Accum budget Γ) (a : S) (n : ℕ) :
    (∀ M : ℝ, 0 < M → ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Γ, budget r < δ →
       ENNReal.ofReal M < J P a n r) ↔ A P a n = ∞ := by
  rw [A_top, ← divergence_iff P hΓ]
  refine forall_congr' fun M => imp_congr_right fun hM => exists_congr fun δ =>
    and_congr_right fun _ => forall_congr' fun r => imp_congr_right fun _ =>
    imp_congr_right fun _ => J_gt P hM.le

theorem bx17_regular {Γ : Set (ℝ → Z)} (hΓ : Accum budget Γ) :
    (Res P Γ)ᶜ = ⋂ n : ℕ, {a : S | A P a n < ∞} := by
  rw [bx16 P hΓ]
  ext a
  change (∀ n, Survives P a n) ↔ _
  simp only [mem_iInter, mem_ofPred_eq, lt_top_iff_ne_top, ne_eq, A_top, not_not]

section Chart
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {C : Chart S P.Path W Z} {G : GGHResidualCH.Graph W Z} {ν : ℝ}

/-- The real action is nonnegative for every legitimate physical lift,
including the unforced one. -/
theorem action_nonneg (H : Matches P C G ν) {a : S} {n : ℕ}
    {i : Option (ℝ → Z)} {v : P.Path} (hi : AllowedInput i)
    (hv : P.lift a n (horizon n) i v) : 0 ≤ P.action v := by
  rw [H.action a n (horizon n) i v (horizon_pos n) le_rfl hi hv, Chart.cost]
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg H.viscosity.le 3))
    (intervalIntegral.integral_nonneg (horizon_pos n).le (fun _ _ => by positivity))

/-- The budget and rescaled physical force norm give identical obstructions. -/
theorem bx17_dilated {Γ : Set (ℝ → Z)} (hc : ∀ r ∈ Γ, ContinuousOn r unitTimes)
    (a : S) (n : ℕ) :
    Diverges P Γ a n ↔
      ∀ M : ℝ, 0 < M → ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Γ,
        Real.sqrt (dilationMass (horizon n) r) < δ → Above P a n r M := by
  have hn : 1 ≤ horizon n := by
    unfold horizon
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have ht := horizon_pos n
  have hm (r : ℝ → Z) : 0 ≤ dilationMass (horizon n) r :=
    intervalIntegral.integral_nonneg ht.le (fun _ _ => sq_nonneg _)
  constructor
  · intro h M hM
    obtain ⟨δ, hδ, hu⟩ := h M hM
    refine ⟨Real.sqrt ((horizon n)⁻¹ * δ^2), Real.sqrt_pos.2 (by positivity), ?_⟩
    intro r hr he
    have hlt := (Real.sqrt_lt_sqrt_iff (hm r)).mp he
    have hb := (dilationMass_bounds hn (hc r hr)).1.trans_lt hlt
    have hs : budget r ^ 2 < δ^2 := lt_of_not_ge fun hge =>
      hb.not_ge (mul_le_mul_of_nonneg_left hge (inv_pos.mpr ht).le)
    exact hu r hr (by nlinarith only [hδ, hs, P.nonneg r])
  · intro h M hM
    obtain ⟨δ, hδ, hu⟩ := h M hM
    refine ⟨Real.sqrt (δ^2 / horizon n), Real.sqrt_pos.2 (by positivity), ?_⟩
    intro r hr he
    have hs : budget r ^ 2 < δ^2 / horizon n := (Real.lt_sqrt (P.nonneg r)).mp he
    have hb := (dilationMass_bounds hn (hc r hr)).2
    have hlt := (lt_div_iff₀ ht).mp hs
    rw [mul_comm] at hlt
    exact hu r hr ((Real.sqrt_lt (hm r) hδ.le).mpr (hb.trans_lt hlt))

end Chart

/-- Q at a full forced lift, infinity when absent. -/
def Q (c : ℝ) (a : S) (n : ℕ) (r : ℝ → Z) : ℝ≥0∞ :=
  value P a n (some r) (fun v => boundQ c (horizon n) (P.energy v) (P.mass n r))

theorem Q_eq {a : S} {n : ℕ} {r : ℝ → Z} {v : P.Path}
    (hv : P.lift a n (horizon n) (some r) v) (c : ℝ) :
    Q P c a n r = ENNReal.ofReal (boundQ c (horizon n) (P.energy v) (P.mass n r)) :=
  value_eq P hv _

theorem Q_missing {a : S} {n : ℕ} {r : ℝ → Z}
    (h : ¬ ∃ v, P.lift a n (horizon n) (some r) v) (c : ℝ) :
    Q P c a n r = ∞ := value_missing P h _

/-- The identity in (30), with no division by a possible zero mass. -/
theorem amplify (C t E m : ℝ) :
    C * m * boundQ (2*C) t E m = 2 * boundQ C t E m ^ 2 := by
  unfold boundQ
  rw [show 2*C*(t+E) = C*(t+E) + C*(t+E) by ring, Real.exp_add]
  ring

theorem failure_product {a : S} {n : ℕ} {r : ℝ → Z} {v : P.Path}
    (hs : ¬ Survives P a n) (hv : P.lift a n (horizon n) (some r) v) :
    2 ≤ P.C * P.mass n r * boundQ (2*P.C) (horizon n) (P.energy v) (P.mass n r) := by
  have h : 1 ≤ boundQ P.C (horizon n) (P.energy v) (P.mass n r) :=
    le_of_not_gt (fun hl => hs (reverse_Q P hv hl))
  rw [amplify]
  nlinarith only [h, sq_nonneg (boundQ P.C (horizon n) (P.energy v) (P.mass n r) - 1)]

theorem bx18_lower {a : S} {n : ℕ} {r : ℝ → Z}
    (hs : ¬ Survives P a n) (hm : 0 < P.mass n r) :
    ENNReal.ofReal (2 / (P.C * P.mass n r)) ≤ Q P (2*P.C) a n r := by
  by_cases hw : ∃ v, P.lift a n (horizon n) (some r) v
  · obtain ⟨v, hv⟩ := hw
    rw [Q_eq P hv]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ (mul_pos P.Cpos hm)).mpr
    rw [mul_comm]
    exact failure_product P hs hv
  · rw [Q_missing P hw]
    exact le_top

/-- On survival a single constant bounds the amplified Q by K times the
force mass for every sufficiently small input at this fixed cut. -/
theorem bx18_upper {a : S} {n : ℕ} (hs : Survives P a n) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ ∀ r : ℝ → Z, budget r < δ →
      Q P (2*P.C) a n r ≤ ENNReal.ofReal (K * P.mass n r) := by
  obtain ⟨v, hv⟩ := hs
  obtain ⟨δ, hδ, hu⟩ := small_Q P n (horizon n) (P.energy v) 1 zero_lt_one
  let E := 2 * P.energy v + 2 * horizon n
  let K := 2 * P.C * Real.exp (2 * P.C * (horizon n + E))
  have hc : 0 < 2 * P.C := mul_pos two_pos P.Cpos
  refine ⟨K, δ, mul_pos hc (Real.exp_pos _), hδ, ?_⟩
  intro r hr
  have hq := hu r hr
  obtain ⟨w, hw, he⟩ := bx14 P (horizon_pos n) le_rfl hv
    (show Switch r none (some r) from Or.inl ⟨rfl, rfl⟩) hq
  have hE : P.energy w ≤ E :=
    P.energy_bound a n (horizon n) r v w hv hw (he.trans_lt hq)
  rw [Q_eq P hw]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ 2 * P.C * P.mass n r * Real.exp (2 * P.C * (horizon n + E)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hE) hc.le))
        (mul_nonneg hc.le (P.mass_nonneg _ _))
    _ = K * P.mass n r := by unfold K; ring

variable {ι : Type*} {l : Filter ι} {r : ι → ℝ → Z}

theorem mass_limit (hr : Tendsto (fun j => budget (r j)) l (𝓝 0)) (n : ℕ) :
    Tendsto (fun j => P.mass n (r j)) l (𝓝 0) := by
  have hu : Tendsto (fun j => horizon n * budget (r j)^2) l (𝓝 0) := by
    simpa using (hr.pow 2).const_mul (horizon n)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun j => P.mass_nonneg _ _) (fun j => P.dilation _ _)

/-- First branch of (31) for any vanishing family. -/
theorem bx18_zero (hr : Tendsto (fun j => budget (r j)) l (𝓝 0))
    {a : S} {n : ℕ} (hs : Survives P a n) :
    Tendsto (fun j => Q P (2*P.C) a n (r j)) l (𝓝 0) := by
  obtain ⟨K, δ, _, hδ, hu⟩ := bx18_upper P hs
  have hk : Tendsto (fun j => ENNReal.ofReal (K * P.mass n (r j))) l (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((mass_limit P hr n).const_mul K)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hk
    (Eventually.of_forall fun j => show (0 : ℝ≥0∞) ≤ Q P (2*P.C) a n (r j) from zero_le) ?_
  filter_upwards [hr.eventually (Iio_mem_nhds hδ)] with j hj
  exact hu _ hj

/-- Second branch of (31). This also covers zero-mass inputs. -/
theorem bx18_infty (hr : Tendsto (fun j => budget (r j)) l (𝓝 0))
    {a : S} {n : ℕ} (hs : ¬ Survives P a n) :
    Tendsto (fun j => Q P (2*P.C) a n (r j)) l (𝓝 ∞) := by
  apply ENNReal.tendsto_nhds_top
  intro k
  have hk : Tendsto (fun j => P.C * P.mass n (r j) * (k : ℝ)) l (𝓝 0) := by
    simpa using ((mass_limit P hr n).const_mul P.C).mul_const (k : ℝ)
  filter_upwards [hk.eventually (Iio_mem_nhds (two_pos : (0 : ℝ) < 2))] with j hj
  by_cases hw : ∃ w, P.lift a n (horizon n) (some (r j)) w
  · obtain ⟨v, hv⟩ := hw
    have hlt : (k : ℝ) < boundQ (2*P.C) (horizon n) (P.energy v) (P.mass n (r j)) := by
      by_contra! h
      exact (not_le_of_gt hj) ((failure_product P hs hv).trans
        (mul_le_mul_of_nonneg_left h (mul_nonneg P.Cpos.le (P.mass_nonneg _ _))))
    rw [Q_eq P hv]
    simpa only [ENNReal.ofReal_natCast] using
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Nat.cast_nonneg k)).mpr hlt
  · rw [Q_missing P hw]
    exact ENNReal.natCast_lt_top k

/-- This extra sign follows from the physical energy integral. It is
needed for a single pass, whereas the limits above use only r4. -/
def EnergyNonneg (n : ℕ) (r : ℝ → Z) : Prop :=
  ∀ a v, P.lift a n (horizon n) (some r) v → 0 ≤ P.energy v

theorem pass_survives {a : S} {n : ℕ} {r : ℝ → Z} (hE : EnergyNonneg P n r)
    (hq : Q P (2*P.C) a n r < 1) : Survives P a n := by
  by_cases hw : ∃ w, P.lift a n (horizon n) (some r) w
  · obtain ⟨v, hv⟩ := hw
    rw [Q_eq P hv, ENNReal.ofReal_lt_one] at hq
    apply reverse_Q P hv
    refine lt_of_le_of_lt ?_ hq
    have hc : P.C ≤ 2 * P.C := by linarith only [P.Cpos]
    unfold boundQ
    exact mul_le_mul (mul_le_mul_of_nonneg_right hc (P.mass_nonneg n r))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc
        (add_nonneg (horizon_pos n).le (hE a v hv)))) (Real.exp_pos _).le
      (mul_nonneg (P.Cpos.le.trans hc) (P.mass_nonneg n r))
  · rw [Q_missing P hw] at hq
    exact (not_lt_of_ge le_top hq).elim

variable {g : ℕ → ℝ → Z}

theorem bx18_pass (hg : Tendsto (fun j => budget (g j)) atTop (𝓝 0))
    (a : S) (n : ℕ) (hE : ∀ j, EnergyNonneg P n (g j)) :
    Survives P a n ↔ ∃ j, Q P (2*P.C) a n (g j) < 1 := by
  constructor
  · intro hs
    exact ((bx18_zero P hg hs).eventually (Iio_mem_nhds zero_lt_one)).exists
  · rintro ⟨j, hj⟩
    exact pass_survives P (hE j) hj

/-- No monotonicity of the tests is required. The *tail unions* decrease. -/
theorem measure_of_tests [MeasurableSpace S] (μ : Measure S) [IsFiniteMeasure μ]
    (B : Set S) (E : ℕ → Set S) (hm : ∀ j, MeasurableSet (E j))
    (hsub : ∀ j, B ⊆ E j) (hout : ∀ a ∉ B, ∀ᶠ j in atTop, a ∉ E j) :
    MeasurableSet B ∧ Tendsto (fun j => μ (E j)) atTop (𝓝 (μ B)) ∧
      μ B = ⨅ j, μ (E j) := by
  let U : ℕ → Set S := fun j => ⋃ k ≥ j, E k
  have hU (j : ℕ) : MeasurableSet (U j) :=
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hm k
  have hu (j : ℕ) : E j ⊆ U j := by
    intro a ha
    exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨le_rfl, ha⟩⟩
  have hanti : Antitone U := by
    intro j k hjk a ha
    obtain ⟨m, hm'⟩ := mem_iUnion.mp ha
    obtain ⟨hkm, ham⟩ := mem_iUnion.mp hm'
    exact mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hjk.trans hkm, ham⟩⟩
  have heq : (⋂ j, U j) = B := by
    ext a
    constructor
    · intro ha
      by_contra hb
      obtain ⟨j, hj⟩ := eventually_atTop.1 (hout a hb)
      obtain ⟨m, ham⟩ := mem_iUnion.mp (mem_iInter.mp ha j)
      obtain ⟨hjm, hmem⟩ := mem_iUnion.mp ham
      exact hj m hjm hmem
    · exact fun ha => mem_iInter.mpr fun j => hu j (hsub j ha)
  have ht := tendsto_measure_iInter_atTop (μ := μ) (s := U)
    (fun j => (hU j).nullMeasurableSet) hanti ⟨0, measure_ne_top μ _⟩
  rw [heq] at ht
  have hl (j : ℕ) := measure_mono (μ := μ) (hsub j)
  have hlim : Tendsto (fun j => μ (E j)) atTop (𝓝 (μ B)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht hl
      (fun j => measure_mono (hu j))
  refine ⟨?_, hlim, (iInf_eq_of_forall_le_of_tendsto hl hlim).symm⟩
  rw [← heq]
  exact MeasurableSet.iInter hU

def failedTest (g : ℕ → ℝ → Z) (n j : ℕ) : Set S :=
  {a | 1 ≤ Q P (2*P.C) a n (g j)}

/-- Equation (32), valid for every finite measure with measurable tests. -/
theorem bx18_measure [MeasurableSpace S] (μ : Measure S) [IsFiniteMeasure μ]
    (hg : Tendsto (fun j => budget (g j)) atTop (𝓝 0)) (n : ℕ)
    (hE : ∀ j, EnergyNonneg P n (g j))
    (hm : ∀ j, MeasurableSet (failedTest P g n j)) :
    MeasurableSet {a | ¬ Survives P a n} ∧
    Tendsto (fun j => μ (failedTest P g n j)) atTop (𝓝 (μ {a | ¬ Survives P a n})) ∧
    μ {a | ¬ Survives P a n} = ⨅ j, μ (failedTest P g n j) := by
  apply measure_of_tests μ _ _ hm
  · intro j a ha
    exact le_of_not_gt fun hq => ha (pass_survives P (hE j) hq)
  · intro a ha
    have hs : Survives P a n := not_not.mp ha
    filter_upwards [(bx18_zero P hg hs).eventually (Iio_mem_nhds zero_lt_one)] with j hj
    exact not_le_of_gt hj

section Shear

/-- b is the eigenvalue including viscosity, ν(2π)² at the first mode.
Here z is the image in Z of the unit shear direction. -/
def shear (b : ℝ) (z : Z) (j : ℕ) (x : ℝ) : Z :=
  ((1 - 2*x + b*x*(1-x)) / horizon j) • z

def shearCoeff (b T : ℝ) : ℝ := 1 / (3*T) + T * b^2 / 30

theorem shearCoeff_pos (b : ℝ) {T : ℝ} (hT : 0 < T) : 0 < shearCoeff b T := by
  unfold shearCoeff
  positivity

theorem shear_cont (b : ℝ) (z : Z) (j : ℕ) : ContinuousOn (shear b z j) unitTimes := by
  unfold shear
  fun_prop

theorem shear_parts (b : ℝ) (z : Z) (j : ℕ) (x : ℝ) :
    evenPart (shear b z j) x = ((b / horizon j) * (x*(1-x))) • z ∧
    oddPart (shear b z j) x = ((1 / horizon j) * (1-2*x)) • z := by
  unfold evenPart oddPart shear
  rw [← add_smul, ← sub_smul, smul_smul, smul_smul]
  constructor <;> apply congrArg (fun c : ℝ => c • z) <;> ring

theorem shear_dilate (b : ℝ) (z : Z) (j : ℕ) (T t : ℝ) :
    dilate T (shear b z j) t =
      (((1 - 2*(t/T))/T + b*(t/T)*(1-t/T)) / horizon j) • z := by
  obtain ⟨he, ho⟩ := shear_parts b z j (t/T)
  rw [dilate, he, ho, smul_smul, ← add_smul]
  apply congrArg (fun c : ℝ => c • z)
  ring

private theorem w_square : (∫ x in (0:ℝ)..1, (x*(1-x))^2) = 1/30 := by
  have hi (k : ℕ) : IntervalIntegrable (fun x : ℝ => x^k) volume 0 1 :=
    (continuous_id.pow k).intervalIntegrable _ _
  have hp (x : ℝ) : (x*(1-x))^2 = x^2 - 2*x^3 + x^4 := by ring
  simp_rw [hp]
  rw [intervalIntegral.integral_add ((hi 2).sub ((hi 3).const_mul 2)) (hi 4),
    intervalIntegral.integral_sub (hi 2) ((hi 3).const_mul 2),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  norm_num [smul_eq_mul]

private theorem dw_square : (∫ x in (0:ℝ)..1, (1-2*x)^2) = 1/3 := by
  have hi : IntervalIntegrable (fun x : ℝ => x) volume 0 1 :=
    continuous_id.intervalIntegrable _ _
  have hj : IntervalIntegrable (fun x : ℝ => x^2) volume 0 1 :=
    (continuous_id.pow 2).intervalIntegrable _ _
  have hc : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  have hp (x : ℝ) : (1-2*x)^2 = 1 - 4*x + 4*x^2 := by ring
  simp_rw [hp]
  rw [intervalIntegral.integral_add (hc.sub (hi.const_mul 4)) (hj.const_mul 4),
    intervalIntegral.integral_sub hc (hi.const_mul 4),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, integral_id, integral_pow]
  norm_num [smul_eq_mul]

private theorem direction_square {z : Z} (hz : ‖z‖ = 1) (c : ℝ) (p : ℝ → ℝ) :
    budget (fun x => (c * p x) • z) ^ 2 = c^2 * ∫ x in (0:ℝ)..1, (p x)^2 := by
  unfold budget
  have hn : 0 ≤ ∫ x in (0:ℝ)..1, ‖(c * p x) • z‖ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)
  rw [Real.sq_sqrt hn]
  simp only [norm_smul, hz, mul_one, Real.norm_eq_abs, sq_abs, mul_pow]
  rw [intervalIntegral.integral_const_mul]

private theorem shear_squares (b : ℝ) {z : Z} (hz : ‖z‖ = 1) (j : ℕ) :
    budget (evenPart (shear b z j)) ^ 2 = (b / horizon j)^2 * (1/30) ∧
    budget (oddPart (shear b z j)) ^ 2 = (1 / horizon j)^2 * (1/3) := by
  have he : evenPart (shear b z j) = fun x => ((b / horizon j) * (x*(1-x))) • z :=
    funext fun x => (shear_parts b z j x).1
  have ho : oddPart (shear b z j) = fun x => ((1 / horizon j) * (1-2*x)) • z :=
    funext fun x => (shear_parts b z j x).2
  rw [he, ho, direction_square hz (b / horizon j) (fun x => x*(1-x)),
    direction_square hz (1 / horizon j) (fun x => 1-2*x), w_square, dw_square]
  exact ⟨rfl, rfl⟩

/-- (28), computed from both actual interval integrals. -/
theorem bx18_shear_mass (b : ℝ) {z : Z} (hz : ‖z‖ = 1) (j : ℕ) {T : ℝ} (hT : 0 < T) :
    dilationMass T (shear b z j) = shearCoeff b T / (horizon j)^2 := by
  obtain ⟨he, ho⟩ := shear_squares b hz j
  rw [bx13_mass hT (shear_cont b z j), he, ho, shearCoeff]
  ring

theorem shear_budget (b : ℝ) {z : Z} (hz : ‖z‖ = 1) (j : ℕ) :
    budget (shear b z j) = Real.sqrt (shearCoeff b 1) / horizon j := by
  have hj := horizon_pos j
  obtain ⟨he, ho⟩ := shear_squares b hz j
  have hs : budget (shear b z j)^2 = (Real.sqrt (shearCoeff b 1) / horizon j)^2 := by
    rw [budget_parts (shear_cont b z j), he, ho, div_pow (Real.sqrt _),
      Real.sq_sqrt (shearCoeff_pos b zero_lt_one).le, shearCoeff]
    ring
  have hb : 0 ≤ budget (shear b z j) := Real.sqrt_nonneg _
  have ht := congrArg Real.sqrt hs
  rwa [Real.sqrt_sq hb, Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) hj.le)] at ht

theorem shear_small (b : ℝ) {z : Z} (hz : ‖z‖ = 1) :
    Tendsto (fun j => budget (shear b z j)) atTop (𝓝 0) := by
  simp_rw [shear_budget b hz]
  simpa only [horizon, mul_one_div, mul_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Real.sqrt (shearCoeff b 1))

theorem shear_injective (b : ℝ) {z : Z} (hz : ‖z‖ = 1) :
    Function.Injective (shear b z) := by
  intro j k hjk
  have h := congrArg (fun r : ℝ → Z => ‖r 0‖) hjk
  have hp := horizon_pos j
  have hq := horizon_pos k
  simp only [shear, mul_zero, sub_zero, add_zero, norm_smul, Real.norm_eq_abs,
    hz, mul_one, abs_of_pos (one_div_pos.mpr hp), abs_of_pos (one_div_pos.mpr hq)] at h
  have he := (div_eq_div_iff hp.ne' hq.ne').mp h
  simp only [one_mul, horizon] at he
  have he' : (k : ℝ) = (j : ℝ) := add_right_cancel he
  exact_mod_cast he'.symm

theorem shear_family (b : ℝ) {z : Z} (hz : ‖z‖ = 1) :
    (range (shear b z)).Countable ∧
    (∀ r ∈ range (shear b z), ContinuousOn r unitTimes ∧ 0 < budget r) ∧
    Accum budget (range (shear b z)) := by
  refine ⟨countable_range _, ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩
    refine ⟨shear_cont _ _ _, ?_⟩
    rw [shear_budget b hz]
    exact div_pos (Real.sqrt_pos.mpr (shearCoeff_pos b zero_lt_one)) (horizon_pos _)
  · intro ε hε
    obtain ⟨j, hj⟩ := ((shear_small b hz).eventually (Iio_mem_nhds hε)).exists
    exact ⟨_, mem_range_self j, hj⟩

/-- (29) uses a single sequence independent of the datum and cut. -/
theorem bx18_shear_action (b : ℝ) {z : Z} (hz : ‖z‖ = 1) (a : S) (n : ℕ) :
    Tendsto (fun j => J P a n (shear b z j)) atTop (𝓝 (A P a n)) :=
  bx17_limit P (shear_small b hz) a n

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {C : Chart S P.Path W Z} {G : GGHResidualCH.Graph W Z} {ν : ℝ}

/-- The force is the graph momentum of the symmetric polynomial loop
whenever the spatial direction is an eigenvector with zero self-advection. -/
theorem shear_realized {smooth : (ℝ → W) → Prop} {h : W} {b : ℝ}
    (hs : SmoothProfile smooth h) (hl : G.L h = b • G.D h) (hb : G.B h h = 0)
    (j : ℕ) : G.realized smooth (shear b (G.D h) j) := by
  let f : ℂ → ℂ := fun _ => 1
  have hf : Seed f := by
    refine ⟨differentiable_const _, ?_, ?_⟩
    · intro he
      have hh := congrFun he 0
      exact (one_ne_zero : (1:ℂ) ≠ 0) hh
    · exact ⟨fun _ => rfl, fun _ => by simp [f]⟩
  let c : ℝ := 1 / horizon j
  have hc : 0 < c := one_div_pos.mpr (horizon_pos j)
  have he : shear b (G.D h) j = GGHResidualCH.force (G.D h) (G.L h) (G.B h h) c f := by
    funext x
    have hd : HasDerivAt (amp c f) (c * (1 - 2*x)) x := by
      have hi := hasDerivAt_id' x
      have hp := (hi.mul (hi.const_sub 1)).const_mul c
      have he : amp c f = fun y : ℝ => c * (y*(1-y)) := by
        funext y
        simp [amp, f]
      rw [he, show c * (1 - 2*x) = c * (1 * (1-x) + x * (-1)) by ring]
      exact hp
    rw [GGHResidualCH.force, hd.deriv, hl, hb, smul_zero, add_zero, smul_smul, ← add_smul]
    simp only [shear, amp, f, c, Complex.one_re, mul_one]
    apply congrArg (fun d : ℝ => d • G.D h)
    ring
  rw [he]
  exact graph_realized G smooth h c hf (hs c hc f hf)

/-- Exact lower rate in (30), even on the missing-lift branch. -/
theorem shear_lower (H : Matches P C G ν) (b : ℝ) {z : Z} (hz : ‖z‖ = 1)
    {a : S} {n : ℕ} (hs : ¬ Survives P a n) (j : ℕ) :
    ENNReal.ofReal (2 * (horizon j)^2 / (P.C * shearCoeff b (horizon n))) ≤
      Q P (2*P.C) a n (shear b z j) := by
  have he := (H.mass n (shear b z j) (shear_cont b z j)).trans
    (bx18_shear_mass b hz j (horizon_pos n))
  have hm : 0 < P.mass n (shear b z j) := by
    rw [he]
    exact div_pos (shearCoeff_pos b (horizon_pos n)) (sq_pos_of_pos (horizon_pos j))
  have hi := bx18_lower P hs hm
  rw [he, ← mul_div_assoc, div_div_eq_mul_div] at hi
  exact hi

theorem shear_upper (H : Matches P C G ν) (b : ℝ) {z : Z} (hz : ‖z‖ = 1)
    {a : S} {n : ℕ} (hs : Survives P a n) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j in atTop,
      Q P (2*P.C) a n (shear b z j) ≤ ENNReal.ofReal (B / (horizon j)^2) := by
  obtain ⟨K, δ, hK, hδ, hu⟩ := bx18_upper P hs
  refine ⟨K * shearCoeff b (horizon n), mul_pos hK (shearCoeff_pos b (horizon_pos n)), ?_⟩
  filter_upwards [(shear_small b hz).eventually (Iio_mem_nhds hδ)] with j hj
  have hi := hu (shear b z j) hj
  rwa [H.mass n (shear b z j) (shear_cont b z j), bx18_shear_mass b hz j (horizon_pos n),
    ← mul_div_assoc] at hi

end Shear
end GGHResidualPhysical.Quant
end
