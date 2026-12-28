import GGHResidualCH.Spine.Histories

/-!
BX13. The momentum on the stretched loop is determined by the two
reflected force readings. Time dilation leaves the spatial terms fixed.
-/
noncomputable section
namespace GGHResidualCH
open Set MeasureTheory
set_option autoImplicit false

section Linear
variable {Z W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def evenPart (r : ℝ → Z) (x : ℝ) : Z := (1/2 : ℝ) • (r x + r (1-x))

def oddPart (r : ℝ → Z) (x : ℝ) : Z := (1/2 : ℝ) • (r x - r (1-x))

private def mixParts (b : ℝ) (r : ℝ → Z) (x : ℝ) : Z :=
  evenPart r x + b • oddPart r x

def dilate (T : ℝ) (r : ℝ → Z) (t : ℝ) : Z :=
  evenPart r (t/T) + T⁻¹ • oddPart r (t/T)

private theorem reflect_mem {x : ℝ} (hx : x ∈ unitTimes) : 1-x ∈ unitTimes :=
  ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩

private theorem scale_mem {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T) :
    t/T ∈ unitTimes :=
  ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩

private theorem mix_reflect (b : ℝ) (r : ℝ → Z) (x : ℝ) :
    mixParts b r (1-x) = evenPart r x - b • oddPart r x := by
  simp only [mixParts, evenPart, oddPart, sub_sub_cancel]
  module

private theorem undilate_at {T : ℝ} (hT : T ≠ 0) (r : ℝ → Z) (x : ℝ) :
    (1/2 : ℝ) • (dilate T r (x*T) + dilate T r ((1-x)*T)) +
      T • ((1/2 : ℝ) • (dilate T r (x*T) - dilate T r ((1-x)*T))) = r x := by
  have hd (y : ℝ) : dilate T r (y*T) = mixParts T⁻¹ r y := by
    simp only [dilate, mul_div_cancel_right₀ _ hT, mixParts]
  rw [hd, hd, mix_reflect]
  change (1/2 : ℝ) • (evenPart r x + T⁻¹ • oddPart r x + (evenPart r x - T⁻¹ • oddPart r x)) +
    T • ((1/2 : ℝ) • (evenPart r x + T⁻¹ • oddPart r x - (evenPart r x - T⁻¹ • oddPart r x))) = r x
  calc
    _ = evenPart r x + T • (T⁻¹ • oddPart r x) := by module
    _ = r x := by
      rw [smul_smul, mul_inv_cancel₀ hT, one_smul]
      unfold evenPart oddPart
      module

theorem dilate_injective {T : ℝ} (hT : T ≠ 0) :
    Function.Injective (dilate (Z := Z) T) := by
  intro r s e
  funext x
  exact (undilate_at hT r x).symm.trans (by rw [e]; exact undilate_at hT s x)

theorem dilate_eqOn {T : ℝ} (hT : 0 < T) {r s : ℝ → Z} :
    EqOn (dilate T r) (dilate T s) (Icc 0 T) ↔ EqOn r s unitTimes := by
  have hmem {y : ℝ} (hy : y ∈ unitTimes) : y*T ∈ Icc 0 T :=
    ⟨mul_nonneg hy.1 hT.le, mul_le_of_le_one_left hT.le hy.2⟩
  constructor
  · intro h x hx
    refine (undilate_at hT.ne' r x).symm.trans ?_
    rw [h (hmem hx), h (hmem (reflect_mem hx))]
    exact undilate_at hT.ne' s x
  · intro h t ht
    have hu := scale_mem hT ht
    simp only [dilate, evenPart, oddPart, h hu, h (reflect_mem hu)]

theorem dilate_counts {T : ℝ} (hT : 0 < T) {Γ : Set (ℝ → Z)}
    (hc : PointCount unitTimes Γ) : PointCount (Icc 0 T) (dilate T '' Γ) := by
  intro t ht
  have hx := scale_mem hT ht
  let k : Z → Z → Z := fun a b => (1/2 : ℝ) • (a+b) + T⁻¹ • ((1/2 : ℝ) • (a-b))
  apply ((hc _ hx).image2 (hc _ (reflect_mem hx)) k).mono
  rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
  exact ⟨r (t/T), ⟨r, hr, rfl⟩, r (1-t/T), ⟨r, hr, rfl⟩, rfl⟩

/-- Symmetry of the path on the closed interval suffices, even at its endpoints. -/
theorem derivative_reflect {u : ℝ → W} (hu : AnalyticOnNhd ℝ u unitTimes)
    (hs : ∀ x ∈ unitTimes, u (1-x) = u x) {x : ℝ} (hx : x ∈ unitTimes) :
    deriv u (1-x) = -deriv u x := by
  have h₁ := (hu (1-x) (reflect_mem hx)).differentiableAt.hasDerivAt
  have h₂ : HasDerivAt (fun y : ℝ => u (1-y)) (-deriv u (1-x)) x := by
    simpa only [Function.comp_def, neg_smul, one_smul] using
      h₁.scomp x ((hasDerivAt_id' x).const_sub (1 : ℝ))
  have h₃ : HasDerivWithinAt u (-deriv u (1-x)) unitTimes x :=
    (h₂.hasDerivWithinAt (s := unitTimes)).congr_of_mem (fun y hy => (hs y hy).symm) hx
  have hun : UniqueDiffWithinAt ℝ unitTimes x := uniqueDiffOn_Icc_zero_one x hx
  have he := h₃.derivWithin hun
  rw [(hu x hx).differentiableAt.derivWithin hun] at he
  rw [he, neg_neg]

theorem momentum_parts (G : Graph W Z) {u : ℝ → W} (hu : AnalyticOnNhd ℝ u unitTimes)
    (hs : ∀ x ∈ unitTimes, u (1-x) = u x) {x : ℝ} (hx : x ∈ unitTimes) :
    evenPart (G.momentum u) x = G.L (u x) + G.B (u x) (u x) ∧
    oddPart (G.momentum u) x = G.D (deriv u x) := by
  simp only [evenPart, oddPart, Graph.momentum, hs x hx, derivative_reflect hu hs hx, map_neg]
  constructor <;> module

theorem dilate_momentum (G : Graph W Z) {T : ℝ} (hT : 0 < T) {u : ℝ → W}
    (hu : AnalyticOnNhd ℝ u unitTimes) (hs : ∀ x ∈ unitTimes, u (1-x) = u x) :
    EqOn (dilate T (G.momentum u)) (G.momentum (fun t => u (t/T))) (Icc 0 T) := by
  intro t ht
  have hx := scale_mem hT ht
  obtain ⟨he, ho⟩ := momentum_parts G hu hs hx
  have hd : HasDerivAt (fun y : ℝ => u (y/T)) (T⁻¹ • deriv u (t/T)) t := by
    simpa only [Function.comp_def, one_div] using
      (hu _ hx).differentiableAt.hasDerivAt.scomp t ((hasDerivAt_id' t).div_const T)
  rw [dilate, he, ho]
  change _ = G.D (deriv (fun y => u (y/T)) t) + G.L (u (t/T)) + G.B (u (t/T)) (u (t/T))
  rw [hd.deriv, map_smul]
  abel

end Linear

section Energy
variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

def dilationMass (T : ℝ) (r : ℝ → Z) : ℝ := ∫ t in (0:ℝ)..T, ‖dilate T r t‖^2

private theorem budget_square (r : ℝ → Z) :
    budget r ^ 2 = ∫ x in (0:ℝ)..1, ‖r x‖^2 := by
  unfold budget
  apply Real.sq_sqrt
  exact intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)

private theorem mix_energy (b : ℝ) {r : ℝ → Z} (hr : ContinuousOn r unitTimes) :
    budget (mixParts b r) ^ 2 = budget (evenPart r) ^ 2 + b^2 * budget (oddPart r) ^ 2 := by
  have hflip : ContinuousOn (fun x : ℝ => 1-x) unitTimes := by fun_prop
  have href : ContinuousOn (fun x => r (1-x)) unitTimes :=
    hr.comp' hflip (fun _ hx => reflect_mem hx)
  have he : ContinuousOn (evenPart r) unitTimes :=
    (continuousOn_const (c := (1/2 : ℝ))).smul (hr.add href)
  have ho : ContinuousOn (oddPart r) unitTimes :=
    (continuousOn_const (c := (1/2 : ℝ))).smul (hr.sub href)
  have hm : ContinuousOn (mixParts b r) unitTimes :=
    he.add ((continuousOn_const (c := b)).smul ho)
  let F : ℝ → ℝ := fun x => ‖mixParts b r x‖^2
  let E : ℝ → ℝ := fun x => ‖evenPart r x‖^2
  let O : ℝ → ℝ := fun x => ‖oddPart r x‖^2
  have hf : ContinuousOn F unitTimes := hm.norm.pow 2
  have hf' : ContinuousOn (fun x => F (1-x)) unitTimes :=
    hf.comp' hflip (fun _ hx => reflect_mem hx)
  have hi : IntervalIntegrable F volume 0 1 := hf.intervalIntegrable_of_Icc zero_le_one
  have hj : IntervalIntegrable (fun x => F (1-x)) volume 0 1 :=
    hf'.intervalIntegrable_of_Icc zero_le_one
  have hk : IntervalIntegrable E volume 0 1 := (he.norm.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hl : IntervalIntegrable O volume 0 1 := (ho.norm.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hpair : (∫ x in (0:ℝ)..1, F x + F (1-x)) =
      ∫ x in (0:ℝ)..1, 2 * (E x + b^2 * O x) := by
    apply intervalIntegral.integral_congr
    intro x _
    change ‖evenPart r x + b • oddPart r x‖^2 + ‖mixParts b r (1-x)‖^2 =
      2 * (‖evenPart r x‖^2 + b^2 * ‖oddPart r x‖^2)
    rw [mix_reflect b r x, parallelogram_law_with_norm ℝ, norm_smul,
      mul_pow, Real.norm_eq_abs, sq_abs]
  rw [intervalIntegral.integral_add hi hj, intervalIntegral.integral_comp_sub_left F 1,
      sub_self, sub_zero, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hk (hl.const_mul (b^2)), intervalIntegral.integral_const_mul] at hpair
  rw [budget_square, budget_square, budget_square]
  change (∫ x in (0:ℝ)..1, F x) = (∫ x in (0:ℝ)..1, E x) + b^2 * ∫ x in (0:ℝ)..1, O x
  linarith only [hpair]

/-- Equation (15) with the actual interval integral for every positive horizon. -/
theorem bx13_mass {T : ℝ} (hT : 0 < T) {r : ℝ → Z} (hr : ContinuousOn r unitTimes) :
    dilationMass T r = T * budget (evenPart r) ^ 2 + T⁻¹ * budget (oddPart r) ^ 2 := by
  have hg := intervalIntegral.integral_comp_div (a := 0) (b := T)
    (fun x => ‖mixParts T⁻¹ r x‖^2) hT.ne'
  rw [zero_div, div_self hT.ne', smul_eq_mul, ← budget_square, mix_energy _ hr] at hg
  change (∫ t in (0:ℝ)..T, ‖mixParts T⁻¹ r (t/T)‖^2) = _
  have hmul : T * (T⁻¹)^2 = T⁻¹ := by
    rw [pow_two, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]
  rw [hg, mul_add, ← mul_assoc T ((T⁻¹)^2), hmul]

theorem budget_parts {r : ℝ → Z} (hr : ContinuousOn r unitTimes) :
    budget r ^ 2 = budget (evenPart r) ^ 2 + budget (oddPart r) ^ 2 := by
  have h : mixParts 1 r = r := by
    funext x
    unfold mixParts evenPart oddPart
    module
  simpa only [h, one_pow, one_mul] using mix_energy 1 hr

theorem dilationMass_bounds {T : ℝ} (hT : 1 ≤ T) {r : ℝ → Z} (hr : ContinuousOn r unitTimes) :
    T⁻¹ * budget r ^ 2 ≤ dilationMass T r ∧ dilationMass T r ≤ T * budget r ^ 2 := by
  have hp : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hi : T⁻¹ ≤ T := le_trans (by rw [← one_div]; exact (div_le_one hp).mpr hT) hT
  rw [bx13_mass hp hr, budget_parts hr, mul_add, mul_add]
  exact ⟨add_le_add (mul_le_mul_of_nonneg_right hi (sq_nonneg _)) le_rfl,
    add_le_add le_rfl (mul_le_mul_of_nonneg_right hi (sq_nonneg _))⟩

theorem dilationMass_le {T : ℝ} (hT : 1 ≤ T) {r : ℝ → Z} (hr : ContinuousOn r unitTimes) :
    dilationMass T r ≤ T * budget r ^ 2 :=
  (dilationMass_bounds hT hr).2

/-- Uncountably many arbitrarily small nonzero histories stay so after dilation. -/
theorem dilate_tails {T : ℝ} (hT : 1 ≤ T) {Γ : Set (ℝ → Z)}
    (hc : ∀ r ∈ Γ, ContinuousOn r unitTimes) (hn : ∀ r ∈ Γ, 0 < budget r)
    (hu : ∀ δ : ℝ, 0 < δ → ¬ {r | r ∈ Γ ∧ budget r < δ}.Countable)
    (ε : ℝ) (hε : 0 < ε) :
    ¬ {v | v ∈ dilate T '' Γ ∧ (∫ x in (0:ℝ)..T, ‖v x‖^2) ∈ Ioo 0 ε}.Countable := by
  have hp : 0 < T := lt_of_lt_of_le zero_lt_one hT
  intro h
  apply hu (min 1 (ε/T)) (lt_min zero_lt_one (div_pos hε hp))
  apply (h.preimage (dilate_injective hp.ne')).mono
  intro r hr
  obtain ⟨hl, hh⟩ := dilationMass_bounds hT (hc _ hr.1)
  have hb := hn r hr.1
  have hs : budget r ^ 2 ≤ budget r := by
    rw [pow_two]
    exact mul_le_of_le_one_left hb.le (lt_min_iff.mp hr.2).1.le
  have hm : T * budget r ^ 2 < ε := by
    rw [mul_comm]
    exact (lt_div_iff₀ hp).mp (hs.trans_lt (lt_min_iff.mp hr.2).2)
  exact ⟨⟨r, hr.1, rfl⟩, (mul_pos (inv_pos.mpr hp) (sq_pos_of_pos hb)).trans_le hl,
    hh.trans_lt hm⟩

end Energy
end GGHResidualCH
end
