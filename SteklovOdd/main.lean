import Spine

/-! The exact goal and a conditional assembly of its two conclusions.
The geometric and spectral hypotheses remain explicit. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

def Target : Prop := OMA.S_disk_minimization_conjecture_odd_stecklov_neumann.Goal

def Admissible (α : ℝ) (Γ : Set ℝ) : Prop :=
  Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ MeasurableSet Γ ∧
    volume Γ = ENNReal.ofReal (2 * Real.pi * α)

/-- A common lower bound, a matching upper bound and equality rigidity suffice.
The two null-set differences are retained separately. -/
theorem target_of_estimates (L : ℕ → ℝ → ℝ)
    (hlower : ∀ k : ℕ, 3 ≤ k → Odd k → ∀ α : ℝ, 0 < α → α < 1 →
      ∀ Γ, Admissible α Γ → L k α ≤ steklovEig k Γ)
    (hupper : ∀ k : ℕ, 3 ≤ k → Odd k → ∀ α : ℝ, 0 < α → α < 1 →
      steklovEig k (symArcs α (k + 1)) ≤ L k α)
    (hrigid : ∀ k : ℕ, 3 ≤ k → Odd k → ∀ α : ℝ, 0 < α → α < 1 →
      ∀ Γ, Admissible α Γ → steklovEig k Γ = L k α →
        ∃ ϕ : ℝ, volume (Γ \ rotSet ϕ (symArcs α (k + 1))) = 0 ∧
          volume (rotSet ϕ (symArcs α (k + 1)) \ Γ) = 0) :
    Target := by
  intro k hk ho α hα hα' Γ hsub hmeas hvol
  have had : Admissible α Γ := ⟨hsub, hmeas, hvol⟩
  have hl := hlower k hk ho α hα hα' Γ had
  have hu := hupper k hk ho α hα hα'
  refine ⟨hu.trans hl, ?_⟩
  intro heq
  exact hrigid k hk ho α hα hα' Γ had (le_antisymm (heq.le.trans hu) hl)

/-- For a fixed odd index, this combines the moving-sector witness on Γ with
finite approximants on the symmetric arcs. At equality the common quotient
must attain π/q, the input needed for the geometric rigidity argument. -/
theorem comparison_of_moving_trials {k : ℕ} (hk : Odd k) {Γ : Set ℝ} {α : ℝ}
    {F : ℝ → ℝ} {q : ℝ} (hq : 0 < q)
    (hne : ∃ u : Fin (k + 1) → TrigPoly, TrialInjective Γ u)
    (hcont : ∀ u : Fin (k + 1) → TrigPoly, TrialInjective Γ u →
      ContinuousOn (trialQuot Γ u) (Metric.sphere 0 1))
    (hmove : ∀ u : Fin (k + 1) → TrigPoly, TrialInjective Γ u →
      ∃ A : ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ,
        ContinuousOn A (Set.Icc 0 q) ∧
        (∀ i j, A q i j = A 0 (finRotate (k + 1) i) j) ∧
        ∀ z ∈ Set.Icc (0 : ℝ) q, ∀ c : Fin (k + 1) → ℝ, c ≠ 0 →
          (∀ i, ∑ j, A z i j * c j = 0) →
          SectorEstimate (k + 1) Γ (∑ j, c j • u j) F q)
    (htrials : ∀ ε : ℝ, 0 < ε → ∃ u : Fin (k + 1) → TrigPoly,
      TrialInjective (symArcs α (k + 1)) u ∧
        ∀ c : Fin (k + 1) → ℝ, c ≠ 0 →
          trialQuot (symArcs α (k + 1)) u c ≤ Real.pi / q + ε) :
    steklovEig k (symArcs α (k + 1)) ≤ steklovEig k Γ ∧
      (steklovEig k Γ = steklovEig k (symArcs α (k + 1)) →
        steklovEig k Γ = Real.pi / q) := by
  have hl : Real.pi / q ≤ steklovEig k Γ :=
    lower_of_moving_sectors hk hq hne
      (fun u hu => trialValues_bdd_of_continuous u (hcont u hu)) hmove
  have hu : steklovEig k (symArcs α (k + 1)) ≤ Real.pi / q :=
    steklovEig_upper_of_trials htrials
  exact ⟨hu.trans hl, fun heq => le_antisymm (heq.le.trans hu) hl⟩

/-- Upper approximants already supply the nonempty lower trial family.
A tangent to F and the reflected first-mode estimate produce the required
matrix and sector bounds. Equality determines the value, leaving geometric
rigidity as a separate task. -/
theorem comparison_of_reflected_trials {k : ℕ} (hk : Odd k) (hk' : 0 < k)
    {Γ : Set ℝ} {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) (had : Admissible α Γ)
    {F : ℝ → ℝ} {s q : ℝ} (hF : ContinuousOn F (Set.Icc 0 1))
    (hdd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv F) t < 0) (hzero : F 0 = 0)
    (hs : HasDerivAt F s α) (hpos : 0 ≤ s)
    (hQ : ((k : ℝ) + 1) * q = 2 * Real.pi * F α)
    (hr : ∀ p : TrigPoly, ReflectedBound (diskDensity Γ) F p)
    (htrials : ∀ ε : ℝ, 0 < ε → ∃ u : Fin (k + 1) → TrigPoly,
      TrialInjective (symArcs α (k + 1)) u ∧
        ∀ c : Fin (k + 1) → ℝ, c ≠ 0 →
          trialQuot (symArcs α (k + 1)) u c ≤ Real.pi / q + ε) :
    steklovEig k (symArcs α (k + 1)) ≤ steklovEig k Γ ∧
      (steklovEig k Γ = steklovEig k (symArcs α (k + 1)) →
        steklovEig k Γ = Real.pi / q) := by
  obtain ⟨hd, hsupport⟩ := reciprocal_support_data hF hdd hzero ha hs
  have hf : 0 < F α := lt_of_le_of_lt (mul_nonneg ha.1.le hpos) (sub_pos.mp hd)
  have hq : 0 < q := by
    have hprod : 0 < ((k : ℝ) + 1) * q := by
      rw [hQ]
      exact mul_pos Real.two_pi_pos hf
    exact pos_of_mul_pos_right hprod (add_nonneg (Nat.cast_nonneg k) zero_le_one)
  have he : ((k : ℝ) + 1) * q = 2 * Real.pi * (F α - α * s + s * α) := by
    rw [mul_comm s α, sub_add_cancel, hQ]
  have hvol : 0 < volume Γ := by
    rw [had.2.2]
    exact ENNReal.ofReal_pos.mpr (mul_pos Real.two_pi_pos ha.1)
  obtain ⟨v, hv, _⟩ := htrials 1 one_pos
  exact comparison_of_moving_trials (α := α) (F := F) hk hq
    ⟨v, hv.transfer had.1 hvol⟩ (continuousOn_trialQuot had.1)
    (fun u _ => moving_of_reflected hk' ha.1 had.1 had.2.1 had.2.2 hd hpos hq he
      (fun t ht => (hsupport t ht).1) hr u) htrials

/-- Weight assigned to each sector by the tangent partition. -/
noncomputable def cutStep (k : ℕ) (F : ℝ → ℝ) (α : ℝ) : ℝ :=
  (2 * Real.pi * F α) / ((k : ℝ) + 1)

/-- Conditional reduction of the exact disk statement. The scalar curvature,
local reflected estimate, finite orthogonal approximants and geometric
rigidity are supplied separately. No spectral attainment is assumed of a
finite trial tuple. -/
theorem target_of_reflected_orthogonal (F : ℝ → ℝ)
    (hF : ContinuousOn F (Set.Icc 0 1))
    (hdd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv F) t < 0)
    (hzero : F 0 = 0)
    (hs : ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ, HasDerivAt F s α ∧ 0 ≤ s)
    (hr : ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ Γ, Admissible α Γ →
      ∀ p : TrigPoly, ReflectedBound (diskDensity Γ) F p)
    (hu : ∀ k : ℕ, 3 ≤ k → Odd k → ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε →
      ∃ u : Fin (k + 1) → TrigPoly,
        OrthogonalTrial (symArcs α (k + 1)) u (Real.pi / cutStep k F α + ε))
    (hrigid : ∀ k : ℕ, 3 ≤ k → Odd k → ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      ∀ Γ, Admissible α Γ → steklovEig k Γ = Real.pi / cutStep k F α →
        ∃ ϕ : ℝ, volume (Γ \ rotSet ϕ (symArcs α (k + 1))) = 0 ∧
          volume (rotSet ϕ (symArcs α (k + 1)) \ Γ) = 0) :
    Target := by
  intro k hk ho α hα hα' Γ hsub hm hv
  have ha : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα, hα'⟩
  have had : Admissible α Γ := ⟨hsub, hm, hv⟩
  obtain ⟨s, hder, hpos⟩ := hs α ha
  have hQ : ((k : ℝ) + 1) * cutStep k F α = 2 * Real.pi * F α :=
    mul_div_cancel₀ _ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) one_pos).ne'
  have hk' : 0 < k := lt_of_lt_of_le (by decide : 0 < (3 : ℕ)) hk
  obtain ⟨hle, heq⟩ := comparison_of_reflected_trials ho hk' ha had hF hdd hzero
    hder hpos hQ (hr α ha Γ had) (symmetric_upper_trials (hu k hk ho α ha))
  exact ⟨hle, fun h => hrigid k hk ho α ha Γ had (heq h)⟩

/-- The only local analytic input in the fixed-profile comparison. -/
def ProfileReflection : Prop :=
  ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ Γ, Admissible α Γ →
    ∀ p : TrigPoly, ReflectedBound (diskDensity Γ) oddCosRecip p

theorem admissible_symArcs {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1)
    {m : ℕ} (hm : 0 < m) : Admissible α (symArcs α m) :=
  ⟨fun _ hx => hx.1, measurableSet_symArcs _ _, volume_symArcs ha hm⟩

theorem profile_cut_value {k r : ℕ} (hk : k + 1 = 2 * r)
    {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    Real.pi / cutStep k oddCosRecip α = (r : ℝ) * oddCosInf α := by
  have he : (k : ℝ) + 1 = 2 * (r : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using
      congrArg (fun n : ℕ => (n : ℝ)) hk
  rw [cutStep, he, oddCosRecip_interior ha, div_div_eq_mul_div, div_mul_eq_div_div,
    div_inv_eq_mul]
  have h : Real.pi * (2 * (r : ℝ)) / (2 * Real.pi) = r :=
    (div_eq_iff Real.two_pi_pos.ne').mpr (by ring)
  rw [h]

/-- Allow a vanishing supporting intercept in the sharp lower bound. -/
theorem profile_lower {k r : ℕ} (ho : Odd k) (hk : k + 1 = 2 * r)
    {Γ : Set ℝ} {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) (had : Admissible α Γ)
    (hc : ConcaveOn ℝ (Set.Icc 0 1) oddCosRecip) (href : ProfileReflection) :
    (r : ℝ) * oddCosInf α ≤ steklovEig k Γ := by
  obtain ⟨d, s, hd, hs, he, hsup⟩ := affine_support_of_concave hc oddCosRecip_zero ha
    (oddCosRecip_monotone ⟨ha.1.le, ha.2.le⟩ ⟨zero_le_one, le_rfl⟩ ha.2.le)
  rw [← profile_cut_value hk ha]
  exact steklovEig_lower_of_support ho hk ha had.1 had.2.1 had.2.2 hd hs he hsup
    (href α ha Γ had)

/-- Every odd eigenvalue on the symmetric arcs admits the explicit
upper family. Only the supporting line and reflection enter the lower
comparison. No attainment or differentiability of the profile is used. -/
theorem profile_comparison_of_concave {k r : ℕ} (ho : Odd k) (hk : k + 1 = 2 * r)
    {Γ : Set ℝ} {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) (had : Admissible α Γ)
    (hc : ConcaveOn ℝ (Set.Icc 0 1) oddCosRecip) (href : ProfileReflection) :
    steklovEig k (symArcs α (k + 1)) ≤ steklovEig k Γ ∧
      (steklovEig k Γ = steklovEig k (symArcs α (k + 1)) →
        steklovEig k Γ = (r : ℝ) * oddCosInf α) := by
  have hl := profile_lower ho hk ha had hc href
  have hu := steklovEig_upper_oddCosInf ha (by omega) hk
  exact ⟨hu.trans hl, fun h => le_antisymm (h.le.trans hu) hl⟩

/-- Apply the comparison to its own admissible symmetric competitor. -/
theorem profile_symmetric_value_of_concave {k r : ℕ} (ho : Odd k) (hk : k + 1 = 2 * r)
    {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1)
    (hc : ConcaveOn ℝ (Set.Icc 0 1) oddCosRecip) (href : ProfileReflection) :
    steklovEig k (symArcs α (k + 1)) = (r : ℝ) * oddCosInf α :=
  (profile_comparison_of_concave ho hk ha (admissible_symArcs ha (Nat.succ_pos k)) hc href).2 rfl

/-- Conditional sharp factor for every odd index, including the first. -/
theorem profile_symmetric_scaling_of_concave {k r : ℕ} (ho : Odd k) (hk : k + 1 = 2 * r)
    {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1)
    (hc : ConcaveOn ℝ (Set.Icc 0 1) oddCosRecip) (href : ProfileReflection) :
    steklovEig k (symArcs α (k + 1)) = (r : ℝ) * steklovEig 1 (symArcs α 2) := by
  have h₁ : steklovEig 1 (symArcs α 2) = oddCosInf α := by
    simpa only [Nat.cast_one, one_mul] using
      profile_symmetric_value_of_concave (k := 1) (r := 1) odd_one rfl ha hc href
  rw [h₁, profile_symmetric_value_of_concave ho hk ha hc href]

/-- For the fixed profile the upper construction is internal. The only
inputs are concavity, reflection and rigidity at the sharp value. -/
theorem target_of_concaveProfile
    (hc : ConcaveOn ℝ (Set.Icc 0 1) oddCosRecip) (href : ProfileReflection)
    (hrigid : ∀ k r : ℕ, 3 ≤ k → Odd k → k + 1 = 2 * r →
      ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ Γ, Admissible α Γ →
      steklovEig k Γ = (r : ℝ) * oddCosInf α →
        ∃ ϕ : ℝ, volume (Γ \ rotSet ϕ (symArcs α (k + 1))) = 0 ∧
          volume (rotSet ϕ (symArcs α (k + 1)) \ Γ) = 0) : Target := by
  intro k hk ho α hα hα' Γ hsub hm hv
  have ha : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα, hα'⟩
  have had : Admissible α Γ := ⟨hsub, hm, hv⟩
  obtain ⟨r, hr⟩ := ho.add_one
  rw [← two_mul] at hr
  obtain ⟨hle, heq⟩ := profile_comparison_of_concave ho hr ha had hc href
  exact ⟨hle, fun h => hrigid k r hk ho hr α ha Γ had (heq h)⟩

/-- Fixed-density reflection follows from its positive-fraction estimate. -/
theorem profileReflection_of_mirror
    (hmirror : ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ Γ, Admissible α Γ → MirrorInequality Γ) :
    ProfileReflection :=
  fun α ha Γ had => reflectedBound_of_mirror had.2.1 (hmirror α ha Γ had)

/-- All energy normalization, reflection transport, empty sectors and the
regularization of the supporting line are internal to this implication. -/
theorem target_of_mirror
    (hc : ConcaveOn ℝ (Set.Ioo 0 1) oddCosRecip)
    (hmirror : ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ Γ, Admissible α Γ → MirrorInequality Γ)
    (hrigid : ∀ k r : ℕ, 3 ≤ k → Odd k → k + 1 = 2 * r →
      ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ Γ, Admissible α Γ →
      steklovEig k Γ = (r : ℝ) * oddCosInf α →
        ∃ ϕ : ℝ, volume (Γ \ rotSet ϕ (symArcs α (k + 1))) = 0 ∧
          volume (rotSet ϕ (symArcs α (k + 1)) \ Γ) = 0) : Target :=
  target_of_concaveProfile (oddCosRecip_concaveOn_closed hc)
    (profileReflection_of_mirror hmirror) hrigid

/-- Interior concavity now supplies the supporting line for every admissible fraction. -/
theorem profile_comparison_of_reflection {k r : ℕ} (ho : Odd k) (hk : k + 1 = 2 * r)
    {Γ : Set ℝ} {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) (had : Admissible α Γ)
    (href : ProfileReflection) :
    steklovEig k (symArcs α (k + 1)) ≤ steklovEig k Γ ∧
      (steklovEig k Γ = steklovEig k (symArcs α (k + 1)) →
        steklovEig k Γ = (r : ℝ) * oddCosInf α) :=
  profile_comparison_of_concave ho hk ha had oddCosRecip_concave_closed href

/-- Only the mirror inequality and the rotation equality case remain as inputs. -/
theorem target_of_mirror_and_rigidity
    (hmirror : ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ Γ, Admissible α Γ → MirrorInequality Γ)
    (hrigid : ∀ k r : ℕ, 3 ≤ k → Odd k → k + 1 = 2 * r →
      ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ Γ, Admissible α Γ →
      steklovEig k Γ = (r : ℝ) * oddCosInf α →
        ∃ ϕ : ℝ, volume (Γ \ rotSet ϕ (symArcs α (k + 1))) = 0 ∧
          volume (rotSet ϕ (symArcs α (k + 1)) \ Γ) = 0) : Target :=
  target_of_mirror oddCosRecip_concave_interior hmirror hrigid

/-- A sufficient inequality on finite cosine sums at rational fractions
implies the comparison for arbitrary admissible sets at real fractions. -/
theorem profile_comparison_of_rational_excess {k r : ℕ} (ho : Odd k) (hk : k + 1 = 2 * r)
    {Γ : Set ℝ} {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) (had : Admissible α Γ)
    (h : RationalExcessBound) :
    steklovEig k (symArcs α (k + 1)) ≤ steklovEig k Γ ∧
      (steklovEig k Γ = steklovEig k (symArcs α (k + 1)) →
        steklovEig k Γ = (r : ℝ) * oddCosInf α) :=
  profile_comparison_of_reflection ho hk ha had (profileReflection_of_mirror
    (fun _ _ _ hΓ => mirrorInequality_of_rational h hΓ.2.1))

/-- The remaining geometric input identifies all cases of equality. -/
theorem target_of_rational_excess_and_rigidity
    (h : RationalExcessBound)
    (hrigid : ∀ k r : ℕ, 3 ≤ k → Odd k → k + 1 = 2 * r →
      ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ Γ, Admissible α Γ →
      steklovEig k Γ = (r : ℝ) * oddCosInf α →
        ∃ ϕ : ℝ, volume (Γ \ rotSet ϕ (symArcs α (k + 1))) = 0 ∧
          volume (rotSet ϕ (symArcs α (k + 1)) \ Γ) = 0) : Target :=
  target_of_mirror_and_rigidity (fun _ _ _ had =>
    mirrorInequality_of_rational h had.2.1) hrigid

#print axioms target_of_rational_excess_and_rigidity

/-- Only normalized rational vectors and rational accuracy requests
remain in the scalar sufficient condition for the comparison. -/
theorem profile_comparison_of_countable_excess {k r : ℕ} (ho : Odd k) (hk : k + 1 = 2 * r)
    {Γ : Set ℝ} {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) (had : Admissible α Γ)
    (h : CountableExcessBound) :
    steklovEig k (symArcs α (k + 1)) ≤ steklovEig k Γ ∧
      (steklovEig k Γ = steklovEig k (symArcs α (k + 1)) →
        steklovEig k Γ = (r : ℝ) * oddCosInf α) :=
  profile_comparison_of_reflection ho hk ha had (profileReflection_of_mirror
    (fun _ _ _ hΓ => mirrorInequality_of_countable h hΓ.2.1))

/-- The remaining geometric input identifies all cases of equality. -/
theorem target_of_countable_excess_and_rigidity
    (h : CountableExcessBound)
    (hrigid : ∀ k r : ℕ, 3 ≤ k → Odd k → k + 1 = 2 * r →
      ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ Γ, Admissible α Γ →
      steklovEig k Γ = (r : ℝ) * oddCosInf α →
        ∃ ϕ : ℝ, volume (Γ \ rotSet ϕ (symArcs α (k + 1))) = 0 ∧
          volume (rotSet ϕ (symArcs α (k + 1)) \ Γ) = 0) : Target :=
  target_of_mirror_and_rigidity (fun _ _ _ had =>
    mirrorInequality_of_countable h had.2.1) hrigid

#print axioms halfEstimate_interval
#print axioms halfSeries_tail_deficit
#print axioms halfEstimate_tails
#print axioms balanced_excess
#print axioms pairSeries_excess
#print axioms orderedOdd_excess
#print axioms mirrorInequality_of_countable
#print axioms target_of_countable_excess_and_rigidity

/-- The comparison follows from rational data, finite cosine samples and
one finite odd Rayleigh quotient per accuracy request. -/
theorem profile_comparison_of_finite_excess {k r : ℕ} (ho : Odd k) (hk : k + 1 = 2 * r)
    {Γ : Set ℝ} {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) (had : Admissible α Γ)
    (h : FiniteExcessBound) :
    steklovEig k (symArcs α (k + 1)) ≤ steklovEig k Γ ∧
      (steklovEig k Γ = steklovEig k (symArcs α (k + 1)) →
        steklovEig k Γ = (r : ℝ) * oddCosInf α) :=
  profile_comparison_of_countable_excess ho hk ha had h.countable

theorem target_of_finite_excess_and_rigidity
    (h : FiniteExcessBound)
    (hrigid : ∀ k r : ℕ, 3 ≤ k → Odd k → k + 1 = 2 * r →
      ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ Γ, Admissible α Γ →
        steklovEig k Γ = (r : ℝ) * oddCosInf α →
          ∃ ϕ : ℝ, volume (Γ \ rotSet ϕ (symArcs α (k + 1))) = 0 ∧
            volume (rotSet ϕ (symArcs α (k + 1)) \ Γ) = 0) : Target :=
  target_of_countable_excess_and_rigidity h.countable hrigid

#print axioms RationalExcessBound.countable
#print axioms sampledExcess_bounds
#print axioms finiteExcess_of_screened
#print axioms finiteExcess_iff_countable
#print axioms profile_comparison_of_finite_excess
#print axioms target_of_finite_excess_and_rigidity

/-- Only degree at least three, with a nonzero higher coefficient
and the explicit energy restrictions in CoreTrace, still needs testing. -/
theorem profile_comparison_of_finite_core {k r : ℕ} (ho : Odd k) (hk : k + 1 = 2 * r)
    {Γ : Set ℝ} {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) (had : Admissible α Γ)
    (h : FiniteCoreBound) :
    steklovEig k (symArcs α (k + 1)) ≤ steklovEig k Γ ∧
      (steklovEig k Γ = steklovEig k (symArcs α (k + 1)) →
        steklovEig k Γ = (r : ℝ) * oddCosInf α) :=
  profile_comparison_of_finite_excess ho hk ha had h.full

theorem target_of_finite_core_and_rigidity
    (h : FiniteCoreBound)
    (hrigid : ∀ k r : ℕ, 3 ≤ k → Odd k → k + 1 = 2 * r →
      ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ Γ, Admissible α Γ →
        steklovEig k Γ = (r : ℝ) * oddCosInf α →
          ∃ ϕ : ℝ, volume (Γ \ rotSet ϕ (symArcs α (k + 1))) = 0 ∧
            volume (rotSet ϕ (symArcs α (k + 1)) \ Γ) = 0) : Target :=
  target_of_finite_excess_and_rigidity h.full hrigid

#print axioms oddCosRecip_div_at_zero
#print axioms finiteExcess_short
#print axioms cosineFraction_gain
#print axioms excessCost_blocks
#print axioms halfSeries_tail_tolerance
#print axioms perturb_excess
#print axioms finiteExcess_of_light
#print axioms pair_excess_all
#print axioms finiteExcess_two
#print axioms HalfWeight.pair_mass
#print axioms finiteExcess_iff_core
#print axioms profile_comparison_of_finite_core
#print axioms target_of_finite_core_and_rigidity

/-- A finite-vector alternative to the interior concavity assumption.
The grids may be chosen on any unbounded sequence of scales. -/
theorem target_of_cofinal_grids
    (hgrid : ∀ M : ℕ, ∃ n ≥ M, GridPass n)
    (hmirror : ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ Γ, Admissible α Γ → MirrorInequality Γ)
    (hrigid : ∀ k r : ℕ, 3 ≤ k → Odd k → k + 1 = 2 * r →
      ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ Γ, Admissible α Γ →
      steklovEig k Γ = (r : ℝ) * oddCosInf α →
        ∃ ϕ : ℝ, volume (Γ \ rotSet ϕ (symArcs α (k + 1))) = 0 ∧
          volume (rotSet ϕ (symArcs α (k + 1)) \ Γ) = 0) : Target :=
  target_of_mirror (oddCosRecip_concave_iff_cofinal_grid.mpr hgrid) hmirror hrigid

/-- The rightmost interior triple is discharged on every scale. -/
theorem target_of_remaining_grids
    (hgrid : ∀ M : ℕ, ∃ n ≥ M, RemainingGrid n)
    (hmirror : ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ Γ, Admissible α Γ → MirrorInequality Γ)
    (hrigid : ∀ k r : ℕ, 3 ≤ k → Odd k → k + 1 = 2 * r →
      ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ Γ, Admissible α Γ →
      steklovEig k Γ = (r : ℝ) * oddCosInf α →
        ∃ ϕ : ℝ, volume (Γ \ rotSet ϕ (symArcs α (k + 1))) = 0 ∧
          volume (rotSet ϕ (symArcs α (k + 1)) \ Γ) = 0) : Target :=
  target_of_mirror (oddCosRecip_concave_iff_remaining.mpr hgrid) hmirror hrigid

/-- The same disk target with both rightmost triples proved internally
on every sufficiently fine grid. -/
theorem target_of_core_grids
    (hgrid : ∀ M : ℕ, ∃ n ≥ M, CoreGrid n)
    (hmirror : ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ Γ, Admissible α Γ → MirrorInequality Γ)
    (hrigid : ∀ k r : ℕ, 3 ≤ k → Odd k → k + 1 = 2 * r →
      ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ Γ, Admissible α Γ →
      steklovEig k Γ = (r : ℝ) * oddCosInf α →
        ∃ ϕ : ℝ, volume (Γ \ rotSet ϕ (symArcs α (k + 1))) = 0 ∧
          volume (rotSet ϕ (symArcs α (k + 1)) \ Γ) = 0) : Target :=
  target_of_mirror (oddCosRecip_concave_iff_core.mpr hgrid) hmirror hrigid

/-- Only indices outside the proved right edge remain on each selected
grid. The number of discarded tests grows without bound with the scale. -/
theorem target_of_inner_grids
    (hgrid : ∀ M : ℕ, ∃ n ≥ M, InnerGrid n)
    (hmirror : ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ Γ, Admissible α Γ → MirrorInequality Γ)
    (hrigid : ∀ k r : ℕ, 3 ≤ k → Odd k → k + 1 = 2 * r →
      ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ Γ, Admissible α Γ →
      steklovEig k Γ = (r : ℝ) * oddCosInf α →
        ∃ ϕ : ℝ, volume (Γ \ rotSet ϕ (symArcs α (k + 1))) = 0 ∧
          volume (rotSet ϕ (symArcs α (k + 1)) \ Γ) = 0) : Target :=
  target_of_mirror (oddCosRecip_concave_iff_inner.mpr hgrid) hmirror hrigid

/- The original strictly concave entry points remain available. -/

theorem profile_comparison {k r : ℕ} (ho : Odd k) (hk : k + 1 = 2 * r)
    {Γ : Set ℝ} {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) (had : Admissible α Γ)
    (hc : StrictConcaveOn ℝ (Set.Icc 0 1) oddCosRecip) (href : ProfileReflection) :
    steklovEig k (symArcs α (k + 1)) ≤ steklovEig k Γ ∧
      (steklovEig k Γ = steklovEig k (symArcs α (k + 1)) →
        steklovEig k Γ = (r : ℝ) * oddCosInf α) :=
  profile_comparison_of_concave ho hk ha had hc.concaveOn href

theorem profile_symmetric_value {k r : ℕ} (ho : Odd k) (hk : k + 1 = 2 * r)
    {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1)
    (hc : StrictConcaveOn ℝ (Set.Icc 0 1) oddCosRecip) (href : ProfileReflection) :
    steklovEig k (symArcs α (k + 1)) = (r : ℝ) * oddCosInf α :=
  profile_symmetric_value_of_concave ho hk ha hc.concaveOn href

theorem profile_symmetric_scaling {k r : ℕ} (ho : Odd k) (hk : k + 1 = 2 * r)
    {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1)
    (hc : StrictConcaveOn ℝ (Set.Icc 0 1) oddCosRecip) (href : ProfileReflection) :
    steklovEig k (symArcs α (k + 1)) = (r : ℝ) * steklovEig 1 (symArcs α 2) :=
  profile_symmetric_scaling_of_concave ho hk ha hc.concaveOn href

theorem target_of_oddCosProfile
    (hc : StrictConcaveOn ℝ (Set.Icc 0 1) oddCosRecip) (href : ProfileReflection)
    (hrigid : ∀ k r : ℕ, 3 ≤ k → Odd k → k + 1 = 2 * r →
      ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ Γ, Admissible α Γ →
      steklovEig k Γ = (r : ℝ) * oddCosInf α →
        ∃ ϕ : ℝ, volume (Γ \ rotSet ϕ (symArcs α (k + 1))) = 0 ∧
          volume (rotSet ϕ (symArcs α (k + 1)) \ Γ) = 0) : Target :=
  target_of_concaveProfile hc.concaveOn href hrigid


/-! ## The first-eigenvalue route

The two inputs below are propositions, never global axioms. The first is
the indicator specialization of J. Sun, arXiv:2612.11040, Theorem 1.1.
The second is a higher-index moment condition. The last section derives it
from first-index minimization and first-index rigidity.
The comparison theorem has no equality-case hypothesis. -/

def CX_SUN_1 : Prop :=
  ∀ α ∈ Set.Ioo (0 : ℝ) 1,
    ∀ Γ, Admissible α Γ →
      steklovEig 1 (symArcs α 2) ≤ steklovEig 1 Γ

/-- Only boundary indicators enter this proof. The reflected density of
each individual sector is the indicator of another admissible set. -/
theorem mirror_of_sun (h : CX_SUN_1) {Γ : Set ℝ}
    (hs : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ) :
    MirrorInequality Γ := by
  apply mirrorInequality_of_halfEstimate hm
  intro a b t _ _ ht hw
  have had : Admissible t (reflectedSector Γ a b) :=
    ⟨reflectedSector_sub Γ a b, reflectedSector_measurable hs hm a b,
      volume_reflectedSector hs hm hw⟩
  exact halfEstimate_of_first_lower hs hm ht hw
    ((oddCosInf_le_symmetric_first ht).trans (h t ht _ had))

theorem profileReflection_of_sun (h : CX_SUN_1) : ProfileReflection :=
  profileReflection_of_mirror (fun _ _ _ had => mirror_of_sun h had.1 had.2.1)

theorem sun_iff_profileReflection : CX_SUN_1 ↔ ProfileReflection := by
  refine ⟨profileReflection_of_sun, ?_⟩
  intro href α ha Γ had
  exact (profile_comparison_of_reflection (k := 1) (r := 1) odd_one rfl ha had href).1

/-- Comparison for every odd index follows from the first-index input alone. -/
theorem odd_comparison_of_sun (h : CX_SUN_1) {k : ℕ} (ho : Odd k)
    {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) {Γ : Set ℝ} (had : Admissible α Γ) :
    steklovEig k (symArcs α (k + 1)) ≤ steklovEig k Γ := by
  obtain ⟨r, hr⟩ := ho.add_one
  rw [← two_mul] at hr
  exact (profile_comparison_of_reflection ho hr ha had (profileReflection_of_sun h)).1

/-- The extension to all odd indices includes the original first index. -/
theorem sun_iff_all_odd : CX_SUN_1 ↔
    ∀ k : ℕ, Odd k → ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ Γ, Admissible α Γ →
      steklovEig k (symArcs α (k + 1)) ≤ steklovEig k Γ :=
  ⟨fun h _ ho _ ha _ had => odd_comparison_of_sun h ho ha had,
    fun h => h 1 odd_one⟩

/-- WX02. At the sharp spectral value one phase attains the upper
moment bound in frequency k+1. See `odd_moment_of_sun_full` below. -/
def CX_ODD_MOMENT : Prop :=
  ∀ k r : ℕ, 3 ≤ k → Odd k → k + 1 = 2 * r →
    ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ Γ, Admissible α Γ →
    steklovEig k Γ = (r : ℝ) * oddCosInf α →
      ∃ ϕ : ℝ, 2 * Real.sin (Real.pi * α) ≤
        ∫ x in Γ, Real.cos (((k + 1 : ℕ) : ℝ) * (x - ϕ))

/-- The literal imported goal, including both null set differences. -/
theorem target_of_sun_and_moment (hsun : CX_SUN_1) (hmoment : CX_ODD_MOMENT) :
    OMA.S_disk_minimization_conjecture_odd_stecklov_neumann.Goal := by
  apply target_of_mirror_and_rigidity (fun _ _ _ had => mirror_of_sun hsun had.1 had.2.1)
  intro k r hk ho hr α ha Γ had heq
  exact rotation_of_fourierSaturation had.1 had.2.1 ha (Nat.succ_pos k)
    ((fourierSaturation_iff had.1 had.2.2 ha (Nat.succ_pos k)).mpr
      (hmoment k r hk ho hr α ha Γ had heq))

#print axioms symmetric_first_eq_oddCosInf
#print axioms halfEstimate_of_first_lower
#print axioms mirror_of_sun
#print axioms sun_iff_profileReflection
#print axioms odd_comparison_of_sun
#print axioms sun_iff_all_odd
#print axioms target_of_sun_and_moment

/-- The extra moment input is precisely the remaining equality problem
once first-index minimization is available. -/
theorem target_iff_moment_of_sun (hsun : CX_SUN_1) :
    OMA.S_disk_minimization_conjecture_odd_stecklov_neumann.Goal ↔ CX_ODD_MOMENT := by
  refine ⟨?_, target_of_sun_and_moment hsun⟩
  intro h k r hk ho hr α ha Γ had heq
  have hsym := profile_symmetric_value_of_concave ho hr ha
    oddCosRecip_concave_closed (profileReflection_of_sun hsun)
  obtain ⟨ϕ, h₁, h₂⟩ := (h k hk ho α ha.1 ha.2 Γ had.1 had.2.1 had.2.2).2
    (heq.trans hsym.symm)
  apply (fourierSaturation_iff had.1 had.2.2 ha (Nat.succ_pos k)).mp
  exact fourierSaturation_of_rotation had.1 had.2.1 ha (Nat.succ_pos k) h₁ h₂

#print axioms target_iff_moment_of_sun

/-- For odd k the minimum is exactly (k+1)/2 times the first minimum. -/
theorem sharp_scaling_of_sun (hsun : CX_SUN_1) {k r : ℕ}
    (ho : Odd k) (hr : k + 1 = 2 * r) {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    steklovEig k (symArcs α (k + 1)) = (r : ℝ) * steklovEig 1 (symArcs α 2) ∧
    ∀ Γ, Admissible α Γ → (r : ℝ) * steklovEig 1 (symArcs α 2) ≤ steklovEig k Γ := by
  have he := profile_symmetric_scaling_of_concave ho hr ha oddCosRecip_concave_closed
    (profileReflection_of_sun hsun)
  exact ⟨he, fun _ had => he.ge.trans (odd_comparison_of_sun hsun ho ha had)⟩

#print axioms sharp_scaling_of_sun


def CX_SUN_1_RIGID : Prop :=
  ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ E, Admissible t E →
    steklovEig 1 E = steklovEig 1 (symArcs t 2) →
      ∃ β : ℝ, volume (E \ rotSet β (symArcs t 2)) = 0 ∧
        volume (rotSet β (symArcs t 2) \ E) = 0

def CX_SUN_1_FULL : Prop := CX_SUN_1 ∧ CX_SUN_1_RIGID

#print axioms oddCosRecip_contact_unique

/-- The best finite centered half-series constant must cost at least q
on this cell. This uses neither moments nor an equality of sets. -/
def WXSharp (Γ : Set ℝ) (q a b : ℝ) : Prop :=
  ∀ c : ℝ, 0 ≤ c → WXRate (sectorWeight Γ a b) c → q ≤ (b-a)*c

theorem wxRate_profile (hsun : CX_SUN_1) {Γ : Set ℝ}
    (hs : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ)
    {a b t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hw : HalfWeight (sectorWeight Γ a b) t) :
    0 ≤ oddCosRecip t ∧ WXRate (sectorWeight Γ a b) (oddCosRecip t) := by
  rcases ht.1.eq_or_lt with h | hp
  · subst t
    rw [oddCosRecip_zero]
    exact ⟨le_rfl, wxRate_zero hw⟩
  rcases ht.2.eq_or_lt with h | hu
  · subst t
    exact ⟨by rw [oddCosRecip_one]; exact zero_le_one, halfEstimate_full hw⟩
  have hi : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp, hu⟩
  have had : Admissible t (reflectedSector Γ a b) :=
    ⟨reflectedSector_sub Γ a b, reflectedSector_measurable hs hm a b,
      volume_reflectedSector hs hm hw⟩
  exact ⟨(hp.trans (lt_oddCosRecip hi)).le, halfEstimate_of_first_lower hs hm hi hw
    ((oddCosInf_le_symmetric_first hi).trans (hsun t hi _ had))⟩

theorem wxSharp_rigid (h : CX_SUN_1_FULL) {Γ : Set ℝ} {a b α q : ℝ} (had : Admissible α Γ)
    (ha : α ∈ Set.Ioo (0 : ℝ) 1) (hab : a < b) (hw : HalfWeight (sectorWeight Γ a b) α)
    (hcost : (b-a)*oddCosRecip α = q) (hsharp : WXSharp Γ q a b) :
    volume (reflectedSector Γ a b \ symArcs α 2) = 0 ∧
    volume (symArcs α 2 \ reflectedSector Γ a b) = 0 := by
  have hd : Admissible α (reflectedSector Γ a b) :=
    ⟨reflectedSector_sub Γ a b, reflectedSector_measurable had.1 had.2.1 a b,
      volume_reflectedSector had.1 had.2.1 hw⟩
  have hl := h.1 α ha _ hd
  have hp : 0 < steklovEig 1 (symArcs α 2) := by
    rw [symmetric_first_eq_oddCosInf ha]
    exact zero_lt_one.trans_le (one_le_oddCosInf ha)
  have he : steklovEig 1 (reflectedSector Γ a b) = steklovEig 1 (symArcs α 2) := by
    refine le_antisymm (le_of_not_gt fun hlt => ?_) hl
    have hpos := hp.trans hlt
    have hu := hsharp _ (inv_pos.mpr hpos).le
      (wxRate_of_first_lower had.1 had.2.1 ha hw hpos le_rfl)
    rw [← hcost, oddCosRecip_interior ha, ← symmetric_first_eq_oddCosInf ha] at hu
    exact (mul_lt_mul_of_pos_left (one_div_lt_one_div_of_lt hp hlt) (sub_pos.mpr hab)).not_ge
      (by simpa only [one_div] using hu)
  obtain ⟨β, h₁, h₂⟩ := h.2 α ha _ hd he
  rcases reflectedSector_orientation had.1 had.2.1 ha hw h₁ h₂ with hh | hv
  · exact hh
  · have hu := hsharp α ha.1.le (halfEstimate_vertical_strict ha hv)
    rw [← hcost] at hu
    exact ((mul_lt_mul_of_pos_left (lt_oddCosRecip ha) (sub_pos.mpr hab)).not_ge hu).elim

theorem wx_moment_of_sharp (h : CX_SUN_1_FULL) {k : ℕ} {Γ : Set ℝ} {α q : ℝ}
    (ha : α ∈ Set.Ioo (0 : ℝ) 1) (had : Admissible α Γ)
    (hq : 0 < q) (hQ : ((k : ℝ)+1) * q = 2 * Real.pi * oddCosRecip α)
    (C : WXCut k Γ α q) (z : ℝ)
    (hsharp : ∀ i : Fin (k+1), WXSharp Γ q (C.cutPoint z i.val) (C.cutPoint z (i.val+1))) :
    (∫ x in Γ, Real.cos (((k+1 : ℕ) : ℝ) * (x - C.cutPoint z 0))) =
      2 * Real.sin (Real.pi * α) := by
  have he (i : Fin (k+1)) :
      C.cellWidth z i.val * oddCosRecip α = q ∧
      HalfWeight (sectorWeight Γ (C.cutPoint z i.val) (C.cutPoint z (i.val+1))) α := by
    obtain ⟨ht, _, hcost⟩ := C.cellFraction_spec hq z i.val
    have hw := C.cell_halfWeight had.2.1 hq z i.val
    obtain ⟨hpos, hu⟩ := wxRate_profile h.1 had.1 had.2.1 ht hw
    have hlo := hsharp i _ hpos hu
    have hwidth : 0 < C.cellWidth z i.val := sub_pos.mpr (C.cutPoint_lt hq z i.val)
    have htouch : oddCosRecip (C.cellFraction z i.val) = C.d + C.s * C.cellFraction z i.val :=
      le_antisymm (C.support _ ht) (le_of_mul_le_mul_left (hcost.le.trans hlo) hwidth)
    have htα := oddCosRecip_contact_unique C.hd C.hs C.support ht
      (Set.Ioo_subset_Icc_self ha) htouch C.touch.symm
    rw [htα, C.touch] at hcost
    rw [htα] at hw
    exact ⟨hcost, hw⟩
  apply odd_moment_of_reflected_cells had.1 had.2.1 ha (Nat.succ_pos k) (C.cutPoint z)
  · intro i
    rw [Nat.cast_succ]
    have hm : 0 < (k : ℝ) + 1 := by positivity
    apply (eq_div_iff hm.ne').mpr
    apply mul_right_cancel₀ (ha.1.trans (lt_oddCosRecip ha)).ne'
    rw [mul_right_comm, ← hQ, mul_comm ((k : ℝ)+1)]
    exact congrArg (· * ((k : ℝ)+1)) (he i).1
  · intro i
    exact wxSharp_rigid h had ha (C.cutPoint_lt hq z i.val) (he i).2 (he i).1 (hsharp i)

#print axioms wxSharp_rigid
#print axioms wx_moment_of_sharp

/-- A local form of equality in the moving partition estimate. -/
def WXSharpCuts : Prop :=
  ∀ {k : ℕ} {Γ : Set ℝ} {α q : ℝ}, 0 < k → α ∈ Set.Ioo (0 : ℝ) 1 →
    Admissible α Γ → 0 < q → ∀ C : WXCut k Γ α q, ∃ z : ℝ,
      ∀ i : Fin (k+1), WXSharp Γ q (C.cutPoint z i.val) (C.cutPoint z (i.val+1))

theorem odd_moment_of_sun_and_sharp (h : CX_SUN_1_FULL) (hcut : WXSharpCuts) : CX_ODD_MOMENT := by
  intro k r hk ho hr α ha Γ had heq
  let q := cutStep k oddCosRecip α
  have hm : 0 < (k : ℝ)+1 := by positivity
  have hq : 0 < q := div_pos (mul_pos Real.two_pi_pos (ha.1.trans (lt_oddCosRecip ha))) hm
  have hQ : ((k : ℝ)+1)*q = 2*Real.pi*oddCosRecip α := mul_div_cancel₀ _ hm.ne'
  obtain ⟨C⟩ := exists_wxCut ho hr ha had.1 had.2.1 had.2.2 hq hQ
    (heq.trans (profile_cut_value hr ha).symm)
    (reflectedBound_of_mirror had.2.1 (mirror_of_sun h.1 had.1 had.2.1))
  obtain ⟨z, hz⟩ := hcut (by omega) ha had hq C
  exact ⟨C.cutPoint z 0, (wx_moment_of_sharp h ha had hq hQ C z hz).ge⟩

theorem target_of_sun_and_sharp (h : CX_SUN_1_FULL) (hcut : WXSharpCuts) :
    OMA.S_disk_minimization_conjecture_odd_stecklov_neumann.Goal :=
  target_of_sun_and_moment h.1 (odd_moment_of_sun_and_sharp h hcut)

#print axioms odd_moment_of_sun_and_sharp
#print axioms target_of_sun_and_sharp

/-- The limiting phase works simultaneously for every cell. Passing to
a different subsequence for each cell is unnecessary. -/
theorem sharpCuts_of_sun (h : CX_SUN_1) : WXSharpCuts := by
  intro k Γ α q hk _ha had hq C
  refine ⟨C.z₀, ?_⟩
  intro i
  exact C.sharp_of_nonvanishing had.2.1 had.1 (mirror_of_sun h had.1 had.2.1) hk hq i
    (C.cellEnergy_not_tendsto_zero had.2.1 had.1 hq i)
    (fun {_ _ _ _} hab hc hlt hr => wxRate_open had.2.1 hab hc hlt hr)

/-- WX02 uses just the first-index inequality and its first-index equality case. -/
theorem odd_moment_of_sun_full (h : CX_SUN_1_FULL) : CX_ODD_MOMENT :=
  odd_moment_of_sun_and_sharp h (sharpCuts_of_sun h.1)

/-- The literal imported disk statement under the full first-index input. -/
theorem target_of_sun_full (h : CX_SUN_1_FULL) :
    OMA.S_disk_minimization_conjecture_odd_stecklov_neumann.Goal :=
  target_of_sun_and_moment h.1 (odd_moment_of_sun_full h)

#check sharpCuts_of_sun
#check odd_moment_of_sun_full
#check target_of_sun_full
#print axioms sharpCuts_of_sun
#print axioms odd_moment_of_sun_full
#print axioms target_of_sun_full


/-! ## Direct first-index route -/

theorem sun_iff_uniform_variance : CX_SUN_1 ↔
    ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ Γ, Admissible α Γ →
      ∀ p : TrigPoly, oddCosInf α * sunVariance Γ p ≤ dirichletEnergy p := by
  have he {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) {Γ : Set ℝ} (had : Admissible α Γ) :
      steklovEig 1 (symArcs α 2) ≤ steklovEig 1 Γ ↔
      ∀ p : TrigPoly, oddCosInf α * sunVariance Γ p ≤ dirichletEnergy p := by
    have hv : 0 < volume Γ := by
      rw [had.2.2]
      exact ENNReal.ofReal_pos.mpr (mul_pos Real.two_pi_pos ha.1)
    rw [symmetric_first_eq_oddCosInf ha, first_lower_iff_variance had.1 had.2.1 hv]
  exact ⟨fun h α ha Γ had => (he ha had).mp (h α ha Γ had),
    fun h α ha Γ had => (he ha had).mpr (h α ha Γ had)⟩

#print axioms sun_iff_uniform_variance

/-- A sharp constant for every finite trace and a uniform improvement
for each individual competitor outside the rotation class. -/
def SunVarianceCriterion : Prop :=
  ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ Γ, Admissible α Γ →
    ∃ L : ℝ, oddCosInf α ≤ L ∧
      (∀ p : TrigPoly, L * sunVariance Γ p ≤ dirichletEnergy p) ∧
      (L = oddCosInf α → ∃ β : ℝ, volume (Γ \ rotSet β (symArcs α 2)) = 0 ∧
        volume (rotSet β (symArcs α 2) \ Γ) = 0)

theorem sun_full_iff_variance : CX_SUN_1_FULL ↔ SunVarianceCriterion := by
  have hv {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) {Γ : Set ℝ} (had : Admissible α Γ) :
      0 < volume Γ := by
    rw [had.2.2]
    exact ENNReal.ofReal_pos.mpr (mul_pos Real.two_pi_pos ha.1)
  constructor
  · intro h α ha Γ had
    refine ⟨steklovEig 1 Γ, (symmetric_first_eq_oddCosInf ha).ge.trans (h.1 α ha Γ had),
      (first_lower_iff_variance had.1 had.2.1 (hv ha had)).mp le_rfl, ?_⟩
    exact fun he => h.2 α ha Γ had (he.trans (symmetric_first_eq_oddCosInf ha).symm)
  intro h
  constructor
  · intro α ha Γ had
    obtain ⟨L, hl, hu, _⟩ := h α ha Γ had
    rw [symmetric_first_eq_oddCosInf ha]
    exact hl.trans ((first_lower_iff_variance had.1 had.2.1 (hv ha had)).mpr hu)
  · intro α ha Γ had he
    obtain ⟨L, hl, hu, hr⟩ := h α ha Γ had
    rw [symmetric_first_eq_oddCosInf ha] at he
    exact hr (le_antisymm (((first_lower_iff_variance had.1 had.2.1 (hv ha had)).mpr hu).trans
      he.le) hl)

theorem target_of_sun_variance (h : SunVarianceCriterion) :
    OMA.S_disk_minimization_conjecture_odd_stecklov_neumann.Goal :=
  target_of_sun_full (sun_full_iff_variance.mpr h)

#print axioms sun_full_iff_variance
#print axioms target_of_sun_variance

/-- Once a minimizing set has been placed on two equal, rotated windows,
the polynomial inequality transports by rotating each individual trial. -/
theorem sun_first_lower_of_windows {Γ : Set ℝ} {α β : ℝ}
    (ha : α ∈ Set.Ioo (0 : ℝ) 1) (had : Admissible α Γ)
    (he : SunArcMoments Γ (Real.pi*α/2) (Real.pi*α/2) β) :
    steklovEig 1 (symArcs α 2) ≤ steklovEig 1 Γ := by
  have hs := admissible_symArcs (m := 2) ha (Nat.succ_pos 1)
  have hv : 0 < ENNReal.ofReal (2 * Real.pi * α) :=
    ENNReal.ofReal_pos.mpr (mul_pos Real.two_pi_pos ha.1)
  apply (first_lower_iff_centered had.1 had.2.1 (hv.trans_eq had.2.2.symm)).mpr
  intro p hz
  obtain ⟨q, hq, hE⟩ := sun_rotate_trial p β
  have hc := (analyticOnNhd_trigEval p).continuous
  have hp := trigEval_periodic p
  have hzero : (∫ x in symArcs α 2, trigEval q x) = 0 := by
    rw [sun_arc_transfer had.1 had.2.1 ha he _ hc hp] at hz
    simpa only [hq] using hz
  have hmass : bdryL2 Γ p = bdryL2 (symArcs α 2) q := by
    have hh := sun_arc_transfer had.1 had.2.1 ha he (fun x => (trigEval p x)^2)
      (hc.pow 2) (fun x => congrArg (fun r : ℝ => r^2) (hp x))
    simpa only [bdryL2, hq] using hh
  rw [hmass, ← hE]
  exact first_mul_mass_le hs.1 hs.2.1 (hv.trans_eq hs.2.2.symm) q hzero

/-- Attainment over sets of prescribed length. No particular shape is
specified for the minimizer. -/
def SunFirstAttainment : Prop :=
  ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∃ E, Admissible α E ∧
    ∀ Γ, Admissible α Γ → steklovEig 1 E ≤ steklovEig 1 Γ

/-- Data still to be constructed by polarization and the Euler equation.
The larger half-width is listed first. The equations impose no equality
between the widths as an input. -/
def SunFirstStationarity : Prop :=
  ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ E, Admissible α E →
    (∀ Γ, Admissible α Γ → steklovEig 1 E ≤ steklovEig 1 Γ) →
    ∃ a b β τ k : ℝ, ∃ u z : ℝ → ℝ, a + b = Real.pi * α ∧
      SunArcMoments E a b β ∧ SunArcSystem (a-b) a τ k u z

theorem sun_windows_of_stationarity (h : SunFirstStationarity)
    {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) {E : Set ℝ} (had : Admissible α E)
    (hle : ∀ Γ, Admissible α Γ → steklovEig 1 E ≤ steklovEig 1 Γ) :
    ∃ β : ℝ, SunArcMoments E (Real.pi*α/2) (Real.pi*α/2) β := by
  obtain ⟨a, b, β, τ, k, u, z, hlen, hm, hs⟩ := h α ha E had hle
  obtain ⟨ha', hb'⟩ := hs.equal_widths hlen
  rw [ha', hb'] at hm
  exact ⟨β, hm⟩

theorem sun_full_of_stationarity (hex : SunFirstAttainment) (hst : SunFirstStationarity) :
    CX_SUN_1_FULL := by
  have hl : CX_SUN_1 := by
    intro α ha Γ had
    obtain ⟨E, hE, hle⟩ := hex α ha
    obtain ⟨β, hw⟩ := sun_windows_of_stationarity hst ha hE hle
    exact (sun_first_lower_of_windows ha hE hw).trans (hle Γ had)
  refine ⟨hl, ?_⟩
  intro α ha Γ had he
  have hle : ∀ E, Admissible α E → steklovEig 1 Γ ≤ steklovEig 1 E :=
    fun E hE => he.le.trans (hl α ha E hE)
  obtain ⟨β, hw⟩ := sun_windows_of_stationarity hst ha had hle
  exact sun_arc_rotation had.1 had.2.1 had.2.2 ha hw

theorem target_of_sun_stationarity (hex : SunFirstAttainment) (hst : SunFirstStationarity) :
    OMA.S_disk_minimization_conjecture_odd_stecklov_neumann.Goal :=
  target_of_sun_full (sun_full_of_stationarity hex hst)

#print axioms sun_first_lower_of_windows
#print axioms sun_full_of_stationarity
#print axioms target_of_sun_stationarity

/-- The optimizer equations before the dual inequality. The last two
clauses concern integrability and a one-sided Fourier bound on a single pair
of opposite intervals. -/
def SunFirstProfiles : Prop :=
  ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ E, Admissible α E →
    (∀ Γ, Admissible α Γ → steklovEig 1 E ≤ steklovEig 1 Γ) →
    ∃ a b β τ k : ℝ, ∃ u z : ℝ → ℝ, a + b = Real.pi * α ∧
      SunArcMoments E a b β ∧ SunArcEquations (a-b) a τ k u z ∧
      k * steklovEig 1 E = Real.pi ∧
      SunOddIntegrable (a-b) a (sunNeg (sunSlopeDiff (a-b) z)) ∧
      SunSineExhaustion (a-b) a (sunNeg (sunSlopeDiff (a-b) z))

theorem sun_stationarity_of_profiles (h : SunFirstProfiles) : SunFirstStationarity := by
  intro α ha E had hmin
  obtain ⟨a,b,β,τ,k,u,z,hlen,hm,he,hk,hi,hA⟩ := h α ha E had hmin
  refine ⟨a,b,β,τ,k,u,z,hlen,hm,he,?_⟩
  intro hd
  have hs := mul_pos Real.pi_pos ha.1
  have hπ : Real.pi * α < Real.pi := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left ha.2 Real.pi_pos
  have ha' : a ≤ Real.pi * α := by linarith only [hlen, he.width]
  have hl : Real.pi ≤ k * steklovEig 1 (Set.Ioo (Real.pi-Real.pi*α) (Real.pi+Real.pi*α)) :=
    hk.ge.trans (mul_le_mul_of_nonneg_left (hmin _ (sun_middle_window ha)) he.scale.le)
  have hb := sun_odd_bound_of_sine he.order hs ha' hπ he.scale hl hi hA
  have hu := sun_dual_of_odd_test he.order he.width.le (ha'.trans hπ.le) hi hb
  exact ⟨he.rows hd (ha'.trans hπ.le) hi, hu⟩

theorem sun_full_of_profiles (hex : SunFirstAttainment) (h : SunFirstProfiles) :
    CX_SUN_1_FULL :=
  sun_full_of_stationarity hex (sun_stationarity_of_profiles h)

theorem target_of_sun_profiles (hex : SunFirstAttainment) (h : SunFirstProfiles) :
    OMA.S_disk_minimization_conjecture_odd_stecklov_neumann.Goal :=
  target_of_sun_full (sun_full_of_profiles hex h)

#check sun_full_of_profiles
#check target_of_sun_profiles
#print axioms sun_stationarity_of_profiles
#print axioms sun_full_of_profiles
#print axioms target_of_sun_profiles

#print axioms SunArcSystem.equal_widths
#print axioms sun_sine_polynomial
#print axioms sun_odd_bound_of_sine
#print axioms SunArcEquations.rows


/-! ## First-index attainment and traces of all minimizers -/

open Filter Topology

theorem sun_first_attainment : SunFirstAttainment := by
  intro α ha
  let V := {s : ℝ | ∃ Γ, Admissible α Γ ∧ steklovEig 1 Γ = s}
  have hm := mul_pos Real.two_pi_pos ha.1
  have hn : V.Nonempty :=
    ⟨_, Set.Ioo (Real.pi-Real.pi*α) (Real.pi+Real.pi*α), sun_middle_window ha, rfl⟩
  have hb : BddBelow V := by
    refine ⟨1/2, ?_⟩
    rintro _ ⟨Γ, hΓ, rfl⟩
    exact sun_half_le_first hΓ.1 hΓ.2.1 hm hΓ.2.2
  have hl (Γ) (hΓ : Admissible α Γ) : sInf V ≤ steklovEig 1 Γ :=
    csInf_le hb ⟨Γ, hΓ, rfl⟩
  have hu (ε : ℝ) (he : 0 < ε) : ∃ Γ, Admissible α Γ ∧ steklovEig 1 Γ < sInf V + ε := by
    obtain ⟨_, ⟨Γ, hΓ, rfl⟩, h⟩ := exists_lt_of_csInf_lt hn (lt_add_of_pos_right (sInf V) he)
    exact ⟨Γ, hΓ, h⟩
  obtain ⟨E, hE, h⟩ := sun_trace_attainment (P := Admissible α) ha (fun _ => Iff.rfl) hl hu
  exact ⟨E, hE, fun Γ hΓ => h.trans (hl Γ hΓ)⟩

theorem sun_minimizer_trace {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) {E : Set ℝ}
    (hE : Admissible α E)
    (hmin : ∀ Γ, Admissible α Γ → steklovEig 1 E ≤ steklovEig 1 Γ) :
    ∃ f : ℝ → ℝ, SunTraceLimit (steklovEig 1 E) f ∧
      sunTraceVariance (2*Real.pi*α) E f = 1 ∧
      ∀ Γ, Admissible α Γ → sunTraceVariance (2*Real.pi*α) Γ f ≤ 1 := by
  have hm := mul_pos Real.two_pi_pos ha.1
  obtain ⟨f, hf, he⟩ := sun_fixed_trace hm hE.1 hE.2.1 hE.2.2
  refine ⟨f, hf, he, ?_⟩
  intro Γ hΓ
  have hp : 0 < steklovEig 1 Γ :=
    (show (0:ℝ) < 1/2 by norm_num).trans_le (sun_half_le_first hΓ.1 hΓ.2.1 hm hΓ.2.2)
  apply le_of_mul_le_mul_left _ hp
  rw [mul_one]
  exact (hf.bound hm hΓ.1 hΓ.2.1 hΓ.2.2).trans (hmin Γ hΓ)

#check sun_first_attainment
#print axioms sun_first_attainment
#print axioms sun_sine_exhaustion
#print axioms sun_minimizer_trace

/-- The remaining geometric and variational task. The scale is forced
by the first eigenvalue. No equality of the widths is imposed. -/
def SunFirstArcData : Prop :=
  ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ E, Admissible α E →
    (∀ Γ, Admissible α Γ → steklovEig 1 E ≤ steklovEig 1 Γ) →
    ∃ a b β τ : ℝ, ∃ u z : ℝ → ℝ,
      SunArcMoments E a b β ∧
      SunArcEquations (a-b) a τ (Real.pi / steklovEig 1 E) u z

theorem sun_profiles_of_arc_data (h : SunFirstArcData) : SunFirstProfiles := by
  intro α ha E hE hmin
  obtain ⟨a,b,β,τ,u,z,hm,he⟩ := h α ha E hE hmin
  have hp : 0 < steklovEig 1 E :=
    (show (0:ℝ) < 1/2 by norm_num).trans_le
      (sun_half_le_first hE.1 hE.2.1 (mul_pos Real.two_pi_pos ha.1) hE.2.2)
  exact ⟨a,b,β,τ,Real.pi / steklovEig 1 E,u,z,hm.length ha.1 hE.2.2,hm,he,
    div_mul_cancel₀ _ hp.ne',he.odd_integrals⟩

theorem sun_full_of_arc_data (h : SunFirstArcData) : CX_SUN_1_FULL :=
  sun_full_of_profiles sun_first_attainment (sun_profiles_of_arc_data h)

theorem target_of_sun_arc_data (h : SunFirstArcData) :
    OMA.S_disk_minimization_conjecture_odd_stecklov_neumann.Goal :=
  target_of_sun_full (sun_full_of_arc_data h)

#check sun_full_of_arc_data
#check target_of_sun_arc_data
#print axioms sun_profiles_of_arc_data
#print axioms sun_full_of_arc_data
#print axioms target_of_sun_arc_data

/-- Every first-index minimizer is selected by the squared deviations
of one of its extremizing traces. Equality at the threshold is permitted. -/
theorem sun_minimizer_threshold {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) {E : Set ℝ}
    (hE : Admissible α E)
    (hmin : ∀ Γ, Admissible α Γ → steklovEig 1 E ≤ steklovEig 1 Γ) :
    ∃ f : ℝ → ℝ, SunTraceLimit (steklovEig 1 E) f ∧
      sunTraceVariance (2*Real.pi*α) E f = 1 ∧
      (∀ Γ, Admissible α Γ → sunTraceVariance (2*Real.pi*α) Γ f ≤ 1) ∧
      ∃ q : ℝ, ∀ᵐ x ∂volume.restrict (Set.Ico (0:ℝ) (2*Real.pi)),
        (q < (f x - (∫ y in E, f y)/(2*Real.pi*α))^2 → x ∈ E) ∧
        ((f x - (∫ y in E, f y)/(2*Real.pi*α))^2 < q → x ∉ E) := by
  obtain ⟨f, hf, he, hu⟩ := sun_minimizer_trace ha hE hmin
  exact ⟨f, hf, he, hu, sun_trace_threshold ha hf.measurable
    (hf.square.integrable one_le_two) hf.square.integrable_sq hE
    (fun Γ hΓ => (hu Γ hΓ).trans_eq he.symm)⟩

#print axioms sun_minimizer_threshold

/-- The trace of every minimizing indicator satisfies both a selection
rule and the Euler equation against every polynomial. -/
structure SunOptimalTrace (α : ℝ) (E : Set ℝ) (f : ℝ → ℝ) (q : ℝ) : Prop where
  limit : SunTraceLimit (steklovEig 1 E) f
  unit : sunTraceVariance (2*Real.pi*α) E f = 1
  maximum : ∀ Γ, Admissible α Γ → sunTraceVariance (2*Real.pi*α) Γ f ≤ 1
  threshold : ∀ᵐ x ∂volume.restrict (Set.Ico (0:ℝ) (2*Real.pi)),
    (q < (f x - (∫ y in E, f y)/(2*Real.pi*α))^2 → x ∈ E) ∧
    ((f x - (∫ y in E, f y)/(2*Real.pi*α))^2 < q → x ∉ E)
  euler : ∀ p : ℕ → TrigPoly,
    Tendsto (fun n => dirichletEnergy (p n)) atTop (𝓝 (steklovEig 1 E)) →
    Tendsto (fun n => ∫ x in Set.Ico (0 : ℝ) (2*Real.pi),
      ((trigEval (p n) x - (p n).1 0) - f x)^2) atTop (𝓝 0) →
    ∀ v : TrigPoly, Tendsto (fun n => energyPair (p n) v) atTop
      (𝓝 (steklovEig 1 E * sunCov (2*Real.pi*α) E f (trigEval v)))

theorem sun_optimal_trace {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) {E : Set ℝ}
    (hE : Admissible α E)
    (hmin : ∀ Γ, Admissible α Γ → steklovEig 1 E ≤ steklovEig 1 Γ) :
    ∃ f q, SunOptimalTrace α E f q := by
  obtain ⟨f, hf, he, hu, q, hq⟩ := sun_minimizer_threshold ha hE hmin
  exact ⟨f, q, hf, he, hu, hq, fun p hp ht =>
    sun_euler_limit (p := p) (mul_pos Real.two_pi_pos ha.1) hE.1 hE.2.1 hE.2.2
      hf.square he hp ht⟩

#print axioms sun_optimal_trace

theorem sun_profiles_iff_arc_data : SunFirstProfiles ↔ SunFirstArcData := by
  refine ⟨?_, sun_profiles_of_arc_data⟩
  intro h α ha E hE hmin
  obtain ⟨a,b,β,τ,k,u,z,_,hm,he,hk,_,_⟩ := h α ha E hE hmin
  have hp : 0 < steklovEig 1 E :=
    (show (0:ℝ) < 1/2 by norm_num).trans_le
      (sun_half_le_first hE.1 hE.2.1 (mul_pos Real.two_pi_pos ha.1) hE.2.2)
  have heq : k = Real.pi / steklovEig 1 E := (eq_div_iff hp.ne').mpr hk
  exact ⟨a,b,β,τ,u,z,hm,heq ▸ he⟩

theorem sun_full_of_first_profiles (h : SunFirstProfiles) : CX_SUN_1_FULL :=
  sun_full_of_profiles sun_first_attainment h

theorem target_of_first_profiles (h : SunFirstProfiles) :
    OMA.S_disk_minimization_conjecture_odd_stecklov_neumann.Goal :=
  target_of_sun_profiles sun_first_attainment h

#check target_of_first_profiles
#print axioms sun_profiles_iff_arc_data
#print axioms target_of_first_profiles
#print axioms SunArcEquations.odd_integrals
#print axioms sun_trace_select
#print axioms sun_compact
#print axioms sun_euler_limit

/-- A sufficient profile construction using the actual optimizing trace.
Neither the identity of the minimizing set nor either arc length is
specified as an input. -/
def SunFirstAxisLaw : Prop :=
  ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ E, Admissible α E →
    (∀ Γ, Admissible α Γ → steklovEig 1 E ≤ steklovEig 1 Γ) →
    ∀ f q, SunOptimalTrace α E f q →
    ∃ a b β τ s : ℝ, ∃ g u z : ℝ → ℝ, q = τ^2 ∧ s^2 = 1 ∧
      Function.Periodic g (2*Real.pi) ∧
      (∀ᵐ x ∂volume.restrict (Set.Ico (0:ℝ) (2*Real.pi)),
        g x = s * (f x - (∫ y in E, f y)/(2*Real.pi*α))) ∧
      (∀ x ∈ Set.Ioo (-Real.pi) Real.pi, g (x+β) = u |x|) ∧
      StrictAntiOn u (Set.Icc (0:ℝ) Real.pi) ∧
      SunArcEquations (a-b) a τ (Real.pi / steklovEig 1 E) u z

theorem sun_arc_data_of_axis (h : SunFirstAxisLaw) : SunFirstArcData := by
  intro α ha E hE hmin
  obtain ⟨f, q, hf⟩ := sun_optimal_trace ha hE hmin
  obtain ⟨a,b,β,τ,s,g,u,z,hq,hs,hg,hcent,haxis,hmono,he⟩ := h α ha E hE hmin f q hf
  have hc : ∀ᵐ x ∂volume.restrict (Set.Ico (0:ℝ) (2*Real.pi)),
      (τ^2 < g x ^ 2 → x ∈ E) ∧ (g x ^ 2 < τ^2 → x ∉ E) := by
    filter_upwards [hcent, hf.threshold] with x hx hx'
    rw [hx, mul_pow, hs, one_mul, ← hq]
    exact hx'
  have hab : a + b < Real.pi := by linarith only [he.separated]
  have hb : 0 < b := by linarith only [he.width]
  have hr : u (Real.pi-b) = -τ := by
    rw [show Real.pi-b = sunR (a-b) a by unfold sunR; ring]
    exact he.right
  have hw := sun_axis_moments hE.1 hE.2.1 (he.order.trans_lt he.width) hb hab
    he.threshold hmono he.left hr (sun_axis_cut hg haxis hc)
  exact ⟨a,b,β,τ,u,z,hw,he⟩

theorem sun_profiles_of_axis (h : SunFirstAxisLaw) : SunFirstProfiles :=
  sun_profiles_of_arc_data (sun_arc_data_of_axis h)

theorem target_of_sun_axis (h : SunFirstAxisLaw) :
    OMA.S_disk_minimization_conjecture_odd_stecklov_neumann.Goal :=
  target_of_first_profiles (sun_profiles_of_axis h)

#check sun_profiles_of_axis
#check target_of_sun_axis
#print axioms sun_arc_data_of_axis
#print axioms sun_profiles_of_axis
#print axioms target_of_sun_axis

#print axioms SunArcMoments.length
#print axioms SunArcEquations.slope_memLp
#print axioms sun_axis_moments
#print axioms sun_half_le_first
#print axioms sun_full_of_first_profiles


/-! ## The axis and two active windows of a minimizing first trace -/

theorem sun_first_dual {α : ℝ} (ha : α ∈ Set.Ioo (0:ℝ) 1) {E : Set ℝ}
    (hE : Admissible α E)
    (hmin : ∀ Γ, Admissible α Γ → steklovEig 1 E ≤ steklovEig 1 Γ) :
    SunDualBound α (Real.pi / steklovEig 1 E) := by
  have hm := mul_pos Real.two_pi_pos ha.1
  have hl : 0 < steklovEig 1 E :=
    (show (0:ℝ) < 1/2 by norm_num).trans_le (sun_half_le_first hE.1 hE.2.1 hm hE.2.2)
  intro Γ hs he hv g hg hmean hu
  have hv' : 0 < volume Γ := by rw [hv]; exact ENNReal.ofReal_pos.mpr hm
  exact sun_dual_abel hs hg (div_pos Real.pi_pos hl)
    (sun_dual_trial hs he hv' hl (hmin Γ ⟨hs, he, hv⟩) hg hmean hu)

theorem SunOptimalTrace.windows {α : ℝ} {E : Set ℝ} {f : ℝ → ℝ} {q : ℝ}
    (hf : SunOptimalTrace α E f q) (ha : α ∈ Set.Ioo (0:ℝ) 1) (hE : Admissible α E)
    (hmin : ∀ Γ, Admissible α Γ → steklovEig 1 E ≤ steklovEig 1 Γ) :
    ∃ a b β τ s c : ℝ, ∃ g : ℝ → ℝ, q = τ^2 ∧ s^2 = 1 ∧
      (∀ᵐ x ∂volume.restrict (Set.Ico (0:ℝ) (2*Real.pi)),
        g x = s * (f x - (∫ y in E, f y)/(2*Real.pi*α))) ∧
      SunAxisArcs E a b β τ g ∧
      SunAxisProfile a b τ (Real.pi / steklovEig 1 E) c (fun x => g (x+β)) := by
  obtain ⟨c, g, hg, hfg⟩ :=
    hf.limit.centered (mul_pos Real.two_pi_pos ha.1) hE.1 hE.2.1 hE.2.2 hf.unit
  obtain ⟨β, heven, hanti⟩ :=
    hg.axis_of_dual (sun_first_dual ha hE hmin) ha.1 hE.1 hE.2.1 hE.2.2
  have hc : ∀ᵐ x ∂volume.restrict (Set.Ico (0:ℝ) (2*Real.pi)),
      (q < g x ^ 2 → x ∈ E) ∧ (g x ^ 2 < q → x ∉ E) := by
    filter_upwards [hfg, hf.threshold] with x hx hx'
    rw [hx]
    exact hx'
  obtain ⟨hq, a, b, γ, s, hs, hw⟩ := sun_axis_ordered hE.1 hE.2.1 hE.2.2 ha
    hg.continuous hg.periodic heven hanti hg.mean hg.unit hc
  refine ⟨a, b, γ, Real.sqrt q, s, s*c, fun x => s*g x, (Real.sq_sqrt hq.le).symm,
    hs, ?_, hw, hg.axis_profile hE.1 hw⟩
  exact hfg.mono fun x hx => congrArg (s * ·) hx

#print axioms sun_first_dual
#print axioms SunOptimalTrace.windows

theorem sun_first_axis_law : SunFirstAxisLaw := by
  intro α ha E hE hmin f q hf
  obtain ⟨a,b,β,τ,s,c,g,hq,hs,hfg,hw,hp⟩ := hf.windows ha hE hmin
  obtain ⟨z, he⟩ := hp.toArcEquations
  refine ⟨a,b,β,τ,s,g,fun x => g (x+β),z,hq,hs,hw.periodic,hfg,?_,hw.monotone,he⟩
  intro x _
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx]
    exact (hw.axis x).symm

theorem sun_first_arc_data : SunFirstArcData :=
  sun_arc_data_of_axis sun_first_axis_law

theorem sun_first_profiles : SunFirstProfiles :=
  sun_profiles_of_arc_data sun_first_arc_data

theorem sun_first_full : CX_SUN_1_FULL :=
  sun_full_of_first_profiles sun_first_profiles

theorem disk_minimization_odd :
    OMA.S_disk_minimization_conjecture_odd_stecklov_neumann.Goal :=
  target_of_sun_full sun_first_full

#check sun_first_axis_law
#check sun_first_arc_data
#check sun_first_profiles
#check sun_first_full
#check disk_minimization_odd
#print axioms SunTraceLimit.potential
#print axioms SunTraceLimit.centered
#print axioms SunCentered.axis_of_dual
#print axioms SunAxisArcs.kernel
#print axioms SunAxisProfile.toArcEquations
#print axioms sun_first_axis_law
#print axioms sun_first_arc_data
#print axioms sun_first_profiles
#print axioms sun_first_full
#print axioms disk_minimization_odd

end SteklovOdd

namespace OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

open BigOperators MeasureTheory

/-- Left to Solve, odd disk minimization. The telescope is the one
from the statement by @TurtlesMaster1 at cd4476e06abe2d40772036019a0513e6e0d4b63c.
See LICENSE-OMA and NOTICE-OMA. -/
theorem main :
    ∀ (k : ℕ), 3 ≤ k → Odd k →
      ∀ (α : ℝ), 0 < α → α < 1 →
        ∀ (Γ : Set ℝ),
          Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) →
          MeasurableSet Γ →
          volume Γ = ENNReal.ofReal (2 * Real.pi * α) →
          steklovEig k (symArcs α (k + 1)) ≤ steklovEig k Γ ∧
          (steklovEig k Γ = steklovEig k (symArcs α (k + 1)) →
            ∃ ϕ : ℝ,
              volume (Γ \ rotSet ϕ (symArcs α (k + 1))) = 0 ∧
              volume (rotSet ϕ (symArcs α (k + 1)) \ Γ) = 0) :=
  SteklovOdd.disk_minimization_odd

#check main
#print axioms main

end OMA.S_disk_minimization_conjecture_odd_stecklov_neumann
