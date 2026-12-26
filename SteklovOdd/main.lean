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
The second is a separate open equality-case condition at higher odd indices.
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
moment bound in frequency k+1. This is an open hypothesis. -/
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

end SteklovOdd
