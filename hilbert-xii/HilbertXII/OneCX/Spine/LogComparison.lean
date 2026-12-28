import Mathlib

/-! BX84, finite comparison in independent unit coordinates.
The number-field step supplies the finite list and a proof that it contains
a presentation of the measured leading coefficient. The conjecture is
used for uniqueness and termination. A successful rational test is sound
without the conjecture. -/

namespace HilbertXII.RayIdentification

open Filter
open scoped Topology BigOperators

variable {n : ℕ}

/-- Positive real algebraic units with no nontrivial multiplicative relation. -/
structure IndependentLogUnits (β : Fin n → ℝ) : Prop where
  positive : ∀ i, 0 < β i
  integral : ∀ i, IsIntegral ℤ (β i)
  integral_inv : ∀ i, IsIntegral ℤ ((β i)⁻¹)
  independent : ∀ a : Fin n → ℤ, (∏ i, β i ^ a i) = 1 → ∀ i, a i = 0

/-- Rational homogeneous tensors are evaluated on real logarithms. -/
noncomputable def logValue (β : Fin n → ℝ) :
    MvPolynomial (Fin n) ℚ →ₐ[ℚ] ℝ :=
  MvPolynomial.aeval (fun i => Real.log (β i))

/-- Equation (66). The quantifier is over individual homogeneous degrees. -/
def CX_H12_LOG : Prop :=
  ∀ (m : ℕ) (β : Fin m → ℝ), IndependentLogUnits β →
    ∀ (d : ℕ) (P : MvPolynomial (Fin m) ℚ),
      P.IsHomogeneous d → logValue β P = 0 → P = 0

theorem homogeneous_log_injective (cx : CX_H12_LOG) {β : Fin n → ℝ}
    (hu : IndependentLogUnits β) {d : ℕ} {P Q : MvPolynomial (Fin n) ℚ}
    (hp : P.IsHomogeneous d) (hq : Q.IsHomogeneous d)
    (he : logValue β P = logValue β Q) : P = Q := by
  apply sub_eq_zero.mp
  apply cx n β hu d (P - Q) (hp.sub hq)
  rw [map_sub, he, sub_self]

/-- Joint presentations after passage to independent coordinates.
Repeated presentations of the same polynomial occupy one entry. -/
structure LogComparison (n : ℕ) where
  units : Fin n → ℝ
  independent : IndependentLogUnits units
  degree : ℕ
  candidates : Finset (MvPolynomial (Fin n) ℚ)
  homogeneous : ∀ P ∈ candidates, P.IsHomogeneous degree
  Z : ℝ
  represented : ∃ P ∈ candidates, logValue units P = Z

/-- Equation (136). Enumerate the Cartesian product of the per-block
lists, then identify equal formal products. Only one measured number Z
occurs in the input. The witness for the true product occurs in a proof. -/
noncomputable def LogComparison.ofBlocks {I : Type*} [Fintype I]
    (β : Fin n → ℝ) (hu : IndependentLogUnits β) (Z : ℝ)
    (B : I → Finset (MvPolynomial (Fin n) ℚ)) (d : I → ℕ)
    (hd : ∀ i, ∀ P ∈ B i, P.IsHomogeneous (d i))
    (hZ : ∃ f : (∀ i, {P // P ∈ B i}), (∏ i, logValue β (f i).val) = Z) :
    LogComparison n := by
  classical
  let combine : (∀ i, {P // P ∈ B i}) → MvPolynomial (Fin n) ℚ :=
    fun f => ∏ i, (f i).val
  refine ⟨β, hu, ∑ i, d i, Finset.univ.image combine, ?_, Z, ?_⟩
  · intro P hp
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hp
    exact MvPolynomial.IsHomogeneous.prod Finset.univ (fun i => (f i).val) d
      (fun i _ => hd i _ (f i).property)
  · obtain ⟨f, hf⟩ := hZ
    refine ⟨combine f, Finset.mem_image.mpr ⟨f, Finset.mem_univ _, rfl⟩, ?_⟩
    unfold combine
    rw [map_prod]
    exact hf

/-- Equality of evaluated values is used only in the mathematical specification. -/
def LogComparison.Fits (T : LogComparison n) (P : MvPolynomial (Fin n) ℚ) : Prop :=
  P ∈ T.candidates ∧ logValue T.units P = T.Z

theorem LogComparison.identify (T : LogComparison n) (cx : CX_H12_LOG) :
    ∃! P, T.Fits P := by
  obtain ⟨P, hp, he⟩ := T.represented
  refine ⟨P, ⟨hp, he⟩, ?_⟩
  intro Q hQ
  exact homogeneous_log_injective cx T.independent (T.homogeneous Q hQ.1)
    (T.homogeneous P hp) (hQ.2.trans he.symm)

private theorem finite_log_gap {I : Type*} (s : Finset I) (f : I → ℝ) (z : ℝ) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ i ∈ s, |f i - z| ≤ (δ : ℝ) → f i = z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨q, hq, hs⟩ := ih
    by_cases h : f a = z
    · refine ⟨q, hq, ?_⟩
      intro i hi hiq
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact h
      · exact hs i his hiq
    · have hpos : 0 < |f a - z| := abs_pos.mpr (sub_ne_zero.mpr h)
      have hr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      obtain ⟨r, hr0, hr1⟩ := exists_rat_btwn (lt_min hpos hr)
      refine ⟨r, by exact_mod_cast hr0, ?_⟩
      intro i hi hir
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact False.elim ((not_le_of_gt (hr1.trans_le (min_le_left _ _))) hir)
      · exact hs i his (hir.trans (hr1.le.trans (min_le_right _ _)))

/-- The gap to different numerical values needs no transcendence input. -/
theorem LogComparison.value_gap (T : LogComparison n) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ P ∈ T.candidates,
      |logValue T.units P - T.Z| ≤ (δ : ℝ) → T.Fits P := by
  obtain ⟨δ, hd, hg⟩ := finite_log_gap T.candidates (logValue T.units) T.Z
  exact ⟨δ, hd, fun P hp he => ⟨hp, hg P hp he⟩⟩

/-- One positive rational radius recovers a single formal tensor. -/
theorem LogComparison.separate (T : LogComparison n) (cx : CX_H12_LOG) :
    ∃ P, T.Fits P ∧ ∃ δ : ℚ, 0 < δ ∧ ∀ Q ∈ T.candidates,
      |logValue T.units Q - T.Z| ≤ (δ : ℝ) → Q = P := by
  obtain ⟨P, hp, hu⟩ := T.identify cx
  obtain ⟨δ, hd, hg⟩ := T.value_gap
  exact ⟨P, hp, δ, hd, fun Q hQ he => hu Q (hg Q hQ he)⟩

/-- Keep candidates whose rational interval intersects the measured interval.
This filter uses only rational comparisons. -/
def LogComparison.survivors (T : LogComparison n) (r z : ℚ)
    (c : MvPolynomial (Fin n) ℚ → ℚ) : Finset (MvPolynomial (Fin n) ℚ) :=
  T.candidates.filter fun P => |c P - z| ≤ 2 * r

/-- Certified error bounds for the common stage. -/
def LogComparison.Encloses (T : LogComparison n) (r z : ℚ)
    (c : MvPolynomial (Fin n) ℚ → ℚ) : Prop :=
  |T.Z - (z : ℝ)| ≤ (r : ℝ) ∧
  ∀ P ∈ T.candidates, |logValue T.units P - (c P : ℝ)| ≤ (r : ℝ)

theorem LogComparison.fits_survives (T : LogComparison n) {r z : ℚ}
    {c : MvPolynomial (Fin n) ℚ → ℚ} (hb : T.Encloses r z c)
    {P : MvPolynomial (Fin n) ℚ} (hp : T.Fits P) :
    P ∈ T.survivors r z c := by
  refine Finset.mem_filter.mpr ⟨hp.1, ?_⟩
  have h := hb.2 P hp.1
  rw [hp.2, abs_sub_comm] at h
  have he : |(c P : ℝ) - (z : ℝ)| ≤ 2 * (r : ℝ) := by
    linarith only [h, hb.1, abs_sub_le (c P : ℝ) T.Z (z : ℝ)]
  exact abs_le.mpr ⟨by exact_mod_cast (abs_le.mp he).1, by exact_mod_cast (abs_le.mp he).2⟩

/-- Unconditional soundness even at an early stopping stage. -/
theorem LogComparison.stop_sound (T : LogComparison n) {r z : ℚ}
    {c : MvPolynomial (Fin n) ℚ → ℚ} (hb : T.Encloses r z c)
    {P : MvPolynomial (Fin n) ℚ} (hs : T.survivors r z c = {P}) :
    T.Fits P ∧ ∀ Q, T.Fits Q → Q = P := by
  have hu : ∀ Q, T.Fits Q → Q = P := by
    intro Q hQ
    have hm := T.fits_survives hb hQ
    rw [hs] at hm
    exact Finset.mem_singleton.mp hm
  obtain ⟨Q, hQ, hZ⟩ := T.represented
  have hf : T.Fits Q := ⟨hQ, hZ⟩
  refine ⟨?_, hu⟩
  rw [← hu Q hf]
  exact hf

/-- Under (66), any sequence of certified shrinking enclosures eventually
returns exactly the same singleton at every stage. -/
theorem LogComparison.eventually_singleton (T : LogComparison n) (cx : CX_H12_LOG)
    (r z : ℕ → ℚ) (c : ℕ → MvPolynomial (Fin n) ℚ → ℚ)
    (hlim : Tendsto (fun j => (r j : ℝ)) atTop (𝓝 0))
    (hb : ∀ j, T.Encloses (r j) (z j) (c j)) :
    ∃ P, T.Fits P ∧ ∀ᶠ j in atTop, T.survivors (r j) (z j) (c j) = {P} := by
  obtain ⟨P, hp, δ, hd, hg⟩ := T.separate cx
  have hd' : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hd
  refine ⟨P, hp, ?_⟩
  have hsmall : ∀ᶠ j in atTop, (r j : ℝ) < (δ : ℝ) / 4 :=
    (tendsto_order.1 hlim).2 _ (div_pos hd' (by norm_num))
  filter_upwards [hsmall] with j hj
  ext Q
  rw [Finset.mem_singleton]
  constructor
  · intro hm
    unfold LogComparison.survivors at hm
    obtain ⟨hQ, ht⟩ := Finset.mem_filter.mp hm
    apply hg Q hQ
    have ht' : |(c j Q : ℝ) - (z j : ℝ)| ≤ 2 * (r j : ℝ) :=
      abs_le.mpr ⟨by exact_mod_cast (abs_le.mp ht).1, by exact_mod_cast (abs_le.mp ht).2⟩
    have hz := (hb j).1
    rw [abs_sub_comm] at hz
    linarith only [hj, ht', hz, (hb j).2 Q hQ,
      abs_sub_le (logValue T.units Q) (c j Q : ℝ) T.Z,
      abs_sub_le (c j Q : ℝ) (z j : ℝ) T.Z]
  · intro he
    subst Q
    exact T.fits_survives (hb j) hp

end HilbertXII.RayIdentification
