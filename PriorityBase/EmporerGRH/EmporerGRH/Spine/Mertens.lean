import EmporerGRH.Spine.Compact

/-! BX35 for the actual arithmetic coefficients. The exponent limit and
the two branches of the logarithmic law are distinct, explicit inputs.
The binary location tape does not occur in this module. -/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.HerglotzDynamics.Cross.Next.Dirichlet
open Filter Topology
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

def mobiusTape (n : ℕ) : ℂ :=
  if n = 0 then 0 else (ArithmeticFunction.moebius n : ℂ) * χ n

def directEnergy : ℕ → ℝ := sampleEnergy (mobiusTape χ)

def stripRoot (z : ℂ) : Prop := 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0

def abscissa : ℝ := sSup (insert (1/2 : ℝ) (Complex.re '' {z | stripRoot χ z}))

theorem strip_line : Line (stripRoot χ) := by
  rintro z ⟨hl,hu,hz⟩
  exact _root_.LFunction_eq_zero_re q χ z hl hu hz

theorem abscissa_eq : abscissa χ = 1/2 := by
  have he : insert (1/2 : ℝ) (Complex.re '' {z | stripRoot χ z}) = {1/2} := by
    ext x
    constructor
    · rintro (he | ⟨z,hz,rfl⟩)
      · exact he
      · exact strip_line χ z hz
    · intro he
      exact Or.inl he
  rw [abscissa, he, csSup_singleton]

def exponentRatio (X : ℕ) : ℝ :=
  Real.log (1 + directEnergy χ X) / Real.log (X : ℝ)

/-- The input is (77). GRH discharges the right-hand side. -/
theorem exponent_zero
    (law : Tendsto (exponentRatio χ) atTop (𝓝 (2 * abscissa χ - 1))) :
    Tendsto (exponentRatio χ) atTop (𝓝 0) := by
  rw [abscissa_eq] at law
  norm_num at law
  exact law

def simpleStrip : Prop := ∀ z, stripRoot χ z → deriv χ.LFunction z ≠ 0

def residueWeight (ρ : {z : ℂ // stripRoot χ z}) : ℝ :=
  (‖ρ.val * deriv χ.LFunction ρ.val‖ ^ 2)⁻¹

/-- A bounded subsequence at arbitrarily large integer cutoffs. -/
def cofinalBound : Prop := ∃ B : ℝ, ∀ N : ℕ, ∃ X ≥ N, logRatio (directEnergy χ) X ≤ B

/-- Keep nonzero derivatives separate. An inverse at zero in Lean
cannot by itself detect multiple zeros. -/
def residueCondition : Prop := simpleStrip χ ∧ Summable (residueWeight χ)

/-- Both directions of the analytic alternative (42) are hypotheses.
This theorem removes the location conjunct and identifies the rational
tail test, a cofinal bound, and the precise strict cuts of the limit. -/
theorem direct_log_equivalence
    (finite : Line (stripRoot χ) ∧ residueCondition χ →
      Tendsto (logRatio (directEnergy χ)) atTop (𝓝 (∑' ρ, residueWeight χ ρ)))
    (diverges : ¬ (Line (stripRoot χ) ∧ residueCondition χ) →
      Tendsto (logRatio (directEnergy χ)) atTop atTop) :
    (cofinalBound χ ↔ residueCondition χ) ∧
    (logBound (directEnergy χ) ↔ residueCondition χ) ∧
    (∀ a, logCut (directEnergy χ) a ↔
      residueCondition χ ∧ (∑' ρ, residueWeight χ ρ) < a) := by
  have hline := strip_line χ
  have iffBound : logBound (directEnergy χ) ↔ residueCondition χ := by
    have H := logBound_iff_of_dichotomy (directEnergy χ) (Line (stripRoot χ))
      (simpleStrip χ) (Summable (residueWeight χ)) (∑' ρ, residueWeight χ ρ) finite diverges
    exact H.trans ⟨fun h => h.2, fun h => ⟨hline,h⟩⟩
  refine ⟨?_,iffBound,?_⟩
  · constructor
    · rintro ⟨B,hB⟩
      by_contra hn
      have hd := diverges (fun h => hn h.2)
      obtain ⟨N,hN⟩ := eventually_atTop.mp (hd.eventually (eventually_gt_atTop B))
      obtain ⟨X,hX,hle⟩ := hB N
      exact hle.not_gt (hN X hX)
    · intro h
      obtain ⟨B,hB⟩ := ((logBound_iff_bounded _).mp (iffBound.mpr h)).eventually_le
      obtain ⟨k,hk⟩ := eventually_atTop.mp hB
      exact ⟨B,fun N => ⟨max N k, le_max_left _ _, hk _ (le_max_right _ _)⟩⟩
  · intro a
    constructor
    · intro h
      have hr := iffBound.mp (logCut_implies_bound h)
      exact ⟨hr,(sampleEnergy_cut (mobiusTape χ) (finite ⟨hline,hr⟩) a).mp h⟩
    · rintro ⟨hr,h⟩
      exact (sampleEnergy_cut (mobiusTape χ) (finite ⟨hline,hr⟩) a).mpr h

#print axioms strip_line
#print axioms abscissa_eq
#print axioms exponent_zero
#print axioms direct_log_equivalence

end EmporerAllDimensions.HerglotzDynamics.Cross.Next.Dirichlet
end
