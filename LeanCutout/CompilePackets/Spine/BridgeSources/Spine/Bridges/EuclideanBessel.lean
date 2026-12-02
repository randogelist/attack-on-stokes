import Spine.Bridges.EuclideanSobolev

/-! Spectral coordinates of the physical tempered Bessel potential at each real order. -/
namespace AttackOnStokes.Bridges.EuclideanSobolev
open MeasureTheory Set Filter FourierTransform SchwartzMap TemperedDistribution
open scoped ENNReal Topology SchwartzMap FourierTransform Real ContDiff BigOperators ComplexConjugate LineDeriv TemperedDistribution
noncomputable section
variable {d : ℕ}

/-- The calibrated Bessel symbol in cycle frequency, including nonintegral orders. -/
def symbol (s : ℝ) (k : Space d) : ℂ := (weight k ^ (s / 2) : ℝ)

theorem weight_pos (k : Space d) : 0 < weight k := by unfold weight; positivity

theorem symbol_growth (s : ℝ) : (symbol (d:=d) s).HasTemperateGrowth := by
  let L : Space d →L[ℝ] Space d := (2 * π) • ContinuousLinearMap.id ℝ _
  have h := (Function.hasTemperateGrowth_one_add_norm_sq_rpow (Space d) (s / 2)).comp L.hasTemperateGrowth
  have he : (fun k : Space d => (1 + ‖L k‖ ^ 2) ^ (s / 2)) = (fun k => weight k ^ (s / 2)) := by
    funext k; congr 1
    simp [L,weight,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2 * π)]
    ring
  change (fun k : Space d => Complex.ofReal (weight k ^ (s / 2))).HasTemperateGrowth
  apply Complex.ofRealCLM.hasTemperateGrowth.comp
  exact (congrArg Function.HasTemperateGrowth he).mp h

theorem symbol_add (s t : ℝ) (k : Space d) : symbol s k * symbol t k = symbol (s+t) k := by
  unfold symbol
  rw [← Complex.ofReal_mul,← Real.rpow_add (weight_pos k)]
  congr 2; ring

def multiply (s : ℝ) : 𝓢'(Space d, ℂ) →L[ℂ] 𝓢'(Space d, ℂ) :=
  TemperedDistribution.smulLeftCLM ℂ (symbol s)

theorem multiply_combine (s t : ℝ) (u : 𝓢'(Space d, ℂ)) :
    multiply s (multiply t u) = multiply (t+s) u := by
  unfold multiply
  rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (symbol_growth t) (symbol_growth s)]
  congr 2; funext k; exact symbol_add _ _ _

@[simp] theorem multiply_zero (u : 𝓢'(Space d, ℂ)) : multiply 0 u = u := by
  have h : symbol (d:=d) 0 = fun _ => 1 := by funext k; simp [symbol]
  unfold multiply; rw [h,TemperedDistribution.smulLeftCLM_const,one_smul]

/-- At each real order s, normalized frequency L² gives a physical tempered distribution. -/
def potentialInverse (s : ℝ) (b : Scalar d) : 𝓢'(Space d, ℂ) := 𝓕⁻ (multiply (-s) (dist b))

def finiteEnergy (s : ℝ) (u : 𝓢'(Space d, ℂ)) : Prop :=
  ∃ v : Scalar d, 𝓕⁻ (multiply s (𝓕 u)) = dist v

theorem potential_coordinates (s : ℝ) (b : Scalar d) : multiply s (𝓕 (potentialInverse s b)) = dist b := by
  unfold potentialInverse
  simp only [fourier_fourierInv_eq,multiply_combine,neg_add_cancel,multiply_zero]

theorem potential_equiv (s : ℝ) :
    Set.BijOn (potentialInverse (d:=d) s) Set.univ {u | finiteEnergy s u} := by
  have inj : Function.Injective (Lp.toTemperedDistributionCLM ℂ (volume : Measure (Space d)) 2) :=
    LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
  refine ⟨?_,?_,?_⟩
  · intro b _; exact ⟨𝓕⁻ b,by rw [potential_coordinates]; exact Lp.fourierInv_toTemperedDistribution_eq _⟩
  · intro b _ c _ e
    apply inj
    change dist b = dist c
    simpa only [potential_coordinates] using congrArg (fun u => multiply s (𝓕 u)) e
  · intro u hu
    obtain ⟨v,hv⟩ := hu
    refine ⟨𝓕 v,Set.mem_univ _,?_⟩
    have e := congrArg (fun z : 𝓢'(Space d,ℂ) => 𝓕 z) hv
    simp only [fourier_fourierInv_eq,Lp.fourier_toTemperedDistribution_eq] at e
    change multiply s (𝓕 u) = dist (𝓕 v) at e
    unfold potentialInverse
    rw [← e,multiply_combine,add_neg_cancel,multiply_zero,fourierInv_fourier_eq]

def conjugateTest (φ : 𝓢(Space d,ℂ)) : 𝓢(Space d,ℂ) := φ.postcompCLM Complex.conjCLE.toContinuousLinearMap

def hermitianTest (φ : 𝓢(Space d,ℂ)) : 𝓢(Space d,ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E:=Space d)) (conjugateTest φ)

def RealDistribution (u : 𝓢'(Space d,ℂ)) : Prop := ∀ φ, u (conjugateTest φ) = conj (u φ)

def HermitianDistribution (u : 𝓢'(Space d,ℂ)) : Prop := ∀ φ, u (hermitianTest φ) = conj (u φ)

theorem inverse_conjugateTest (φ : 𝓢(Space d,ℂ)) : 𝓕⁻ (conjugateTest φ) = hermitianTest (𝓕⁻ φ) := by
  ext1 k
  change (𝓕 (conjugateTest φ) : 𝓢(Space d,ℂ)) (-k) = conj ((𝓕 φ : 𝓢(Space d,ℂ)) (-(-k)))
  change (∫ x, Real.fourierChar (-inner ℝ x (-k)) • conj (φ x)) = conj (∫ x, Real.fourierChar (-inner ℝ x (-(-k))) • φ x)
  rw [← integral_conj]
  apply integral_congr_ae; filter_upwards with x
  simp [Circle.smul_def,Circle.starRingEnd_addChar]

theorem real_inverse_iff (u : 𝓢'(Space d,ℂ)) : RealDistribution (𝓕⁻ u) ↔ HermitianDistribution u := by
  constructor
  · intro h φ
    have H := h (𝓕 φ)
    change u (𝓕⁻ (conjugateTest (𝓕 φ))) = conj (u (𝓕⁻ (𝓕 φ))) at H
    simpa only [inverse_conjugateTest,fourierInv_fourier_eq] using H
  · intro h φ
    change u (𝓕⁻ (conjugateTest φ)) = conj (u (𝓕⁻ φ))
    rw [inverse_conjugateTest]; exact h _

theorem real_regular_iff (a : Scalar d) : RealDistribution (dist a) ↔ ∀ᵐ x, conj (a x) = a x := by
  have H (φ : 𝓢(Space d,ℂ)) : dist (conjugate d a) (conjugateTest φ) = conj (dist a φ) := by
    rw [Lp.toTemperedDistribution_apply,Lp.toTemperedDistribution_apply,← integral_conj]
    apply integral_congr_ae
    filter_upwards [conjugate_ae a] with k hk
    change conj (φ k) * ((conjugate d a) k) = conj (φ k * a k)
    rw [hk,map_mul]
  have hφ (φ : 𝓢(Space d,ℂ)) : conjugateTest (conjugateTest φ) = φ := by
    ext1 x; exact star_star _
  have inj : Function.Injective (Lp.toTemperedDistributionCLM ℂ (volume : Measure (Space d)) 2) :=
    LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
  constructor
  · intro h
    have hh : conjugate d a = a := by
      apply inj
      change dist (conjugate d a) = dist a
      ext1 φ
      have hh := (H (conjugateTest φ)).trans (h (conjugateTest φ)).symm
      simpa only [hφ] using hh
    have hae := conjugate_ae a; rw [hh] at hae; exact hae.symm
  · intro h φ
    have hh : conjugate d a = a := Lp.ext ((conjugate_ae a).trans h)
    have hhφ := H φ; rw [hh] at hhφ; exact hhφ

theorem multiplier_hermitian (s : ℝ) (u : 𝓢'(Space d,ℂ)) (h : HermitianDistribution u) :
    HermitianDistribution (multiply s u) := by
  intro φ
  have c : SchwartzMap.smulLeftCLM ℂ (symbol s) (hermitianTest φ) =
      hermitianTest (SchwartzMap.smulLeftCLM ℂ (symbol s) φ) := by
    ext1 k
    change (SchwartzMap.smulLeftCLM ℂ (symbol s) (hermitianTest φ)) k = conj ((SchwartzMap.smulLeftCLM ℂ (symbol s) φ) (-k))
    simp [symbol_growth,hermitianTest,conjugateTest,SchwartzMap.postcompCLM_apply,symbol,weight]
  change u (SchwartzMap.smulLeftCLM ℂ (symbol s) (hermitianTest φ)) = _
  rw [c]; exact h _

theorem physical_reality (s : ℝ) (b : Scalar d) :
    RealDistribution (potentialInverse s b) ↔ ∀ᵐ k, conj (b (-k)) = b k := by
  have e : HermitianDistribution (multiply (-s) (dist b)) ↔ HermitianDistribution (dist b) := by
    refine ⟨?_,multiplier_hermitian _ _⟩
    intro h
    simpa only [multiply_combine,neg_add_cancel,multiply_zero] using multiplier_hermitian s _ h
  change RealDistribution (𝓕⁻ (multiply (-s) (dist b))) ↔ _
  rw [real_inverse_iff,e,← real_inverse_iff]
  rw [show 𝓕⁻ (dist b) = dist (𝓕⁻ b) from Lp.fourierInv_toTemperedDistribution_eq _,real_regular_iff, real_iff_hermitian, fourier_fourierInv_eq]


#print axioms physical_reality

end
end AttackOnStokes.Bridges.EuclideanSobolev
