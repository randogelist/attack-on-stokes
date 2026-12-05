import GoldbachConjecture.QuarterScaleReceiving

set_option autoImplicit false
noncomputable section

namespace GoldbachConjecture.UnifiedSpectralCertificate

open QuarterScaleArithmetic QuarterScaleReceiving LanglandsAssembly

/-- Literal Dirichlet objects; nonprimitive tags have no marked zeros. -/
structure DirichletObject where
  modulus : ℕ
  nonzero : modulus ≠ 0
  character : DirichletCharacter ℂ modulus

def dirichletZero (D : DirichletObject) (ρ : ℂ) : Prop :=
  letI : NeZero D.modulus := ⟨D.nonzero⟩
  D.character.IsPrimitive ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
    DirichletCharacter.LFunction D.character ρ = 0

/-- Canonical covering extension preserving every original marked zero. -/
def coveredFamily (U : UniversalCompletedLFamily) : UniversalCompletedLFamily where
  Object := U.Object ⊕ DirichletObject
  nontrivialZero := fun L ρ =>
    match L with
    | .inl A => U.nontrivialZero A ρ
    | .inr D => dirichletZero D ρ

theorem coveredCoverage (U : UniversalCompletedLFamily) :
    DirichletCoverage (coveredFamily U) := by
  intro q _ χ hp
  refine ⟨Sum.inr ⟨q, NeZero.ne q, χ⟩, ?_⟩
  intro ρ h0 h1 hz
  exact ⟨hp, h0, h1, hz⟩

theorem coveredRH_iff (U : UniversalCompletedLFamily) :
    UNIVERSAL_RH_PLUS (coveredFamily U) ↔
      UNIVERSAL_RH_PLUS U ∧ PoissonLelong.PrimitiveDirichletGRH := by
  constructor
  · intro h
    exact ⟨fun L ρ hz => h (Sum.inl L) ρ hz,
      primitiveGRH_of_universal (coveredCoverage U) h⟩
  · rintro ⟨hu, hd⟩
    intro L ρ hz
    change U.Object ⊕ DirichletObject at L
    cases L with
    | inl A => exact hu A ρ hz
    | inr D =>
      letI : NeZero D.modulus := ⟨D.nonzero⟩
      change D.character.IsPrimitive ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
        DirichletCharacter.LFunction D.character ρ = 0 at hz
      exact hd D.modulus D.character hz.1 ρ hz.2.1 hz.2.2.1 hz.2.2.2

/-- The extra none probe is the zero-defect arithmetic test point. -/
abbrev ZeroProbe (U : UniversalCompletedLFamily) :=
  Option (Σ L : (coveredFamily U).Object,
    {ρ : ℂ // (coveredFamily U).nontrivialZero L ρ})

def zeroDefect (U : UniversalCompletedLFamily) : ZeroProbe U → ℝ
  | none => 0
  | some z => (z.2.1.re - (1 : ℝ) / 2)^2

/-- Unnormalized common spectral form, equivalent to division by
1+|predictedTotal N| in the manuscript. -/
def jointSlack (U : UniversalCompletedLFamily) (η c : ℝ)
    (N : ℕ) (z : ZeroProbe U) : ℝ :=
  predictedTotal N - c * (N : ℝ)^((3 : ℝ) / 4 + η) -
    (N : ℝ) * (1 + |predictedTotal N|) * zeroDefect U z

/-- Single joint spectral-arithmetic positivity condition. No inhabitant. -/
def GOLDBACH_UNIFIED_SPECTRAL_CERTIFICATE (U : UniversalCompletedLFamily) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ c : ℝ, 0 < c ∧ ∃ X : ℕ,
    ∀ N : ℕ, 4 ≤ N → 2 ∣ N → X ≤ N →
      ∀ z : ZeroProbe U, 0 ≤ jointSlack U η c N z

/-- One square-root/Gram witness on the common index set. -/
def GOLDBACH_UNIFIED_GRAM_CONSTRUCTION (U : UniversalCompletedLFamily) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ c : ℝ, 0 < c ∧ ∃ X : ℕ,
    ∃ B : ℕ → ZeroProbe U → ℝ,
      ∀ N : ℕ, 4 ≤ N → 2 ∣ N → X ≤ N →
        ∀ z : ZeroProbe U, B N z ^ 2 = jointSlack U η c N z

theorem gram_iff_spectral (U : UniversalCompletedLFamily) :
    GOLDBACH_UNIFIED_GRAM_CONSTRUCTION U ↔
      GOLDBACH_UNIFIED_SPECTRAL_CERTIFICATE U := by
  constructor
  · rintro ⟨η, hη, c, hc, X, B, hB⟩
    refine ⟨η, hη, c, hc, X, ?_⟩
    intro N h4 he hNX z
    rw [← hB N h4 he hNX z]
    exact sq_nonneg _
  · rintro ⟨η, hη, c, hc, X, h⟩
    refine ⟨η, hη, c, hc, X, fun N z => Real.sqrt (jointSlack U η c N z), ?_⟩
    intro N h4 he hNX z
    exact Real.sq_sqrt (h N h4 he hNX z)

/-- Equivalence of conditions, not an unconditional proof of either. -/
theorem spectral_iff_coveredRH_and_margin (U : UniversalCompletedLFamily) :
    GOLDBACH_UNIFIED_SPECTRAL_CERTIFICATE U ↔
      UNIVERSAL_RH_PLUS (coveredFamily U) ∧
        GOLDBACH_QUARTER_SCALE_MINOR_ARC_MARGIN := by
  constructor
  · rintro ⟨η, hη, c, hc, X, h⟩
    constructor
    · intro L ρ hz
      by_contra hn
      let d : ℝ := (ρ.re - (1 : ℝ) / 2)^2
      have hd : 0 < d := by
        dsimp [d]
        exact sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / d)
      let N : ℕ := 2 * (X + m + 4)
      have h4 : 4 ≤ N := by dsimp [N]; omega
      have he : 2 ∣ N := ⟨X + m + 4, rfl⟩
      have hNX : X ≤ N := by dsimp [N]; omega
      have hmN : m ≤ N := by dsimp [N]; omega
      have hmNr : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
      have hNpos : 0 < (N : ℝ) := by
        exact_mod_cast (show 0 < N by omega)
      have hbig : 1 < (N : ℝ) * d :=
        ((div_lt_iff₀ hd).mp hm).trans_le
          (mul_le_mul_of_nonneg_right hmNr hd.le)
      have hfac : 0 < 1 + |predictedTotal N| := by positivity
      have hpen : 1 + |predictedTotal N| <
          (N : ℝ) * (1 + |predictedTotal N|) * d := by
        calc
          _ = 1 * (1 + |predictedTotal N|) := by ring
          _ < ((N : ℝ) * d) * (1 + |predictedTotal N|) :=
            mul_lt_mul_of_pos_right hbig hfac
          _ = _ := by ring
      have hterm : 0 < c * (N : ℝ)^((3 : ℝ) / 4 + η) :=
        mul_pos hc (Real.rpow_pos_of_pos hNpos _)
      let z : ZeroProbe U := some ⟨L, ⟨ρ, hz⟩⟩
      have hb := h N h4 he hNX z
      change 0 ≤ predictedTotal N - c * (N : ℝ)^((3 : ℝ) / 4 + η) -
        (N : ℝ) * (1 + |predictedTotal N|) * d at hb
      linarith [le_abs_self (predictedTotal N)]
    · refine ⟨η, hη, c, hc, X, ?_⟩
      intro N h4 he hNX
      have hb := h N h4 he hNX (none : ZeroProbe U)
      simp only [jointSlack, zeroDefect, mul_zero, sub_zero] at hb
      exact sub_nonneg.mp hb
  · rintro ⟨hRH, η, hη, c, hc, X, hX⟩
    refine ⟨η, hη, c, hc, X, ?_⟩
    intro N h4 he hNX z
    have hz : zeroDefect U z = 0 := by
      cases z with
      | none => rfl
      | some z =>
        change (z.2.1.re - (1 : ℝ) / 2)^2 = 0
        rw [hRH z.1 z.2.1 z.2.2] <;> ring
    simpa only [jointSlack, hz, mul_zero, sub_zero] using
      sub_nonneg.mpr (hX N h4 he hNX)

theorem spectral_iff_originalRH_and_margin_of_coverage
    (U : UniversalCompletedLFamily) (hcover : DirichletCoverage U) :
    GOLDBACH_UNIFIED_SPECTRAL_CERTIFICATE U ↔
      UNIVERSAL_RH_PLUS U ∧ GOLDBACH_QUARTER_SCALE_MINOR_ARC_MARGIN := by
  constructor
  · intro h
    obtain ⟨hRH, hM⟩ := (spectral_iff_coveredRH_and_margin U).mp h
    exact ⟨((coveredRH_iff U).mp hRH).1, hM⟩
  · rintro ⟨hRH, hM⟩
    exact (spectral_iff_coveredRH_and_margin U).mpr
      ⟨(coveredRH_iff U).mpr ⟨hRH, primitiveGRH_of_universal hcover hRH⟩, hM⟩

/-- Parameterized receiving root. All analytic adapters stay explicit. -/
theorem EVENTUAL_STRONG_GOLDBACH_OF_UNIFIED_SPECTRAL_AND_ADAPTERS
    {U : UniversalCompletedLFamily}
    (h : GOLDBACH_UNIFIED_SPECTRAL_CERTIFICATE U)
    (hSplit : BinaryFourierSplit)
    (hMajor : PoissonLelong.PrimitiveDirichletGRH → QuarterScaleMajorArcEstimate) :
    EventualStrongGoldbach := by
  obtain ⟨hRH, hM⟩ := (spectral_iff_coveredRH_and_margin U).mp h
  exact EVENTUAL_STRONG_GOLDBACH_OF_UNIVERSAL_RH_AND_INPUTS
    (coveredCoverage U) hRH hSplit hMajor hM

end GoldbachConjecture.UnifiedSpectralCertificate
