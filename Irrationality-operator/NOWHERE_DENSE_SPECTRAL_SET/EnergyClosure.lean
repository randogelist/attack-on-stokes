import NOWHERE_DENSE_SPECTRAL_SET.StageExtension
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Conditional full spectral closure through a finite Gram-energy residual.
The actual construction schedule and the test-energy exhaustion are
explicit hypotheses. No spectrality or conjectural axiom is admitted. -/

set_option autoImplicit false
noncomputable section

namespace NowhereDenseSpectralNative

open Set Filter MeasureTheory Complex
open scoped ENNReal InnerProductSpace Topology BigOperators

/-- Finite projection energy deficit, computed from an orthonormal family. -/
def energyResidual {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : ι → H) (s : Finset ι) (x : H) : ℝ :=
  ‖x‖ ^ 2 - ∑ i ∈ s, ‖⟪v i, x⟫_ℂ‖ ^ 2

/-- The exact equality behind the native Mathlib finite Bessel inequality,
rather than only the inequality. -/
theorem NDS_energy_residual_identity
    {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {v : ι → H} (hv : Orthonormal ℂ v) (s : Finset ι) (x : H) :
    ‖x - ∑ i ∈ s, ⟪v i, x⟫_ℂ • v i‖ ^ 2 = energyResidual v s x := by
  unfold energyResidual
  have h₂ :
    (∑ i ∈ s, ∑ j ∈ s, ⟪v i, x⟫_ℂ * ⟪x, v j⟫_ℂ * ⟪v j, v i⟫_ℂ) =
      (∑ k ∈ s, ⟪v k, x⟫_ℂ * ⟪x, v k⟫_ℂ : ℂ) :=
    hv.inner_left_right_finset
  have h₃ : ∀ z : ℂ, RCLike.re (z * starRingEnd ℂ z) = ‖z‖ ^ 2 := by
    intro z
    simp only [RCLike.mul_conj]
    norm_cast
  rw [@norm_sub_sq ℂ, sub_add]
  simp only [@InnerProductSpace.norm_sq_eq_re_inner ℂ H, inner_sum, sum_inner]
  simp only [inner_smul_right, two_mul, inner_smul_left, inner_conj_symm, ← mul_assoc, h₂,
    add_sub_cancel_right, sub_right_inj]
  simp only [map_sum, ← inner_conj_symm x, ← h₃]

/-- Every dense test is in the span closure if its finite energy
deficits can be made arbitrarily small. -/
theorem NDS_dense_span_of_energy
    {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {v : ι → H} (hv : Orthonormal ℂ v) (test : ℕ → H) (hd : DenseRange test)
    (hE : ∀ n : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ s : Finset ι, energyResidual v s (test n) < ε^2) :
    (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤ := by
  classical
  let P := Submodule.span ℂ (Set.range v)
  have ht : Set.range test ⊆ closure (P : Set H) := by
    rintro u ⟨n,rfl⟩
    refine Metric.mem_closure_iff.mpr ?_
    intro ε hε
    obtain ⟨s,hs⟩ := hE n ε hε
    let y := ∑ i ∈ s, ⟪v i, test n⟫_ℂ • v i
    have hy : y ∈ P := by
      apply Submodule.sum_mem
      intro i _
      exact Submodule.smul_mem P _ (Submodule.subset_span ⟨i,rfl⟩)
    have hsq : ‖test n-y‖^2 < ε^2 :=
      (NDS_energy_residual_identity hv s (test n)).trans_lt hs
    refine ⟨y,hy,?_⟩
    rw [dist_eq_norm]
    by_contra! h
    nlinarith [norm_nonneg (test n-y)]
  have hh := closure_minimal ht isClosed_closure
  rw [hd.closure_eq] at hh
  change P.topologicalClosure = ⊤
  apply top_unique
  intro u _
  change u ∈ closure (P : Set H)
  exact hh (mem_univ u)

/-- Normalized actual public characters on the positive-mass limit. -/
def normalizedCharacter {d : ℕ} (S : FusionSchedule d) (ξ : S.limitFreq) :
    Lp ℂ 2 (volume.restrict S.limitSet) :=
  ((Real.sqrt (volume.real S.limitSet) : ℂ)⁻¹) •
    (exponentialCharacter_memLp (NDS_schedule_limitFinite S) ξ.1).toLp
      (exponentialCharacter ξ.1)

theorem NDS_gram_diagonal {d : ℕ} (Ω : Set (Fin d → ℝ)) (ξ : Fin d → ℝ) :
    gramMoment Ω ξ ξ = (volume.real Ω : ℂ) := by
  unfold gramMoment
  simp only [inner_self_eq_norm_sq_to_K, norm_exponentialCharacter, one_pow, map_one,
    setIntegral_const, Complex.real_smul, mul_one]

theorem NDS_normalized_orthonormal {d : ℕ} (S : FusionSchedule d) :
    Orthonormal ℂ (normalizedCharacter S) := by
  classical
  have hp := (NDS_schedule_admissible S).2.2.2
  have hm : 0 < volume.real S.limitSet :=
    ENNReal.toReal_pos hp.ne' (NDS_schedule_limitFinite S)
  have hs : (Real.sqrt (volume.real S.limitSet) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hm).ne'
  obtain ⟨_,_,_,ho⟩ := NDS_schedule_orthogonal S
  dsimp only at ho
  apply orthonormal_iff_ite.mpr
  intro i j
  unfold normalizedCharacter
  rw [inner_smul_left, inner_smul_right]
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl, NDS_Lp_gram (NDS_schedule_limitFinite S), NDS_gram_diagonal]
    simp only [map_inv₀, Complex.conj_ofReal]
    have hsq : (Real.sqrt (volume.real S.limitSet) : ℂ)^2 =
        (volume.real S.limitSet : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hm.le]
    rw [← hsq]
    field_simp
  · rw [if_neg hij, ho i.1 i.2 j.1 j.2 (fun h => hij (Subtype.ext h))]
    simp

/-- The remaining analytical completion criterion, for one particular
constructive schedule: energy rather than an assumed proof of density. -/
def CX_DenseResidual {d : ℕ} (S : FusionSchedule d) : Prop :=
  ∃ test : ℕ → Lp ℂ 2 (volume.restrict S.limitSet), DenseRange test ∧
    ∀ n : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ s : Finset S.limitFreq,
        energyResidual (normalizedCharacter S) s (test n) < ε^2

/-- Exact public existential endpoint from the constructive schedule
and its energy-exhaustion CX. -/
theorem NDS_remote_from_constructive_CX {d : ℕ} (hd : 2 ≤ d)
    (S : FusionSchedule d) (C : CX_DenseResidual S) : RemoteEndpoint := by
  classical
  obtain ⟨test,hDense,hE⟩ := C
  have htop := NDS_dense_span_of_energy (NDS_normalized_orthonormal S) test hDense hE
  let e : S.limitFreq → Lp ℂ 2 (volume.restrict S.limitSet) := fun ξ =>
    (exponentialCharacter_memLp (NDS_schedule_limitFinite S) ξ.1).toLp
      (exponentialCharacter ξ.1)
  have hsub : Submodule.span ℂ (range (normalizedCharacter S)) ≤
      Submodule.span ℂ (range e) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨ξ,rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ξ,rfl⟩)
  have hc : (Submodule.span ℂ (range e)).topologicalClosure = ⊤ := by
    apply top_unique
    rw [← htop]
    exact Submodule.topologicalClosure_mono hsub
  obtain ⟨hb,hm,hn,hp⟩ := NDS_schedule_admissible S
  obtain ⟨hm',_,_,ho⟩ := NDS_schedule_orthogonal S
  exact ⟨d,hd,S.limitSet,hb,hm,hn,hp,S.limitFreq,hm',hp,
    NDS_schedule_limitFinite S,ho,hc⟩

#print axioms NDS_energy_residual_identity
#print axioms NDS_dense_span_of_energy
#print axioms NDS_gram_diagonal
#print axioms NDS_normalized_orthonormal
#print axioms NDS_remote_from_constructive_CX

end NowhereDenseSpectralNative
