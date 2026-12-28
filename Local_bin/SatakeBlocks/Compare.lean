import Mathlib

/-!
Comparison of Langlands submissions. Lean 4.33.1 with Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Left to Solve (lefttosolve2/open-math-agents at ef6d8029acdce3fa34a364f9a40982e6d941cd5c)
Statements and corresponding proof bodies from wpc-langlands-functoriality, wpc-local-langlands, arxiv-1812.05203.
Credits include theopavlove, pankajarm, bigdegenenergy, ordinarybob, Robertboy18, kent234535 and xor2k.
The target types are copied in place. The three submitted proof bodies have distinct names.
The Satake proof uses the current spelling Set.ofPred_forall for one deprecated lemma.
The extra examples below test inhabited data, the sharp constant and the radial criterion.
Local Satake declarations from randogelist/attack-on-stokes at 04e1c12fb487a74702da34c9b40a2cc33bc39020.
-/

noncomputable section

namespace OMA.S_wpc_langlands_functoriality

structure FunctorialityData (F : Type) [Field F] [NumberField F] where
  Place : Type
  AutomorphicH : Type
  AutomorphicG : Type
  DualH : Type
  DualG : Type
  lHom : DualH → DualG
  unramifiedH : Place → AutomorphicH → Prop
  unramifiedG : Place → AutomorphicG → Prop
  satakeH : Place → AutomorphicH → DualH
  satakeG : Place → AutomorphicG → DualG

variable {F : Type} [Field F] [NumberField F]

def IsTransfer (D : FunctorialityData F) (π : D.AutomorphicH) (Pi : D.AutomorphicG) : Prop :=
  ∃ S : Set D.Place, S.Finite ∧
    ∀ v : D.Place, v ∉ S → D.unramifiedH v π →
      D.unramifiedG v Pi ∧ D.lHom (D.satakeH v π) = D.satakeG v Pi

end OMA.S_wpc_langlands_functoriality

section
open OMA.S_wpc_langlands_functoriality

theorem globalDisproof :
    ¬ (∀ {F : Type} [Field F] [NumberField F], ∀ (D : FunctorialityData F) (π : D.AutomorphicH),
      ∃ Pi : D.AutomorphicG, IsTransfer D π Pi) := by
  intro h
  let D : FunctorialityData ℚ := {
    Place := Unit
    AutomorphicH := Unit
    AutomorphicG := Empty
    DualH := Unit
    DualG := Unit
    lHom := id
    unramifiedH := fun _ _ => True
    unramifiedG := fun _ _ => True
    satakeH := fun _ _ => ()
    satakeG := fun _ _ => () }
  obtain ⟨Pi, _⟩ := @h ℚ inferInstance inferInstance D ()
  exact Pi.elim

#print axioms globalDisproof
end

namespace OMA.S_wpc_local_langlands

structure LocalLanglandsModel where
  Representation : Type
  Parameter : Type
  componentCharacters : Parameter -> Type
  isIrreducibleSmooth : Representation -> Prop
  parameterMap : Representation -> Parameter
  isLParameter : Parameter -> Prop
  lFunctionOfRepresentation : Representation -> Complex -> Complex
  lFunctionOfParameter : Parameter -> Complex -> Complex
  epsilonFactorOfRepresentation : Representation -> Complex
  epsilonFactorOfParameter : Parameter -> Complex

def Fiber (model : LocalLanglandsModel) (p : model.Parameter) :=
  {r : model.Representation //
    model.isIrreducibleSmooth r ∧ model.parameterMap r = p}

def FiniteToOne (model : LocalLanglandsModel) : Prop :=
  ∀ p : model.Parameter,
    Set.Finite {r : model.Representation |
      model.isIrreducibleSmooth r ∧ model.parameterMap r = p}

end OMA.S_wpc_local_langlands

section
open OMA.S_wpc_local_langlands

theorem localDisproof :
    ¬ (∀ model : LocalLanglandsModel,
      FiniteToOne model ∧
        (∀ r : model.Representation,
          model.isIrreducibleSmooth r →
            model.isLParameter (model.parameterMap r)) ∧
        (∀ p : model.Parameter,
          model.isLParameter p →
            Nonempty (Fiber model p ≃ model.componentCharacters p)) ∧
        (∀ r : model.Representation,
          model.isIrreducibleSmooth r →
            model.lFunctionOfRepresentation r =
                model.lFunctionOfParameter (model.parameterMap r) ∧
              model.epsilonFactorOfRepresentation r =
                model.epsilonFactorOfParameter (model.parameterMap r))) := by
  intro h
  exact (h ⟨Unit, Unit, fun _ => Unit, fun _ => True, fun _ => (), fun _ => False,
    fun _ _ => 0, fun _ _ => 0, fun _ => 0, fun _ => 0⟩).2.1 () trivial

#print axioms localDisproof
end

namespace OMA.S_arxiv_1812_05203

def IsTempered {n : ℕ} (α : Fin n → ℂ) : Prop :=
  ∀ i : Fin n, ‖α i‖ = 1

def powerSum {n : ℕ} (α : Fin n → ℂ) (k : ℕ) : ℂ :=
  ∑ i : Fin n, (α i) ^ k

def HasSubexponentialPowerSums {n : ℕ} (α : Fin n → ℂ) : Prop :=
  ∀ R : ℝ, 1 < R → ∃ C : ℝ, ∀ k : ℕ, ‖powerSum α k‖ ≤ C * R ^ k

end OMA.S_arxiv_1812_05203

namespace OMA_Helpers
open Filter Topology OMA.S_arxiv_1812_05203

lemma freq {n : ℕ} (α : Fin n → ℂ) :
    ∃ᶠ k : ℕ in atTop, ∀ i, ‖α i‖ ^ k / 2 ≤ ((α i) ^ k).re := by
  let u : Fin n → Circle := fun i => Circle.exp (Complex.arg (α i))
  have h := mapClusterPt_one_atTop_pow u
  have hU : {w : Fin n → Circle | ∀ i, 1 / 2 < ((w i : Circle) : ℂ).re} ∈ 𝓝 (1 : Fin n → Circle) := by
    apply IsOpen.mem_nhds
    · simp only [Set.ofPred_forall]
      refine isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ?_
      fun_prop
    · intro i
      norm_num
  refine (h.frequently hU).mono fun k hk i => ?_
  have h1 : 1 / 2 < (((u i : Circle) : ℂ) ^ k).re := by simpa using hk i
  have h2 : α i = ((‖α i‖ : ℝ) : ℂ) * (u i : ℂ) := by
    simp [u, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  have h3 : ((α i) ^ k).re = ‖α i‖ ^ k * (((u i : Circle) : ℂ) ^ k).re := by
    conv_lhs => rw [h2, mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rw [h3]
  have := pow_nonneg (norm_nonneg (α i)) k
  nlinarith

lemma bound {n : ℕ} (α : Fin n → ℂ) (h : HasSubexponentialPowerSums α) (i : Fin n) :
    ‖α i‖ ≤ 1 := by
  by_contra hc
  push Not at hc
  obtain ⟨R, hR1, hRa⟩ := exists_between hc
  obtain ⟨C, hC⟩ := h R hR1
  have ha : 0 < ‖α i‖ := by linarith
  have ht : Tendsto (fun k : ℕ => C * (R / ‖α i‖) ^ k) atTop (𝓝 (C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one ha).2 hRa)).const_mul C
  have he := ht.eventually (gt_mem_nhds (show C * 0 < 1 / 2 by norm_num))
  obtain ⟨k, hk, hk2⟩ := ((freq α).and_eventually he).exists
  have h1 : ‖α i‖ ^ k / 2 ≤ C * R ^ k := by
    calc ‖α i‖ ^ k / 2 ≤ ∑ j, ‖α j‖ ^ k / 2 :=
          Finset.single_le_sum (f := fun j => ‖α j‖ ^ k / 2)
            (fun j _ => by positivity) (Finset.mem_univ i)
      _ ≤ ∑ j, ((α j) ^ k).re := Finset.sum_le_sum fun j _ => hk j
      _ = (powerSum α k).re := by simp [powerSum]
      _ ≤ ‖powerSum α k‖ := Complex.re_le_norm _
      _ ≤ _ := hC k
  have hp : 0 < ‖α i‖ ^ k := by positivity
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ hp] at hk2
  linarith

lemma temp {n : ℕ} (α : Fin n → ℂ) (hp : (∏ i : Fin n, ‖α i‖) = 1)
    (h : ∀ i, ‖α i‖ ≤ 1) : IsTempered α := by
  intro i
  have h1 := Finset.mul_prod_erase Finset.univ (fun j => ‖α j‖) (Finset.mem_univ i)
  have h2 : ∏ j ∈ Finset.univ.erase i, ‖α j‖ ≤ 1 :=
    Finset.prod_le_one (fun j _ => norm_nonneg _) (fun j _ => h j)
  have h3 := norm_nonneg (α i)
  have h4 := h i
  simp only [hp] at h1
  nlinarith

end OMA_Helpers

section
open OMA.S_arxiv_1812_05203

theorem satakeCriterion :
    ∀ (n : ℕ) (α : Fin n → ℂ), (∏ i : Fin n, ‖α i‖) = 1 →
      (IsTempered α ↔ HasSubexponentialPowerSums α) ∧
      (IsTempered α ↔ ∀ i : Fin n, ‖α i‖ ≤ 1) := by
  intro n α hp
  refine ⟨⟨fun h R hR => ⟨n, fun k => ?_⟩, fun h => ?_⟩, fun h i => (h i).le, ?_⟩
  · have h1 : ‖OMA.S_arxiv_1812_05203.powerSum α k‖ ≤ n := by
      refine (norm_sum_le _ _).trans ?_
      simp [norm_pow, show ∀ i, ‖α i‖ = 1 from h]
    have h2 : 1 ≤ R ^ k := one_le_pow₀ hR.le
    have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  · exact OMA_Helpers.temp α hp (OMA_Helpers.bound α h)
  · exact OMA_Helpers.temp α hp

#print axioms satakeCriterion
end

namespace Comparison
open OMA.S_wpc_langlands_functoriality

/-- All five types are inhabited. There are infinitely many places,
both representations are everywhere unramified and the parameter map is the identity. -/
def mismatch : FunctorialityData ℚ where
  Place := ℕ
  AutomorphicH := Unit
  AutomorphicG := Unit
  DualH := Bool
  DualG := Bool
  lHom := id
  unramifiedH := fun _ _ => True
  unramifiedG := fun _ _ => True
  satakeH := fun _ _ => false
  satakeG := fun _ _ => true

theorem inhabitedFailure :
    ¬ ∃ p : mismatch.AutomorphicG, IsTransfer mismatch () p := by
  rintro ⟨p, S, hfin, h⟩
  apply Set.infinite_univ (α := ℕ)
  apply hfin.subset
  intro v _
  by_contra hv
  have he : false = true := (h v hv trivial).2
  cases he

#print axioms inhabitedFailure
end Comparison

namespace LanglandsAssembly.PoissonLelongTopLevel
structure SatakeDatum where
  rank : ℕ
  rank_pos : 0 < rank
  q : ℝ
  q_gt_one : 1 < q
  alpha : Fin rank → ℂ
  alpha_ne_zero : ∀ j, alpha j ≠ 0

def SatakeRamanujan (S : SatakeDatum) : Prop :=
  ∀ j : Fin S.rank, ‖S.alpha j‖ = 1

end LanglandsAssembly.PoissonLelongTopLevel

namespace LanglandsAssembly.PLSIAxiomatic
open LanglandsAssembly.PoissonLelongTopLevel
def satakeRadialMoment (S : SatakeDatum) (k : ℕ) : ℝ :=
  (∑ j : Fin S.rank, ‖S.alpha j‖ ^ (2 * k)) / (S.rank : ℝ)

def CentralCharacterUnitary (S : SatakeDatum) : Prop :=
  (∏ j : Fin S.rank, ‖S.alpha j‖) = 1

theorem SATAKE_RAMANUJAN_OF_UNIT_PRODUCT_AND_UPPER_BOUND
    (S : SatakeDatum) (hU : CentralCharacterUnitary S)
    (h : ∀ j : Fin S.rank, ‖S.alpha j‖ ≤ 1) : SatakeRamanujan S := by
  classical
  intro j
  have hp : (∏ i ∈ (Finset.univ : Finset (Fin S.rank)).erase j,
      ‖S.alpha i‖) ≤ 1 :=
    Finset.prod_le_one (fun i _ => norm_nonneg (S.alpha i)) (fun i _ => h i)
  have he := Finset.mul_prod_erase (Finset.univ : Finset (Fin S.rank))
    (fun i => ‖S.alpha i‖) (Finset.mem_univ j)
  have hl : (1 : ℝ) ≤ ‖S.alpha j‖ := by
    calc
      1 = ∏ i : Fin S.rank, ‖S.alpha i‖ := hU.symm
      _ = ‖S.alpha j‖ *
          (∏ i ∈ (Finset.univ : Finset (Fin S.rank)).erase j, ‖S.alpha i‖) := he.symm
      _ ≤ ‖S.alpha j‖ * 1 := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ = ‖S.alpha j‖ := mul_one _
  exact le_antisymm (h j) hl

end LanglandsAssembly.PLSIAxiomatic

namespace Comparison
open OMA.S_arxiv_1812_05203
open LanglandsAssembly.PoissonLelongTopLevel LanglandsAssembly.PLSIAxiomatic

/-- The project proof supplies the reverse direction of the second OMA equivalence. -/
theorem sharedCriterion (S : SatakeDatum) (hu : CentralCharacterUnitary S) :
    IsTempered S.alpha ↔ ∀ i, ‖S.alpha i‖ ≤ 1 :=
  ⟨fun h i => (h i).le, SATAKE_RAMANUJAN_OF_UNIT_PRODUCT_AND_UPPER_BOUND S hu⟩

/-- The first OMA equivalence specializes directly to the project's local data. -/
theorem powerSumCriterion (S : SatakeDatum) (hu : CentralCharacterUnitary S) :
    SatakeRamanujan S ↔ HasSubexponentialPowerSums S.alpha :=
  (satakeCriterion S.rank S.alpha hu).1

/-- For tempered parameters, the best possible prefactor is exactly the rank.
The forward implication only needs the test at k = 0. -/
theorem sharpPrefactor {n : ℕ} (α : Fin n → ℂ) (h : IsTempered α)
    (R C : ℝ) (hR : 1 < R) :
    (∀ k : ℕ, ‖powerSum α k‖ ≤ C * R ^ k) ↔ (n : ℝ) ≤ C := by
  constructor
  · intro hb
    simpa [powerSum] using hb 0
  · intro hc k
    have hu : ‖powerSum α k‖ ≤ (n : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      simp [norm_pow, show ∀ i, ‖α i‖ = 1 from h]
    exact hu.trans (hc.trans (le_mul_of_one_le_right
      (le_trans (Nat.cast_nonneg n) hc) (one_le_pow₀ hR.le)))


/-- Unit Satake parameters have radial mean exactly one at every order. -/
theorem radial_eq_one (S : SatakeDatum) (ht : SatakeRamanujan S) (k : ℕ) :
    satakeRadialMoment S k = 1 := by
  have hn : (0 : ℝ) < S.rank := by exact_mod_cast S.rank_pos
  simp [satakeRadialMoment, show ∀ i, ‖S.alpha i‖ = 1 from ht, hn.ne']

/-- Complex power sums and positive radial moments detect the same local condition.
Only the radial moments can be checked on an arbitrary unbounded sequence here. -/
theorem radial_iff_powerSums (S : SatakeDatum) (hu : CentralCharacterUnitary S) :
    (∃ B : ℝ, ∀ m : ℕ, ∃ k : ℕ, m ≤ k ∧ satakeRadialMoment S k ≤ B) ↔
      HasSubexponentialPowerSums S.alpha := by
  rw [← powerSumCriterion S hu]
  constructor
  · rintro ⟨B, hB⟩
    apply SATAKE_RAMANUJAN_OF_UNIT_PRODUCT_AND_UPPER_BOUND S hu
    intro i
    by_contra ht
    have hi : 1 < ‖S.alpha i‖ := lt_of_not_ge ht
    have hn : (0 : ℝ) < S.rank := by exact_mod_cast S.rank_pos
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (B * (S.rank : ℝ)) hi
    obtain ⟨k, hk, hbound⟩ := hB m
    have hsum := (div_le_iff₀ hn).mp hbound
    have hterm : ‖S.alpha i‖ ^ (2 * k) ≤ ∑ j : Fin S.rank, ‖S.alpha j‖ ^ (2 * k) :=
      Finset.single_le_sum (fun j _ => pow_nonneg (norm_nonneg (S.alpha j)) _) (Finset.mem_univ i)
    exact hm.not_ge ((pow_le_pow_right₀ hi.le (show m ≤ 2 * k by omega)).trans
      (hterm.trans hsum))
  · intro ht
    exact ⟨1, fun m => ⟨m, le_rfl, (radial_eq_one S ht m).le⟩⟩

#print axioms radial_eq_one
#print axioms radial_iff_powerSums

#print axioms sharedCriterion
#print axioms powerSumCriterion
#print axioms sharpPrefactor

/-- Replacing all exponents of the complex sum by a cofinal subsequence
can hide growth. These four parameters have product of norms one. -/
def cancelling (i : Fin 4) : ℂ := ![2, -2, 1/2, -(1/2)] i

theorem oddCancellation :
    (∏ i : Fin 4, ‖cancelling i‖) = 1 ∧
    (∀ m : ℕ, powerSum cancelling (2*m+1) = 0) ∧
    ¬ HasSubexponentialPowerSums cancelling := by
  have hp : (∏ i : Fin 4, ‖cancelling i‖) = 1 := by
    norm_num [Fin.prod_univ_succ, cancelling]
  refine ⟨hp, ?_, ?_⟩
  · intro m
    have ho : Odd (2*m+1) := ⟨m, rfl⟩
    simp [powerSum, Fin.sum_univ_succ, cancelling, ho.neg_pow]
  · intro h
    have hb := ((satakeCriterion 4 cancelling hp).1.mpr h) 0
    norm_num [cancelling] at hb

#print axioms oddCancellation
end Comparison
end
