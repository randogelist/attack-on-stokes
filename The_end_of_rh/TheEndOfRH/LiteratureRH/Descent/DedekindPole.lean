import TheEndOfRH.LiteratureRH.Descent.DedekindSignedProducts
import TheEndOfRH.LiteratureRH.Descent.DedekindDegreeOne

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.DedekindPole
open Filter ProviderRH08Dirichlet DedekindSignedProducts
open ArtinDirichletProduct (net)
open scoped Topology

variable {K : Type} [Field K] [NumberField K]

/-- Every genuine Dedekind continuation has a nonzero right residue.
Its totalized value at 1 plays no role. -/
theorem residue (f : DedekindContinuation K) :
    Tendsto (fun x : ℝ => ((x : ℂ) - 1) * f.value x) (𝓝[>] (1 : ℝ))
      (𝓝 (NumberField.dedekindZeta_residue K : ℂ)) := by
  refine (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact congrArg (fun z : ℂ => ((x : ℂ) - 1) * z)
    (f.euler_agreement x (by simpa using (show 1 < x from hx))).symm

theorem discontinuous (f : DedekindContinuation K) : ¬ ContinuousAt f.value 1 := by
  intro hc
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt :
      ContinuousWithinAt (fun x : ℝ => (x : ℂ)) (Set.Ioi 1) 1).tendsto
  have hz : Tendsto (fun x : ℝ => ((x : ℂ) - 1) * f.value x)
      (𝓝[>] (1 : ℝ)) (𝓝 (0 : ℂ)) := by
    simpa only [Function.comp_def, sub_self, zero_mul] using
      (ht.sub_const (1 : ℂ)).mul (hc.tendsto.comp ht)
  have he := tendsto_nhds_unique (residue f) hz
  exact NumberField.dedekindZeta_residue_ne_zero K (Complex.ofReal_eq_zero.mp he)

/-- A positive principal multiplicity survives every admissible regrouping. -/
theorem principal (P : Factors K) :
    ∃ j, (P.D j).χ = 1 ∧ 0 < net P.a P.key j := by
  by_contra! h
  apply discontinuous (continuation P)
  have hd : Differentiable ℂ (continuation P).value := by
    change Differentiable ℂ (fun s => ∏ j, value (P.D j) s ^ (net P.a P.key j).toNat)
    refine Differentiable.fun_finsetProd (fun j _ => ?_)
    letI := (P.D j).positive
    by_cases hj : (P.D j).χ = 1
    · simp only [Int.toNat_of_nonpos (h j hj), pow_zero]
      fun_prop
    · have hL : Differentiable ℂ (value (P.D j)) :=
        DirichletCharacter.differentiable_LFunction hj
      fun_prop
  exact hd.continuous.continuousAt

/-- An empty rational product cannot discharge this witness. -/
def rational : Factors ℚ where
  count := 1
  D := fun _ => ⟨1, inferInstance, 1⟩
  a := fun _ => 1
  key := id
  same := fun _ _ _ => rfl
  pos := by
    intro j
    unfold net
    apply Finset.sum_nonneg
    intro i _
    split <;> norm_num
  agreement := by
    intro s hs
    rw [DedekindDegreeOne.euler (K := ℚ) (by simp) s hs]
    simp [value, DirichletCharacter.LFunction_modOne_eq]

#print axioms residue
#print axioms discontinuous
#print axioms principal
#print axioms rational
end TheEndOfRH.LiteratureRH.Descent.DedekindPole
