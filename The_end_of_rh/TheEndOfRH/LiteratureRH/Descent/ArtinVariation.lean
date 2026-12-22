import TheEndOfRH.LiteratureRH.Descent.ArtinCarriers
import TheEndOfRH.LiteratureRH.Descent.ProviderRH08Dirichlet
import Mathlib.NumberTheory.LSeries.Injectivity

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.ArtinVariation
open Filter CanonicalProviders ProviderRH08Dirichlet

theorem variesAbove {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (R : ℝ) :
    ∃ x : ℝ, max 1 R < x ∧ DirichletCharacter.LFunction χ x ≠ 1 := by
  by_contra! h
  let f : ℕ → ℂ := fun n => χ n
  have hf : LSeries.abscissaOfAbsConv f < ⊤ := by
    refine lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_le_const ?_) (EReal.coe_lt_top 1)
    exact ⟨1, fun n _ => χ.norm_le_one n⟩
  have hd : LSeries.abscissaOfAbsConv LSeries.delta < ⊤ := by
    refine lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_le_const ?_) (EReal.coe_lt_top 1)
    refine ⟨1, ?_⟩
    intro n _
    by_cases hn : n = 1 <;> simp [LSeries.delta, hn]
  have he : (fun x : ℝ => LSeries f x) =ᶠ[atTop] fun x => LSeries LSeries.delta x := by
    filter_upwards [eventually_gt_atTop (max 1 R)] with x hx
    have hx1 : 1 < x := lt_of_le_of_lt (le_max_left _ _) hx
    rw [LSeries_delta, Pi.one_apply]
    exact (DirichletCharacter.LFunction_eq_LSeries χ (s := x) (by simpa using hx1)).symm.trans
      (h x hx)
  have hc := LSeries.eq_of_LSeries_eventually_eq hf hd he (n := q + 1) (Nat.succ_ne_zero q)
  have hq : q + 1 ≠ 1 := by
    have hq0 := NeZero.ne q
    omega
  have hdq : LSeries.delta (q + 1) = 0 := by
    unfold LSeries.delta
    rw [if_neg hq]
  rw [hdq] at hc
  simp [f] at hc

theorem varies {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∃ x : ℝ, 1 < x ∧ DirichletCharacter.LFunction χ x ≠ 1 := by
  simpa only [max_self] using variesAbove χ 1

theorem witness : ArtinCarriers.Varies family := by
  obtain ⟨D, hD⟩ := ProviderRH08Dirichlet.witness
  change Label at D
  letI := D.positive
  obtain ⟨x, hx, hn⟩ := varies D.χ
  exact ⟨D, hD, x, by simpa using hx, hn⟩

theorem finite {F : RHFamilyData} {B : NativeArtinMeromorphicFamily}
    (D : ProviderRH08.Realization F family B)
    (E : ProviderRH07Euler.Euler F.finiteHecke B) : Nonempty F.finiteHecke.Object :=
  ArtinCarriers.finiteWitness D E witness

#print axioms variesAbove
#print axioms varies
#print axioms witness
#print axioms finite
end TheEndOfRH.LiteratureRH.Descent.ArtinVariation
