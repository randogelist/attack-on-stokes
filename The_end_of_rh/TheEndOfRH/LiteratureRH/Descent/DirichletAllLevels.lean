import TheEndOfRH.LiteratureRH.Descent.ProviderRH10
import TheEndOfRH.LiteratureRH.Descent.ProviderRH08Dirichlet

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.DirichletAllLevels
open LanglandsAssembly CanonicalProviders ProviderRH08Dirichlet DirichletCharacter

theorem localUnit {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (p : ℕ) (hp : p.Prime)
    (s : ℂ) (hs : 0 < s.re) : 1 - χ p * (p : ℂ) ^ (-s) ≠ 0 := by
  have hn : (-s).re < 0 := by rw [Complex.neg_re]; exact neg_neg_of_pos hs
  have hlt : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_re_ne_zero p hn.ne]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) hn
  have h : ‖χ p * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)) hlt
  intro he
  rw [← sub_eq_zero.mp he, norm_one] at h
  exact lt_irrefl _ h

def prim (D : Label) : PrimitiveDirichletFactor :=
  letI := D.positive
  ⟨D.χ.conductor, ⟨D.χ.conductor_ne_zero⟩, D.χ.primitiveCharacter,
    D.χ.primitiveCharacter_isPrimitive⟩

theorem strip_iff (D : Label) (s : ℂ) (hs : InCriticalStrip s) :
    value D s = 0 ↔ (prim D).value s = 0 := by
  letI := D.positive
  letI : NeZero D.χ.conductor := ⟨D.χ.conductor_ne_zero⟩
  have hn : s ≠ 1 := by
    intro he
    have hu := hs.2
    rw [he, Complex.one_re] at hu
    exact lt_irrefl _ hu
  have h := LFunction_changeLevel D.χ.conductor_dvd_level D.χ.primitiveCharacter
    (s := s) (.inr hn)
  rw [changeLevel_primitiveCharacter] at h
  change LFunction D.χ s = 0 ↔ LFunction D.χ.primitiveCharacter s = 0
  rw [h, mul_eq_zero]
  refine or_iff_left ?_
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact localUnit D.χ.primitiveCharacter p (Nat.prime_of_mem_primeFactors hp) s hs.1

def allLevels : StripLFamily where
  Object := Label
  value := value
  holomorphic := by
    intro D s hs
    letI := D.positive
    have hn : s ≠ 1 := by
      intro he
      have hu := (show InCriticalStrip s from hs).2
      rw [he, Complex.one_re] at hu
      exact lt_irrefl _ hu
    exact (differentiableAt_LFunction D.χ s (.inl hn)).differentiableWithinAt
  nonzero := by
    intro D
    obtain ⟨s, hs, hn⟩ := ProviderRH10.witness (prim D)
    exact ⟨s, hs, fun hz => hn ((strip_iff D s hs).mp hz)⟩

theorem provider (F : RHFamilyData) : StripCover (root F) allLevels := by
  refine ⟨⟨(⟨1, inferInstance, 1⟩ : Label)⟩, ?_⟩
  intro D s h
  change InCriticalStrip s ∧ value D s = 0 at h
  exact dirichlet F (prim D) s ⟨h.1, (strip_iff D s h.1).mp h.2⟩

#print axioms localUnit
#print axioms strip_iff
#print axioms provider
end TheEndOfRH.LiteratureRH.Descent.DirichletAllLevels
