import TheEndOfRH.LiteratureRH.Descent.ProviderRH03
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.NumberField.DedekindZeta

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.DedekindDegreeOne
open NumberField CanonicalProviders

variable {K : Type} [Field K] [NumberField K]

theorem normSpan (h : Module.finrank ℚ K = 1) (n : ℕ) :
    Ideal.absNorm (Ideal.span {(n : 𝓞 K)}) = n := by
  rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, h, pow_one]

theorem spanNorm (h : Module.finrank ℚ K = 1) (I : Ideal (𝓞 K)) :
    Ideal.span {(Ideal.absNorm I : 𝓞 K)} = I := by
  by_cases hz : Ideal.absNorm I = 0
  · rw [hz, Ideal.absNorm_eq_zero_iff.mp hz]
    simp
  obtain ⟨J, he⟩ := Ideal.dvd_iff_le.mpr (Ideal.span_singleton_absNorm_le I)
  have heq := normSpan h (Ideal.absNorm I)
  rw [he, map_mul] at heq
  have hj : Ideal.absNorm J = 1 :=
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hz) (heq.trans (mul_one _).symm)
  rw [he, Ideal.absNorm_eq_one_iff.mp hj, ← Ideal.one_eq_top, mul_one]

theorem coefficient (h : Module.finrank ℚ K = 1) (n : ℕ) :
    Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} = 1 := by
  refine Nat.card_eq_one_iff_exists.mpr ⟨⟨Ideal.span {(n : 𝓞 K)}, normSpan h n⟩, ?_⟩
  intro I
  apply Subtype.ext
  change I.val = Ideal.span {(n : 𝓞 K)}
  exact (spanNorm h I.val).symm.trans (by rw [I.property])

theorem euler (h : Module.finrank ℚ K = 1) (s : ℂ) (hs : 1 < s.re) :
    NumberField.dedekindZeta K s = riemannZeta s := by
  rw [NumberField.dedekindZeta, ← LSeries_one_eq_riemannZeta hs]
  apply congrArg (fun a : ℕ → ℂ => LSeries a s)
  funext n
  simp [coefficient h]

def continuation (h : Module.finrank ℚ K = 1) : DedekindContinuation K where
  value := riemannZeta
  holomorphic := fun s hs =>
    (differentiableAt_riemannZeta (show s ≠ (1 : ℂ) from hs)).differentiableWithinAt
  euler_agreement := fun s hs => (euler h s hs).symm

theorem rational (F : RHFamilyData) (hu : UNIVERSAL_RH (root F)) : DedekindFieldRH ℚ :=
  (ProviderRH03.field_iff F hu).2 ⟨continuation (K := ℚ) (by simp)⟩

#print axioms coefficient
#print axioms continuation
#print axioms rational
end TheEndOfRH.LiteratureRH.Descent.DedekindDegreeOne
