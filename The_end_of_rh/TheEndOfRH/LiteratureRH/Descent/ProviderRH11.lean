import TheEndOfRH.LiteratureRH.Descent.CX_RH11
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Analytic.Uniqueness

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.ProviderRH11
open LanglandsAssembly Filter
open scoped Topology

variable {E : WeierstrassCurve ℚ} {L Λ K Ξ : ℂ → ℂ}

private theorem entire (N : ℕ) (hn : 0 < N) (f : ℂ → ℂ) (hf : Differentiable ℂ f) :
    AnalyticOnNhd ℂ (fun z : ℂ => (N : ℂ) ^ (z / 2) * f z) Set.univ := by
  have hd : Differentiable ℂ (fun z : ℂ => z / 2) := by fun_prop
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : Differentiable ℂ (fun z : ℂ => (N : ℂ) ^ (z / 2)) :=
    hd.const_cpow (.inl hN)
  exact (hc.mul hf).differentiableOn.analyticOnNhd isOpen_univ

theorem transfer (a : IsEllipticCompletion E L Λ) (b : IsEllipticCompletion E K Ξ)
    (s : ℂ) (hz : Λ s = 0) : Ξ s = 0 := by
  obtain ⟨N, hn, hN⟩ := a.2.2.2.1
  obtain ⟨M, hm, hM⟩ := b.2.2.2.1
  have he : (fun z : ℂ => (M : ℂ) ^ (z / 2) * Λ z) =ᶠ[𝓝 (2 : ℂ)]
      (fun z : ℂ => (N : ℂ) ^ (z / 2) * Ξ z) := by
    have ho : IsOpen {z : ℂ | (3 : ℝ) / 2 < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have h2 : (2 : ℂ) ∈ {z : ℂ | (3 : ℝ) / 2 < z.re} := by norm_num
    filter_upwards [ho.mem_nhds h2] with z hz'
    change (3 : ℝ) / 2 < z.re at hz'
    have hpos : 0 < z.re := by linarith
    change (M : ℂ) ^ (z / 2) * Λ z = (N : ℂ) ^ (z / 2) * Ξ z
    rw [hN z hpos, hM z hpos, a.2.1 z hz', b.2.1 z hz']
    ring
  have eq := (entire M hm Λ a.2.2.1).eqOn_of_preconnected_of_eventuallyEq
    (entire N hn Ξ b.2.2.1) isPreconnected_univ (Set.mem_univ (2 : ℂ)) he (Set.mem_univ s)
  change (M : ℂ) ^ (s / 2) * Λ s = (N : ℂ) ^ (s / 2) * Ξ s at eq
  rw [hz, mul_zero] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left
    (Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast hn.ne')))

theorem sameZeros (a : IsEllipticCompletion E L Λ) (b : IsEllipticCompletion E K Ξ)
    (s : ℂ) : Λ s = 0 ↔ Ξ s = 0 :=
  ⟨transfer a b s, transfer b a s⟩

def One (U : UniversalCompletedLFamily) : Prop :=
  ∀ C : WeierstrassCurve ℚ, C.IsElliptic →
    ∃ f g : ℂ → ℂ, IsEllipticCompletion C f g ∧
      ∀ s : ℂ, g s = 0 → ∃ M : U.Object, U.nontrivialZero M (s - ((1 / 2 : ℝ) : ℂ))

theorem provider_iff (U : UniversalCompletedLFamily) : EllipticCover U ↔ One U := by
  constructor
  · intro P C hC
    obtain ⟨f, g, a⟩ := P.existsCompletion C hC
    exact ⟨f, g, a, P.cover C hC f g a⟩
  · intro P
    constructor
    · intro C hC
      obtain ⟨f, g, a, _⟩ := P C hC
      exact ⟨f, g, a⟩
    · intro C hC f g a s hz
      obtain ⟨k, l, b, h⟩ := P C hC
      exact h s (transfer a b s hz)

#print axioms sameZeros
#print axioms provider_iff
end TheEndOfRH.LiteratureRH.Descent.ProviderRH11
