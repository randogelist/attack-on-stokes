import TheEndOfRH.LiteratureRH.Descent.CanonicalProviders

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.ProviderRH21
open LanglandsAssembly

variable {G : WeilFamily}

def Squared (G : WeilFamily) : Prop :=
  Nonempty G.Object ∧ ∀ L, ‖G.eigenvalue L‖ ^ 2 = (G.q L : ℝ) ^ G.degree L

theorem normSquare (G : WeilFamily) (L : G.Object) :
    ((G.q L : ℝ) ^ ((G.degree L : ℝ) / 2)) ^ 2 =
      (G.q L : ℝ) ^ G.degree L := by
  have hp : (0 : ℝ) < G.q L := by
    have hq : 0 < G.q L := lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) (G.q_ge_two L)
    exact_mod_cast hq
  rw [pow_two, ← Real.rpow_add hp, add_halves, Real.rpow_natCast]

theorem descent : CX_RH21 G ↔ Squared G := by
  constructor
  · intro h
    exact ⟨h.1, fun L => (congrArg (fun x : ℝ => x ^ 2) (h.2 L)).trans (normSquare G L)⟩
  · intro h
    refine ⟨h.1, ?_⟩
    intro L
    have hn := norm_nonneg (G.eigenvalue L)
    have hr := Real.rpow_nonneg (show (0 : ℝ) ≤ G.q L by positivity) ((G.degree L : ℝ) / 2)
    have he := (h.2 L).trans (normSquare G L).symm
    exact (Real.sqrt_sq hn).symm.trans ((congrArg Real.sqrt he).trans (Real.sqrt_sq hr))

theorem provider {U : UniversalCompletedLFamily} (h : Squared G)
    (M : U.Object) (z : ℂ) (hz : U.nontrivialZero M z) (hl : z.re = (1 : ℝ) / 2) :
    WeilSpectralCover U G := by
  refine ⟨h.1, ?_⟩
  intro L
  refine ⟨M, z, hz, ?_⟩
  rw [hl, show ((G.degree L : ℝ) - 1) / 2 + (1 : ℝ) / 2 =
    (G.degree L : ℝ) / 2 by ring]
  exact (descent.mpr h).2 L

#print axioms provider
#print axioms descent
end TheEndOfRH.LiteratureRH.Descent.ProviderRH21
