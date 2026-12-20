import FRONTIER_PRIME.DegreeFactorization.CoprimeAction
import FRONTIER_PRIME.DegreeFactorization.Eighth
import FRONTIER_PRIME.DegreeFactorization.Reflection
import FRONTIER_PRIME.DegreeFactorization.RootFields

/-! Move an n-th root of unity while fixing the splitting field of T^m - 2.
For even m, fix a primitive (8m)-th root. For odd m, fixing the m-th
roots of unity suffices. In either case the displacement is a square. -/

namespace FrontierPrime.DF
set_option autoImplicit false

theorem padded_coprime {m n : ℕ} (he : 2 ∣ m) (hc : Nat.Coprime n m) :
    Nat.Coprime (8 * m) n := by
  have h2 : Nat.Coprime 2 n := Nat.Coprime.of_dvd_left he hc.symm
  have h8 : Nat.Coprime 8 n := h2.pow_left 3
  exact Nat.coprime_mul_iff_left.mpr ⟨h8, hc.symm⟩

/-- Prescribe the cyclotomic motion, with the extra half-power constraint
only when the radical exponent is even. -/
theorem prescribe {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hc : Nat.Coprime n m)
    {g z w a : L} (hg : IsPrimitiveRoot g (8 * m)) (hz : IsPrimitiveRoot z n)
    (hw : IsPrimitiveRoot w n) (ha : a ^ m = 2) :
    ∃ σ : L ≃ₐ[ℚ] L, σ z = w ∧ (∀ u : L, u ^ m = 1 → σ u = u) ∧
      (2 ∣ m → (σ a / a) ^ (m / 2) = 1) := by
  have hp : 0 < 8 * m := by positivity
  by_cases he : 2 ∣ m
  · have hu : IsPrimitiveRoot (g ^ m) 8 := IsPrimitiveRoot.pow hp hg (Nat.mul_comm 8 m)
    obtain ⟨σ,hσg,hσz⟩ := coprime_action hp hn (padded_coprime he hc) hg hz hw
    refine ⟨σ,hσz,?_,?_⟩
    · intro u h
      exact fixes_subroots hp hg σ hσg (dvd_mul_left m 8) h
    · intro _
      exact fixes_half_power he a ha σ (g ^ m) hu (by rw [map_pow, hσg])
  · have hu : IsPrimitiveRoot (g ^ 8) m := IsPrimitiveRoot.pow hp hg rfl
    obtain ⟨σ,hσu,hσz⟩ := coprime_action hm hn hc.symm hu hz hw
    refine ⟨σ,hσz,?_,fun h => False.elim (he h)⟩
    intro u h
    exact fixes_subroots hm hu σ hσu (dvd_refl m) h

private theorem fixed_radicals {L : Type} [Field L] [NumberField L] {m : ℕ}
    (hm : 0 < m) (a : L) (ha : a ^ m = 2)
    (γ : L ≃ₐ[ℚ] L) (hγa : γ a = a) (hγ : ∀ u : L, u ^ m = 1 → γ u = u)
    (b : L) (hb : b ^ m = 2) : γ b = b := by
  have ha0 : a ≠ 0 := by
    intro he
    rw [he, zero_pow hm.ne'] at ha
    exact (two_ne_zero : (2 : L) ≠ 0) ha.symm
  have hba : (b / a) ^ m = 1 := by
    rw [div_pow, hb, ha, div_self (two_ne_zero : (2 : L) ≠ 0)]
  have he := hγ _ hba
  rw [map_div₀, hγa] at he
  exact (div_left_inj' ha0).mp he

/-- Transitivity over the radical splitting field, including n = 1.
No squarefreeness restriction is used. -/
theorem full_orbit {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hc : Nat.Coprime n m)
    (hs : (Polynomial.X ^ m - Polynomial.C 2 : Polynomial L).Splits)
    {g z : L} (hg : IsPrimitiveRoot g (8 * m)) (hz : IsPrimitiveRoot z n) :
    ∀ w : L, IsPrimitiveRoot w n → ∃ γ : L ≃ₐ[ℚ] L,
      (∀ b ∈ IntermediateField.adjoin ℚ ((kummerPolynomial m 1).rootSet L : Set L),
        γ b = b) ∧ γ z = w := by
  obtain ⟨a,τ,ha,ht,hi⟩ := reflection hm hs
  have ha0 : a ≠ 0 := by
    intro heq
    rw [heq, zero_pow hm.ne'] at ha
    exact (two_ne_zero : (2 : L) ≠ 0) ha.symm
  intro w hw
  obtain ⟨σ,hσz,hσm,half⟩ := prescribe hm hn hc hg hz hw ha
  have hx : (σ a / a) ^ m = 1 := by
    rw [div_pow, ← map_pow, ha, map_ofNat, div_self (two_ne_zero : (2 : L) ≠ 0)]
  obtain ⟨ρ,hρa,hρ⟩ := square_correction hm a ha τ ht hi hs (σ a / a) hx half
  rw [div_mul_cancel₀ _ ha0] at hρa
  let γ := σ.trans ρ.symm
  have hγa : γ a = a := by
    change ρ.symm (σ a) = a
    rw [← hρa, ρ.symm_apply_apply]
  have hγ (u : L) (h : u ^ m = 1) : γ u = u := by
    change ρ.symm (σ u) = u
    rw [hσm _ h]
    exact (ρ.symm_apply_eq).mpr (hρ m hm u h).symm
  refine ⟨γ, fixes_base hm γ (fixed_radicals hm a ha γ hγa hγ), ?_⟩
  change ρ.symm (σ z) = w
  rw [hσz]
  exact (ρ.symm_apply_eq).mpr (hρ n hn w hw.pow_eq_one).symm

end FrontierPrime.DF
