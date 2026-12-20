import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CofinalCertificates.Spine.Window
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CofinalCertificates.Spine.Average

/-! # Choosing separated cutoffs from a one-sided bound on the signed sum -/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

def Separated (k : ℕ → ℕ) : Prop :=
  (∀ i, 2 ≤ k i) ∧ (∀ i, 4 * (k i)^4 ≤ (k (i+1))^3)

def windowMass (k : ℕ → ℕ) (i : ℕ) : ℝ := 1 + (energy (k i) : ℝ)

theorem windowMass_pos (k : ℕ → ℕ) (i : ℕ) : 0 < windowMass k i := by
  have he : (0 : ℝ) ≤ energy (k i) := by exact_mod_cast energy_nonneg (k i)
  exact add_pos_of_pos_of_nonneg zero_lt_one he

theorem separated_of_bounded {B : ℚ} (h : ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ cross n ≤ B) :
    ∃ k : ℕ → ℕ, Separated k ∧ ∀ i, cross (k i) ≤ B := by
  choose f hf using fun M : ℕ => h (max 2 M)
  let k : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (f 0) (fun _ n => f (4 * n^4))
  have hs (i : ℕ) : k (i+1) = f (4 * (k i)^4) := rfl
  have hp (i : ℕ) : 2 ≤ k i ∧ cross (k i) ≤ B := by
    cases i with
    | zero => exact ⟨(le_max_left _ _).trans (hf 0).1, (hf 0).2⟩
    | succ i =>
      rw [hs]
      exact ⟨(le_max_left _ _).trans (hf _).1, (hf _).2⟩
  refine ⟨k, ⟨fun i => (hp i).1, ?_⟩, fun i => (hp i).2⟩
  intro i
  have hu : 4 * (k i)^4 ≤ k (i+1) := by
    rw [hs]
    exact (le_max_right _ _).trans (hf (4 * (k i)^4)).1
  refine hu.trans ?_
  simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < k (i+1) from
    lt_of_lt_of_le (by decide : 0 < 2) (hp (i + 1)).1) (show 1 ≤ 3 by decide)

theorem unboundedMass_of_bounded {B : ℚ} {k : ℕ → ℕ}
    (hk : Separated k) (hb : ∀ i, cross (k i) ≤ B) :
    UnboundedMass (cutoffMass (windowMass k)) := by
  let C : ℝ := 5/4 + (B : ℝ)
  have hc (i : ℕ) : windowMass k i ≤ C := by
    have hu := hb i
    unfold cross at hu
    have he : energy (k i) ≤ 1/4 + B := by linarith only [hu, diagonal_lt (hk.1 i)]
    have he' := (Rat.cast_le (K := ℝ)).mpr he
    push_cast at he'
    unfold windowMass C
    linarith only [he']
  have hp := (windowMass_pos k 0).trans_le (hc 0)
  intro R
  obtain ⟨J, hJ⟩ := exists_nat_gt (max 0 (R * C))
  have h0 := (le_max_left _ _).trans_lt hJ
  have h1 := (le_max_right _ _).trans_lt hJ
  refine ⟨J, Nat.cast_pos.mp h0, ?_⟩
  calc
    R < (J : ℝ) / C := (lt_div_iff₀ hp).mpr h1
    _ = ∑ _i ∈ Finset.range J, 1 / C := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      one_div_le_one_div_of_le (windowMass_pos k i) (hc i)

/-- The analytic estimate (119) on all separated sequences suffices for
this alternative, stronger arithmetic test. -/
theorem certificates_of_bounded (ha : BaseEnergy exactMass)
    (hav : ∀ k, Separated k → AverageBound (cutoffMass (windowMass k)))
    {B : ℚ} (h : ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ cross n ≤ B) : CofinalCertificates := by
  obtain ⟨k, hk, hb⟩ := separated_of_bounded h
  exact certificates_of_average_bound ha (hav k hk) (unboundedMass_of_bounded hk hb)

end PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

end
