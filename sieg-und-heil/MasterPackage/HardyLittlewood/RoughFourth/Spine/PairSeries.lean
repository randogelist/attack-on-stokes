import MasterPackage.HardyLittlewood.main

/-!
# The native two-shift singular series

Evenness provides an admissible residue at 2. At primes above the
positive gap, the two distinct roots are 0 and p − h. Consequently
the Euler factors agree with the twin factors outside a finite set.
-/

set_option autoImplicit false
noncomputable section

open Filter
open MasterPackage.ChallengerDefinitions
open MasterPackage.ArithmeticSpecialisations
open MasterPackage.AffineSingularSeriesPositivityV33

namespace MasterPackage.HardyLittlewood.RoughFourth

private theorem pair_allowed_residue {h p : ℕ} (he : 2 ∣ h) (hp : p.Prime) :
    ∃ r : ℕ, r < p ∧ r % p ≠ 0 ∧ (r + h) % p ≠ 0 := by
  have hp2 := hp.two_le
  have h1 : 1 < p := by omega
  by_cases hbad : (1 + h) % p = 0
  · have hp3 : 3 ≤ p := by
      by_contra! hlt
      have heq : p = 2 := by omega
      subst p
      omega
    have h2 : 2 < p := by omega
    refine ⟨2, h2, ?_, ?_⟩
    · rw [Nat.mod_eq_of_lt h2]
      decide
    · rw [show 2 + h = (1 + h) + 1 by omega, Nat.add_mod, hbad, zero_add,
        Nat.mod_mod, Nat.mod_eq_of_lt h1]
      decide
  · exact ⟨1, h1, by rw [Nat.mod_eq_of_lt h1]; decide, hbad⟩

/-- A residue avoiding both shifts exists at every prime for every even gap. -/
theorem pair_admissible {h : ℕ} (he : 2 ∣ h) : (pairPattern h).Admissible := by
  classical
  intro p hp
  obtain ⟨r, hr, h0, hh⟩ := pair_allowed_residue he hp
  refine ⟨r, hr, ?_⟩
  intro L hL
  change L ∈ ((pairPattern h).shifts.image (fun a => (⟨1, a⟩ : AffineForm))) at hL
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hL
  simp only [pairPattern, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · simpa [AffineForm.eval] using h0
  · simpa [AffineForm.eval] using hh

private theorem pair_forms_card {h : ℕ} (hh : 0 < h) :
    (pairPattern h).toAffineSystem.forms.card = 2 := by
  classical
  change (({0, h} : Finset ℕ).image (fun a => (⟨1, a⟩ : AffineForm))).card = 2
  rw [Finset.card_image_of_injective]
  · exact Finset.card_pair hh.ne
  · intro a b hab
    exact congrArg AffineForm.intercept hab

/-- Above the gap, the two distinct residue classes give the entire local obstruction. -/
theorem pair_roots_above_gap {h p : ℕ} (hh : 0 < h) (he : 2 ∣ h)
    (hp : p.Prime) (hph : h < p) :
    (pairPattern h).toAffineSystem.localRootCount p = 2 := by
  classical
  have hupper := localRootCount_le_card
    (pairPattern h).toAffineSystem (pair_admissible he) p hp
  rw [pair_forms_card hh] at hupper
  apply le_antisymm hupper
  unfold FiniteAffineSystem.localRootCount
  have hsub : ({0, p - h} : Finset ℕ) ⊆
      (Finset.range p).filter
        (fun r => ∃ L ∈ (pairPattern h).toAffineSystem.forms, L.eval r % p = 0) := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr hp.pos, ⟨⟨1, 0⟩, ?_, ?_⟩⟩
      · change (⟨1, 0⟩ : AffineForm) ∈
          ((pairPattern h).shifts.image (fun a => (⟨1, a⟩ : AffineForm)))
        exact Finset.mem_image.mpr ⟨0, by simp [pairPattern], rfl⟩
      · simp [AffineForm.eval]
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (by omega), ⟨⟨1, h⟩, ?_, ?_⟩⟩
      · change (⟨1, h⟩ : AffineForm) ∈
          ((pairPattern h).shifts.image (fun a => (⟨1, a⟩ : AffineForm)))
        exact Finset.mem_image.mpr ⟨h, by simp [pairPattern], rfl⟩
      · have heq : (⟨1, h⟩ : AffineForm).eval (p - h) = p := by
          simp only [AffineForm.eval, one_mul]
          omega
        rw [heq, Nat.mod_self]
  have hc := Finset.card_le_card hsub
  have hne : (0 : ℕ) ≠ p - h := by omega
  rw [Finset.card_pair hne] at hc
  exact hc

theorem pair_factor_eq_twin {h p : ℕ} (hh : 0 < h) (he : 2 ∣ h)
    (hph : h < p) (hp3 : 3 ≤ p) :
    (pairPattern h).toAffineSystem.singularFactor p =
      (pairPattern 2).toAffineSystem.singularFactor p := by
  by_cases hp : p.Prime
  · simp only [FiniteAffineSystem.singularFactor, if_pos hp,
      pair_roots_above_gap hh he hp hph, pair_forms_card hh,
      twin_root_count_odd_prime p hp hp3, twin_forms_card]
  · simp only [FiniteAffineSystem.singularFactor, if_neg hp]

/-- Every positive even gap has a convergent Euler product in the native formulation. -/
theorem pair_converges {h : ℕ} (hh : 0 < h) (he : 2 ∣ h) :
    (pairPattern h).SingularSeriesConverges := by
  change Multipliable (pairPattern h).toAffineSystem.singularFactor
  let f := (pairPattern h).toAffineSystem.singularFactor
  have hmajor : Summable (fun n : ℕ => 4 / (n : ℝ) ^ 2) := by
    have hs : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by decide)
    simpa only [div_eq_mul_inv] using hs.mul_left 4
  have hnorm : Summable (fun n : ℕ => ‖f n - 1‖) := by
    rw [← summable_nat_add_iff (h + 3)] at hmajor ⊢
    refine hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro n
    rw [Real.norm_eq_abs]
    unfold f
    rw [pair_factor_eq_twin hh he]
    · exact twin_factor_abs_defect _
    · omega
    · omega
  have hsum : Summable (fun n : ℕ => f n - 1) := hnorm.of_norm
  have hlog : Summable (fun n : ℕ => Real.log (f n)) := by
    convert Real.summable_log_one_add_of_summable hsum using 1
    funext n
    congr 1
    ring
  exact Real.multipliable_of_summable_log
    (singularFactor_pos (pairPattern h).toAffineSystem (pair_admissible he)) hlog

end MasterPackage.HardyLittlewood.RoughFourth
