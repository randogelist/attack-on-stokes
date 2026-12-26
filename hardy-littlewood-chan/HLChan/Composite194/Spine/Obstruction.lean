import HLChan.Composite194.Spine.Norm
import HLChan.Composite194.Spine.Translation

/-!
A prime covering every residue kills the corresponding Euler factor.
Once the roughness cutoff includes that prime, all rough weights vanish.
The existing uniform removal estimate then bounds the entire Chan error.
-/

set_option autoImplicit false
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open MasterPackage.HardyLittlewood.ChanEndpoints
open scoped Classical BigOperators Topology

namespace MasterPackage.HardyLittlewood.Composite194

theorem singularSeries_zero_of_cover {s : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (hcover : ∀ n : ℕ, ∃ i ∈ s, (n + i) % p = 0) :
    (ShiftPattern.mk s).singularSeries = 0 := by
  let H := ShiftPattern.mk s
  have hfull : H.toAffineSystem.localRootCount p = p := by
    have hall : ∀ r ∈ Finset.range p, ∃ L ∈ H.toAffineSystem.forms, L.eval r % p = 0 := by
      intro r _
      obtain ⟨i, hi, hz⟩ := hcover r
      refine ⟨⟨1, i⟩, ?_, ?_⟩
      · change (⟨1, i⟩ : AffineForm) ∈ s.image (fun j => (⟨1, j⟩ : AffineForm))
        exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
      · simpa only [AffineForm.eval, one_mul] using hz
    unfold FiniteAffineSystem.localRootCount
    rw [Finset.filter_true_of_mem hall, Finset.card_range]
  have hzero : H.toAffineSystem.singularFactor p = 0 := by
    have hn : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [FiniteAffineSystem.singularFactor, if_pos hp, hfull, div_self hn,
      sub_self, zero_div]
  change (∏' i : ℕ, H.toAffineSystem.singularFactor i) = 0
  exact tprod_of_exists_eq_zero ⟨p, hzero⟩

theorem roughWeight_zero_of_cover {s : Finset ℕ} {p x : ℕ} (hp : p.Prime)
    (hcut : p ≤ cut x) (hcover : ∀ n : ℕ, ∃ i ∈ s, (n + i) % p = 0) (n : ℕ) :
    roughWeight s x n = 0 := by
  obtain ⟨i, hi, hz⟩ := hcover (n + 1)
  have hd : n + 1 + i ∣ tupleProduct s n :=
    Finset.dvd_prod_of_mem (fun j => n + 1 + j) hi
  have hdiv : p ∣ tupleProduct s n := dvd_trans (Nat.dvd_iff_mod_eq_zero.mpr hz) hd
  have hsmall := (Nat.minFac_le_of_dvd hp.two_le hdiv).trans hcut
  rw [roughWeight, if_neg (not_lt.mpr hsmall), mul_zero]

/-- The threshold is uniform in the obstructed shift list and covering prime. -/
theorem obstructed_uniform (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ s ∈ box k x,
      (∃ p : ℕ, p.Prime ∧ p ≤ k ∧ ∀ n : ℕ, ∃ i ∈ s, (n + i) % p = 0) →
        chanError ⟨s⟩ x ^ 2 ≤ (x : ℝ) ^ (1 + ε) := by
  filter_upwards [ChanEndpoints.rough_uniform k hk (ε / 2) (half_pos he),
    eventually_ge_atTop (k * k)] with x hu hx
  intro s hs ho
  obtain ⟨p, hp, hpk, hcover⟩ := ho
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
  have hkcut : k ≤ cut x := by
    unfold cut
    exact Nat.le_sqrt.mpr (by omega)
  have hz : (∑ n ∈ Finset.Icc 1 x, roughWeight s x n) = 0 :=
    Finset.sum_eq_zero fun n _ => roughWeight_zero_of_cover hp (hpk.trans hkcut) hcover n
  have hb : |chanError ⟨s⟩ x| ≤ (x : ℝ) ^ ((1 / 2 : ℝ) + ε / 2) := by
    have h := hu s hsub hcard
    rw [hz] at h
    rw [chanError, singularSeries_zero_of_cover hp hcover, mul_zero]
    exact h
  calc
    _ = |chanError ⟨s⟩ x| ^ 2 := (sq_abs _).symm
    _ ≤ ((x : ℝ) ^ ((1 / 2 : ℝ) + ε / 2)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hb _
    _ = _ := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg x)]
      rw [show ((1 / 2 : ℝ) + ε / 2) * ((2 : ℕ) : ℝ) = 1 + ε by push_cast; ring]

end MasterPackage.HardyLittlewood.Composite194
