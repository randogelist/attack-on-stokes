import BUGEAUD_DURAND.PrimeHitSandwich
import BUGEAUD_DURAND.EarlyEnvelope

/-! Transport the unconditional Farey packing and geometric energy
identities to the prime-only sublaw. No prime lower count or
equidistribution assertion is assumed or proved here. -/
namespace BugeaudDurand.PrimeCollision

open scoped BigOperators
open BugeaudDurand.Prefix BugeaudDurand.PrimeHitSandwich BugeaudDurand.CoarsePacking
open BugeaudDurand.WeightedFlow BugeaudDurand.FineTail BugeaudDurand.EarlyEnvelope
open BugeaudDurand.EarlyCollision

noncomputable section

theorem BD_prime_hit_le_full {m Q c : ℕ} (a : Word m) :
    primeHitMultiplicity Q c a ≤ hitMultiplicity Q c a := by
  classical
  unfold primeHitMultiplicity primeHitPairs hitMultiplicity
  exact Finset.card_filter_le _ _

theorem BD_prime_prefix_le_full {h m Q c : ℕ} (hh : h ≤ m) (w : Word h) :
    prefixMass hh (primeHitMultiplicity Q c) w ≤
      prefixMass hh (hitMultiplicity Q c) w := by
  unfold prefixMass
  exact Finset.sum_le_sum (fun a _ => BD_prime_hit_le_full a)

/-- The native full-hit packing cap applies a fortiori to prime hits. -/
theorem BD_prime_coarse_prefix_cap {h m Q c : ℕ} (hh : h ≤ m)
    (w : Word h) (hQ : 0 < Q) (hsep : 8*(c+1)*Q^2 < 3^h) :
    prefixMass hh (primeHitMultiplicity Q c) w ≤ 2*c+2 :=
  (BD_prime_prefix_le_full hh w).trans (BD_coarse_prefix_cap hh w hQ hsep)

theorem BD_prime_fine_collision_linear {h k m Q c : ℕ}
    (hh : h ≤ k) (hk : k ≤ m) (w : Word h)
    (hQ : 0 < Q) (hsep : 8*(c+1)*Q^2 < 3^k) :
    collisionCount hh hk (primeHitMultiplicity Q c) w ≤
      (2*c+2)*prefixMass (hh.trans hk) (primeHitMultiplicity Q c) w := by
  classical
  unfold collisionCount
  calc
    _ ≤ ∑ v ∈ extensions hh w, (2*c+2)*prefixMass hk (primeHitMultiplicity Q c) v := by
      apply Finset.sum_le_sum
      intro v hv
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (BD_prime_coarse_prefix_cap hk v hQ hsep)
    _ = _ := by
      rw [← Finset.mul_sum,← BD_prefix_partition hh hk]

theorem BD_prime_fine_collision_at {h b m Q c : ℕ} (hh : h ≤ b)
    (w : Word h) (hQ : 0 < Q) (hsep : 8*(c+1)*Q^2 < 3^b)
    {k : ℕ} (hbk : b ≤ k) (hkm : k ≤ m) :
    collisionAt (m := m) (primeHitMultiplicity Q c) w k ≤
      (2*c+2)*prefixMass ((hh.trans hbk).trans hkm) (primeHitMultiplicity Q c) w := by
  have hs : 8*(c+1)*Q^2 < 3^k :=
    hsep.trans_le (Nat.pow_le_pow_right (by norm_num) hbk)
  unfold collisionAt
  rw [dif_pos (hh.trans hbk),dif_pos hkm]
  exact BD_prime_fine_collision_linear (hh.trans hbk) hkm w hQ hs

/-- Prime-only fine tail: the same geometric energy bound as the full
reduced-hit law, now expressed in the smaller prime parent mass. -/
theorem BD_prime_weighted_fine_tail {h b m Q c : ℕ} (hh : h ≤ b) (hb : b ≤ m)
    (w : Word h) (u : ℝ) (hQ : 0 < Q)
    (hsep : 8*(c+1)*Q^2 < 3^b) :
    (∑ k ∈ Finset.Icc b m, weight h k u *
        (collisionAt (m := m) (primeHitMultiplicity Q c) w k : ℝ)) ≤
      ((2*c+2:ℕ):ℝ) * (prefixMass (hh.trans hb) (primeHitMultiplicity Q c) w : ℝ) *
        (∑ k ∈ Finset.Icc b m, weight h k u) := by
  classical
  calc
    _ ≤ ∑ k ∈ Finset.Icc b m, weight h k u *
        (((2*c+2:ℕ):ℝ) * (prefixMass (hh.trans hb) (primeHitMultiplicity Q c) w : ℝ)) := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hk
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
      have hs := BD_prime_fine_collision_at hh w hQ hsep hl hu
      exact_mod_cast hs
    _ = _ := by rw [← Finset.sum_mul,mul_comm]

/-- At prime-only stages, terminal abundance supplies the entire
fine energy tail. The terminal lower count is deliberately explicit. -/
theorem BD_prime_fine_tail_of_terminal {h b m Q c : ℕ}
    (hh : h ≤ b) (hb : b ≤ m) (w : Word h) (u K₀ : ℝ)
    (hu : 0 < u) (hQ : 0 < Q) (hsep : 8*(c+1)*Q^2 < 3^b)
    (hOcc : weight h m u ≤ K₀*(prefixMass (hh.trans hb) (primeHitMultiplicity Q c) w:ℝ)) :
    (∑ k ∈ Finset.Icc b m, weight h k u *
        (collisionAt (m := m) (primeHitMultiplicity Q c) w k : ℝ)) ≤
      (((2*c+2:ℕ):ℝ)*K₀/(1-(3:ℝ)^(-u))) *
        (prefixMass (hh.trans hb) (primeHitMultiplicity Q c) w : ℝ)^2 := by
  let H : ℝ := (prefixMass (hh.trans hb) (primeHitMultiplicity Q c) w : ℝ)
  let A : ℝ := ((2*c+2:ℕ):ℝ)
  let D : ℝ := 1-(3:ℝ)^(-u)
  have hH : 0 ≤ H := Nat.cast_nonneg _
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hD : 0 < D := by
    dsimp [D]
    have he : (3:ℝ)^(-u) < 1 := by
      rw [← Real.rpow_zero (3:ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    linarith
  calc
    _ ≤ A*H*(∑ k ∈ Finset.Icc b m, weight h k u) :=
      BD_prime_weighted_fine_tail hh hb w u hQ hsep
    _ ≤ A*H*(weight h m u/D) :=
      mul_le_mul_of_nonneg_left (BD_weighted_tail_geometric hh hb u hu) (mul_nonneg hA hH)
    _ ≤ A*H*((K₀*H)/D) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hOcc hD.le) (mul_nonneg hA hH)
    _ = _ := by dsimp [A,H,D]; ring

/-- The selected prime-only relative count and abundance control
reconstruct the local weighted energy bound with the same explicit K. -/
theorem BD_prime_local_of_envelope {h b m Q c : ℕ}
    (hh : h ≤ b) (hb : b ≤ m) (w : Word h)
    (u v K₀ C : ℝ) (hu : 0 < u) (hv : u < v) (hC : 0 ≤ C)
    (hQ : 0 < Q) (hsep : 8*(c+1)*Q^2 < 3^b)
    (hPos : 0 < prefixMass (hh.trans hb) (primeHitMultiplicity Q c) w)
    (hOcc : weight h m u ≤ K₀*(prefixMass (hh.trans hb) (primeHitMultiplicity Q c) w:ℝ))
    (hcap : ∀ (k : ℕ) (h1 : h ≤ k) (h2 : k < b), ∀ a ∈ extensions h1 w,
        (prefixMass (h2.le.trans hb) (primeHitMultiplicity Q c) a : ℝ) ≤
          exponentialEnvelope h C v k *
            (prefixMass (hh.trans hb) (primeHitMultiplicity Q c) w : ℝ)) :
    LocalCollisionEstimate (hh.trans hb) (primeHitMultiplicity Q c) w u
      (C/(1-(3:ℝ)^(u-v))+((2*c+2:ℕ):ℝ)*K₀/(1-(3:ℝ)^(-u))) := by
  classical
  refine ⟨hPos,?_⟩
  let H : ℝ := (prefixMass (hh.trans hb) (primeHitMultiplicity Q c) w : ℝ)
  let F (k : ℕ) : ℝ := weight h k u *
    (collisionAt (m := m) (primeHitMultiplicity Q c) w k : ℝ)
  have hearly : (∑ k ∈ Finset.Ico h b, F k) ≤ C/(1-(3:ℝ)^(u-v))*H^2 :=
    (BD_early_energy_envelope hh hb (primeHitMultiplicity Q c) w u
      (exponentialEnvelope h C v) hcap).trans
      (mul_le_mul_of_nonneg_right (BD_early_envelope_sum C u v hC hv) (sq_nonneg _))
  have hfine := BD_prime_fine_tail_of_terminal hh hb w u K₀ hu hQ hsep hOcc
  have hdis : Disjoint (Finset.Ico h b) (Finset.Icc b m) := by
    refine Finset.disjoint_left.mpr ?_
    intro k hk hk'
    have h1 := (Finset.mem_Ico.mp hk).2
    have h2 := (Finset.mem_Icc.mp hk').1
    omega
  have hsplit : Finset.Ico h b ∪ Finset.Icc b m = Finset.Icc h m := by
    ext k
    simp only [Finset.mem_union,Finset.mem_Ico,Finset.mem_Icc]
    omega
  change (∑ k ∈ Finset.Icc h m, F k) ≤ _
  rw [← hsplit,Finset.sum_union hdis]
  calc
    _ ≤ C/(1-(3:ℝ)^(u-v))*H^2+
        (((2*c+2:ℕ):ℝ)*K₀/(1-(3:ℝ)^(-u)))*H^2 :=
      add_le_add hearly hfine
    _ = _ := by dsimp [H]; ring

#print axioms BD_prime_prefix_le_full
#print axioms BD_prime_coarse_prefix_cap
#print axioms BD_prime_fine_collision_linear
#print axioms BD_prime_fine_tail_of_terminal
#print axioms BD_prime_local_of_envelope

end
end BugeaudDurand.PrimeCollision
