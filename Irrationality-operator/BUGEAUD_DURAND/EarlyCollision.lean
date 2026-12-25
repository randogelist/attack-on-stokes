import BUGEAUD_DURAND.FineTail

/-! The two arithmetic sides of the local B3 energy bound:
linear prefix occupancy caps at early depths, and terminal occupancy
after rational separation. No cofinal arithmetic existence is asserted. -/
namespace BugeaudDurand.EarlyCollision

open scoped BigOperators
open BugeaudDurand.Prefix BugeaudDurand.WeightedFlow BugeaudDurand.FineTail

noncomputable section

/-- A pointwise cap on descendant prefix masses controls quadratic
collision; this is a finite identity/inequality for every hit law. -/
theorem BD_collision_linear_cap {h k m : ℕ} (hh : h ≤ k) (hk : k ≤ m)
    (W : Word m → ℕ) (w : Word h) (A : ℝ)
    (hcap : ∀ v ∈ extensions hh w, (prefixMass hk W v : ℝ) ≤ A) :
    (collisionCount hh hk W w : ℝ) ≤
      A*(prefixMass (hh.trans hk) W w : ℝ) := by
  classical
  have he : (∑ v ∈ extensions hh w, (prefixMass hk W v : ℝ)) =
      (prefixMass (hh.trans hk) W w : ℝ) := by
    exact_mod_cast (BD_prefix_partition hh hk W w).symm
  unfold collisionCount
  push_cast
  calc
    _ ≤ ∑ v ∈ extensions hh w, A*(prefixMass hk W v : ℝ) := by
      apply Finset.sum_le_sum
      intro v hv
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hcap v hv) (Nat.cast_nonneg _)
    _ = _ := by rw [← Finset.mul_sum,he]

/-- Every early level is controlled by one first-moment relative
occupancy envelope, with no quadratic arithmetic assumption needed. -/
theorem BD_early_energy_envelope {h b m : ℕ} (hh : h ≤ b) (hb : b ≤ m)
    (W : Word m → ℕ) (w : Word h) (u : ℝ) (e : ℕ → ℝ)
    (hcap : ∀ (k : ℕ) (h1 : h ≤ k) (h2 : k < b),
      ∀ v ∈ extensions h1 w,
        (prefixMass (h2.le.trans hb) W v : ℝ) ≤
          e k*(prefixMass (hh.trans hb) W w : ℝ)) :
    (∑ k ∈ Finset.Ico h b, weight h k u * (collisionAt W w k : ℝ)) ≤
      (∑ k ∈ Finset.Ico h b, weight h k u * e k) *
        (prefixMass (hh.trans hb) W w : ℝ)^2 := by
  classical
  let H : ℝ := (prefixMass (hh.trans hb) W w : ℝ)
  calc
    _ ≤ ∑ k ∈ Finset.Ico h b, (weight h k u*e k)*H^2 := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hk
      have hm := hu.le.trans hb
      have hcollision : (collisionAt W w k : ℝ) ≤ e k*H^2 := by
        unfold collisionAt
        rw [dif_pos hl,dif_pos hm]
        calc
          _ ≤ (e k*H)*H :=
            BD_collision_linear_cap hl hm W w (e k*H) (hcap k hl hu)
          _ = _ := by ring
      calc
        _ ≤ weight h k u*(e k*H^2) :=
          mul_le_mul_of_nonneg_left hcollision (Real.rpow_nonneg (by norm_num) _)
        _ = _ := by ring
    _ = _ := by rw [← Finset.sum_mul]

/-- Exact sufficient split for the actual local B3 endpoint. Only
early first-moment caps and terminal occupancy need arithmetic input.
The fine collision tail is supplied by the separation operator. -/
theorem BD_local_collision_of_early_terminal {h b m Q c : ℕ}
    (hh : h ≤ b) (hb : b ≤ m) (w : Word h)
    (u K₀ K₁ : ℝ) (e : ℕ → ℝ)
    (hu : 0 < u) (hQ : 0 < Q) (hscale : 8*(c+1)*Q^2 < 3^b)
    (hPos : 0 < prefixMass (hh.trans hb) (hitMultiplicity Q c) w)
    (hOcc : weight h m u ≤ K₀*(prefixMass (hh.trans hb) (hitMultiplicity Q c) w:ℝ))
    (hcap : ∀ (k : ℕ) (h1 : h ≤ k) (h2 : k < b), ∀ v ∈ extensions h1 w,
        (prefixMass (h2.le.trans hb) (hitMultiplicity Q c) v : ℝ) ≤
          e k*(prefixMass (hh.trans hb) (hitMultiplicity Q c) w : ℝ))
    (hE : (∑ k ∈ Finset.Ico h b, weight h k u * e k) ≤ K₁) :
    LocalCollisionEstimate (hh.trans hb) (hitMultiplicity Q c) w u
      (K₁+((2*c+2:ℕ):ℝ)*K₀/(1-(3:ℝ)^(-u))) := by
  classical
  refine ⟨hPos,?_⟩
  let H : ℝ := (prefixMass (hh.trans hb) (hitMultiplicity Q c) w : ℝ)
  let F (k : ℕ) : ℝ := weight h k u *
    (collisionAt (m := m) (hitMultiplicity Q c) w k : ℝ)
  have hearly : (∑ k ∈ Finset.Ico h b, F k) ≤ K₁*H^2 :=
    (BD_early_energy_envelope hh hb (hitMultiplicity Q c) w u e hcap).trans
      (mul_le_mul_of_nonneg_right hE (sq_nonneg _))
  have hfine := BD_fine_tail_of_terminal_occupancy hh hb w u K₀ hu hQ hscale hOcc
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
    _ ≤ K₁*H^2+(((2*c+2:ℕ):ℝ)*K₀/(1-(3:ℝ)^(-u)))*H^2 :=
      add_le_add hearly hfine
    _ = _ := by dsimp [H]; ring

#print axioms BD_collision_linear_cap
#print axioms BD_early_energy_envelope
#print axioms BD_local_collision_of_early_terminal

end
end BugeaudDurand.EarlyCollision
