import BUGEAUD_DURAND.EarlyCollision

/-! A summable first-moment envelope suffices for early collision.
This packages the exponent slack analytically, without asserting that
the arithmetic hit law realizes the envelope. -/
namespace BugeaudDurand.EarlyEnvelope

open scoped BigOperators
open BugeaudDurand.Prefix BugeaudDurand.WeightedFlow
open BugeaudDurand.FineTail BugeaudDurand.EarlyCollision

noncomputable section

def exponentialEnvelope (h : ℕ) (C v : ℝ) (k : ℕ) : ℝ :=
  C*(3:ℝ)^(-v*((k-h:ℕ):ℝ))

theorem BD_weight_envelope_product (h k : ℕ) (C u v : ℝ) :
    weight h k u * exponentialEnvelope h C v k =
      C*((3:ℝ)^(u-v))^(k-h) := by
  unfold weight exponentialEnvelope
  rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 3)]
  calc
    _ = C*((3:ℝ)^(u*((k-h:ℕ):ℝ)) * (3:ℝ)^(-v*((k-h:ℕ):ℝ))) := by ring
    _ = _ := by
      rw [← Real.rpow_add (by norm_num : (0:ℝ) < 3)]
      congr 1
      congr 1
      ring

/-- Summation over the early arithmetic depths is independent of h,b
when the first-moment occupancy decays with exponent v>u. -/
theorem BD_early_envelope_sum {h b : ℕ} (C u v : ℝ)
    (hC : 0 ≤ C) (hslack : u < v) :
    (∑ k ∈ Finset.Ico h b, weight h k u *
        exponentialEnvelope h C v k) ≤ C/(1-(3:ℝ)^(u-v)) := by
  classical
  let r : ℝ := (3:ℝ)^(u-v)
  have hr : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr' : r < 1 := by
    change (3:ℝ)^(u-v) < 1
    rw [← Real.rpow_zero (3:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hinj : ∀ a ∈ Finset.Ico h b, ∀ a' ∈ Finset.Ico h b,
      a-h = a'-h → a=a' := by
    intro a ha a' ha' he
    have h1 := (Finset.mem_Ico.mp ha).1
    have h2 := (Finset.mem_Ico.mp ha').1
    omega
  have himg : (Finset.Ico h b).image (fun k => k-h) ⊆ Finset.range (b-h) := by
    intro l hl
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hl
    have h := Finset.mem_Ico.mp hk
    exact Finset.mem_range.mpr (by omega)
  have hsum : (∑ k ∈ Finset.Ico h b, r^(k-h)) ≤ 1/(1-r) := by
    calc
      _ = ∑ l ∈ (Finset.Ico h b).image (fun k => k-h), r^l :=
        (Finset.sum_image hinj).symm
      _ ≤ ∑ l ∈ Finset.range (b-h), r^l :=
        Finset.sum_le_sum_of_subset_of_nonneg himg (fun i _ _ => pow_nonneg hr i)
      _ ≤ _ := BD_geom_sum_cap r hr hr' _
  calc
    _ = ∑ k ∈ Finset.Ico h b, C*r^(k-h) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact BD_weight_envelope_product h k C u v
    _ = C*(∑ k ∈ Finset.Ico h b, r^(k-h)) := by rw [Finset.mul_sum]
    _ ≤ C*(1/(1-r)) := mul_le_mul_of_nonneg_left hsum hC
    _ = _ := by dsimp [r]; ring

/-- Explicit sufficient local arithmetic target: first-moment
exponential occupancy at early levels and a terminal lower count.
No quadratic collision hypothesis is present. -/
theorem BD_local_collision_of_exponential_envelope {h b m Q c : ℕ}
    (hh : h ≤ b) (hb : b ≤ m) (w : Word h)
    (u v K₀ C : ℝ) (hu : 0 < u) (hv : u < v) (hC : 0 ≤ C)
    (hQ : 0 < Q) (hscale : 8*(c+1)*Q^2 < 3^b)
    (hPos : 0 < prefixMass (hh.trans hb) (hitMultiplicity Q c) w)
    (hOcc : weight h m u ≤ K₀*(prefixMass (hh.trans hb) (hitMultiplicity Q c) w:ℝ))
    (hcap : ∀ (k : ℕ) (h1 : h ≤ k) (h2 : k < b), ∀ a ∈ extensions h1 w,
        (prefixMass (h2.le.trans hb) (hitMultiplicity Q c) a : ℝ) ≤
          exponentialEnvelope h C v k *
            (prefixMass (hh.trans hb) (hitMultiplicity Q c) w : ℝ)) :
    LocalCollisionEstimate (hh.trans hb) (hitMultiplicity Q c) w u
      (C/(1-(3:ℝ)^(u-v))+((2*c+2:ℕ):ℝ)*K₀/(1-(3:ℝ)^(-u))) :=
  BD_local_collision_of_early_terminal hh hb w u K₀ _ (exponentialEnvelope h C v)
    hu hQ hscale hPos hOcc hcap (BD_early_envelope_sum C u v hC hv)

#print axioms BD_weight_envelope_product
#print axioms BD_early_envelope_sum
#print axioms BD_local_collision_of_exponential_envelope

end
end BugeaudDurand.EarlyEnvelope
