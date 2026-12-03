import Spine.Bridges.D1DefectRadius
import Spine.Bridges.D1AmplitudeData
import Spine.Bridges.D1GGHClosure

/-! Continuation along an amplitude ray using the CE08 exact-reference radius.
All action bounds below are required only at amplitudes already admitted on
the fixed slab. The size of the datum, product constant and bound can vary
with the domain, dimension, horizon and datum. -/

namespace AttackOnStokes.Bridges.D1_TRANSFER

open ModifiedNSE ModifiedNSE.AllDimensions Set

/-- Native calibration on one ray. The action is defined only for an admitted
centre. In the CE08 application `size` is the critical norm of the datum,
`D` is the product constant, and `admit` is the strict exact-reference estimate. -/
structure SlabRay (P : ℝ → Prop) (ν : ℝ) where
  size : ℝ
  size_nonneg : 0 ≤ size
  D : ℝ
  D_pos : 0 < D
  action : (x : ℝ) → P x → ℝ
  seed : P 0
  admit : ∀ {x y : ℝ}, x ∈ Icc 0 1 → (hx : P x) → y ∈ Icc 0 1 →
    |y - x| * size < defectRadius ν D (action x hx) → P y

variable {P : ℝ → Prop} {ν : ℝ}

/-- The bound may depend on the ray and the horizon. -/
def SlabRay.Bounded (ray : SlabRay P ν) : Prop :=
  ∃ B : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ∀ hx : P x, ray.action x hx ≤ B

/-- For any target amplitude θ, m equal increments suffice whenever their
worst-case size is strictly smaller than the guaranteed radius. -/
theorem SlabRay.admit_in_steps (ray : SlabRay P ν)
    {r : ℝ} (radius : ∀ x ∈ Icc (0 : ℝ) 1, ∀ hx : P x, r ≤ defectRadius ν ray.D (ray.action x hx))
    {m : ℕ} (hm : 0 < m) (steps : ray.size < (m : ℝ) * r)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) : P θ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let x (j : ℕ) : ℝ := ((j : ℝ) * θ) / (m : ℝ)
  have inside {j : ℕ} (hj : j ≤ m) : x j ∈ Icc (0 : ℝ) 1 := by
    have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
    refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) hθ.1) hm'.le, ?_⟩
    apply (div_le_iff₀ hm').mpr
    simpa using (mul_le_mul_of_nonneg_left hθ.2 (Nat.cast_nonneg j)).trans
      (by simpa using hj' : (j : ℝ) * 1 ≤ 1 * m)
  have reached (j : ℕ) (hj : j ≤ m) : P (x j) := by
    induction j with
    | zero => simpa [x] using ray.seed
    | succ j ih =>
      have hprev := Nat.le_trans (Nat.le_succ j) hj
      have ha := ih hprev
      apply ray.admit (inside hprev) ha (inside hj)
      have hd : x (j+1) - x j = θ / m := by simp only [x, Nat.cast_add, Nat.cast_one]; ring
      rw [hd, abs_of_nonneg (div_nonneg hθ.1 hm'.le)]
      calc
        θ / (m : ℝ) * ray.size = θ * ray.size / m := by ring
        _ ≤ ray.size / m := div_le_div_of_nonneg_right
          (by simpa using mul_le_mul_of_nonneg_right hθ.2 ray.size_nonneg) hm'.le
        _ < r := (div_lt_iff₀ hm').mpr (by simpa [mul_comm] using steps)
        _ ≤ _ := radius _ (inside hprev) ha
  have last : x m = θ := by dsimp [x]; field_simp
  exact last ▸ reached m le_rfl

theorem SlabRay.covers_segment (ray : SlabRay P ν) (hν : 0 < ν)
    (bounded : ray.Bounded) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) : P θ := by
  obtain ⟨B, bound⟩ := bounded
  have hr := defectRadius_pos hν ray.D_pos B
  obtain ⟨n, hn⟩ := exists_nat_gt (ray.size / defectRadius ν ray.D B)
  have hstep := (div_lt_iff₀ hr).mp hn
  apply ray.admit_in_steps
    (fun x hx hp => defectRadius_antitone hν ray.D_pos (bound x hx hp))
    (Nat.zero_lt_succ n) _ hθ
  exact hstep.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hr.le)

/-- In the planar energy model, one finite step count works for every target
on the segment. The physical energy-action estimate is an explicit input. -/
theorem SlabRay.admit_planar_in_steps (ray : SlabRay P ν) (hν : 0 < ν)
    {L T : ℝ} (hL : 0 ≤ L)
    (energy : ∀ x ∈ Icc (0 : ℝ) 1, ∀ hx : P x,
      Nonempty (PlanarSlabEnergy ν T (x * L) (ray.action x hx)))
    {m : ℕ} (hm : 0 < m)
    (steps : ray.size < (m : ℝ) * (ν / (4 * ray.D) * Real.exp (-(54 * ray.D^4 * L^4 / ν^4))))
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) : P θ :=
  ray.admit_in_steps (fun x hx hp => two_dimensional_ray_radius hν ray.D_pos hx hL
    ((energy x hx hp).elim fun p => p.action_le))
    hm steps hθ

/-- A missing endpoint forces arbitrarily large action on admitted centres. -/
theorem SlabRay.unbounded_of_missing (ray : SlabRay P ν) (hν : 0 < ν) (miss : ¬ P 1)
    (B : ℝ) : ∃ x ∈ Icc (0 : ℝ) 1, ∃ hx : P x, B < ray.action x hx := by
  by_contra! h
  exact miss (ray.covers_segment hν ⟨B, h⟩ ⟨zero_le_one, le_rfl⟩)

/-- A bounded CE08 continuation estimate for each native datum and horizon
supplies both M7 hypotheses and hence both global regularity assertions. -/
theorem nse_closure_of_bounded_rays {d : ℕ} (hν : 0 < ν) (fronts : NativeFronts d ν)
    (R : (n : ℕ) → GGHRegularRetraction (Euclidean.Datum d) (WholeSlab ν n))
    (T : (n : ℕ) → GGHRegularRetraction (PeriodicDatum d) (TorusSlab ν n))
    (whole : ∀ n (a : Euclidean.Datum d),
      ∃ ray : SlabRay (fun x => WholeSlab ν n (wholeAmplitude a x)) ν, ray.Bounded)
    (torus : ∀ n (a : PeriodicDatum d),
      ∃ ray : SlabRay (fun x => TorusSlab ν n (torusAmplitude a x)) ν, ray.Bounded) :
    NSE_A d ν ∧ NSE_B d ν := by
  apply nse_closure_of_m7 fronts R T
  · intro n
    apply (GGH_RETRACTION_ID_IFF_CLOSURE (R n)).mpr
    intro a
    obtain ⟨ray, bound⟩ := whole n a
    simpa only [wholeAmplitude_one] using ray.covers_segment hν bound
      (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
  · intro n
    apply (GGH_RETRACTION_ID_IFF_CLOSURE (T n)).mpr
    intro a
    obtain ⟨ray, bound⟩ := torus n a
    simpa only [torusAmplitude_one] using ray.covers_segment hν bound
      (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)

end AttackOnStokes.Bridges.D1_TRANSFER
