import CollatzDeltaOne.PrimeTransfer.Progressions.Route

/-! Each fixed positive modulus transports positive lower density.
This is a qualitative statement, with no uniformity in the modulus. -/
namespace CollatzDeltaOne.PrimeTransfer.Progressions
open CollatzAP CollatzDensity DensityCounts
set_option autoImplicit false
set_option maxHeartbeats 1500000

lemma start_bound {j y n D : ℕ} (hj : j ≤ D) (hn : 0 < n) (he : orbit j y = H n) :
    y ≤ (2^D*2)*n := by
  have hx : H n ≤ 2*n := by unfold H; split <;> omega
  calc
    y ≤ 3^Inverse.odds j y * y := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ 2^j * orbit j y := Inverse.affine_le _ _
    _ ≤ 2^D * (2*n) := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hj) (he ▸ hx)
    _ = _ := (mul_assoc _ _ _).symm

theorem ap_transfer {p : ℕ → Prop} (hp : Invariant p) (hd : PositiveLower p)
    (m b : ℕ) (hm : 0 < m) : PositiveLower (fun t => p (m*t+b)) := by
  have hodd := positiveLower_odd hd (fun n hn => hp (2*n) n ⟨1,0,h_double n⟩ hn)
  obtain ⟨D,hD⟩ := all_routes m b hm
  refine positiveLower_scaled (show 0 < 2^D*2 by positivity)
    (Nat.succ_pos D) hodd ?_
  intro X
  apply count_branches (fun j n t => n%2=1 ∧ orbit j (m*t+b) = H n)
  · intro n hn h
    obtain ⟨j,hj,t,he⟩ := hD n h.2
    have hu : t ≤ 2^D*2*n := (Nat.le_mul_of_pos_left _ hm).trans
      ((Nat.le_add_right _ b).trans (start_bound hj (by have := h.2; omega) he))
    exact ⟨j,t,by omega,hu.trans_lt (Nat.mul_lt_mul_of_pos_left hn (by positivity)),
      hp _ _ ⟨1,j,he.symm⟩ h.1,h.2,he⟩
  · rintro j a b t ⟨ha,he⟩ ⟨hb,hf⟩
    have h := he.symm.trans hf
    rw [H,H,if_neg (by omega),if_neg (by omega)] at h
    omega

theorem successes (m b : ℕ) (hm : 0 < m) :
    PositiveLower (fun t => Terminates (m*t+b)) := by
  have hp : Invariant Terminates := fun _ _ h => terminates_of_meets (meets_symm h)
  obtain ⟨hl,δ,hb,_,ht⟩ := Center.density
  have hh : PositiveLower hit := lower_of_residue_ratio (p := hit) (f := share)
    (fun _ _ => rfl) (hl.trans_le hb) ht
  exact ap_transfer hp (positiveLower_mono hh
    (fun n h => (terminates_iff_ordinary n).mpr h.2)) m b hm

theorem failures {n : ℕ} (hn : Bad n) (m b : ℕ) (hm : 0 < m) :
    PositiveLower (fun t => ¬ Terminates (m*t+b)) :=
  positiveLower_mono (ap_transfer bad_invariant (bad_lower hn) m b hm) (fun _ hx => hx.2)

theorem upper_iff (m b : ℕ) (hm : 0 < m) (hb : 0 < b) :
    UpperDensityOne (fun t => Terminates (m*t+b)) ↔ OrdinaryCollatz := by
  rw [← collatz_iff_ordinary]
  constructor
  · intro hu n hn
    by_contra hf
    exact positiveLower_not_upperDensityOne (failures (n := n) ⟨hn,hf⟩ m b hm) hu
  · intro h c _ N
    refine ⟨N+1,by omega,by omega,?_⟩
    have he : members (fun t => ¬ Terminates (m*t+b)) (N+1) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro t ht
      exact ((mem_members _ _ _).mp ht).2 (h _ (by positivity))
    simp [count,he]

/-- Every a coprime to 3 has an actual shortcut predecessor in every
progression, with depth bounded in terms of m and b alone. -/
theorem predecessor_routes (m b : ℕ) (hm : 0 < m) :
    ∃ B : ℕ, ∀ a : ℕ, 0 < a → a%3 ≠ 0 →
      ∃ j ≤ B, ∃ t : ℕ, orbit j (m*t+b) = a := by
  obtain ⟨D,hD⟩ := all_routes m b hm
  refine ⟨D+1,?_⟩
  intro a ha hr
  by_cases h : a%3=2
  · obtain ⟨j,hj,t,he⟩ := hD ((2*a-1)/3) (by omega)
    exact ⟨j,by omega,t,he.trans (by unfold H; split <;> omega)⟩
  · obtain ⟨j,hj,t,he⟩ := hD ((4*a-1)/3) (by omega)
    refine ⟨j+1,by omega,t,?_⟩
    have he' : H ((4*a-1)/3) = 2*a := by unfold H; split <;> omega
    rw [orbit_succ,he,he',h_double]

#print axioms ap_transfer
#print axioms upper_iff
#print axioms predecessor_routes
end CollatzDeltaOne.PrimeTransfer.Progressions
