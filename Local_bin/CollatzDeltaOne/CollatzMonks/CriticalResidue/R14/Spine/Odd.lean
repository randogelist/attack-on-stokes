import CollatzMonks.CriticalResidue.Spine.Parity

/-! Every progression with positive step and canonical offset has exactly
the same successful indices as a progression with odd step. -/
namespace CollatzMonks.CriticalResidue.R14
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000

def OddProgressions (δ : ℝ) : Prop :=
  ∀ u r : ℕ, Odd u → r < u →
    Tendsto (fun n : ℕ => (apCount u r n : ℝ) / n) atTop (𝓝 δ)

theorem ap_even (u r : ℕ) : apCount (2*u) (2*r) = apCount u r := by
  funext n
  unfold apCount
  apply congrArg Finset.card
  ext i
  simp only [mem_filter]
  rw [show 2*u*i + 2*r = 2*(u*i+r) by ring, even_eventual]

theorem ap_odd (u r : ℕ) :
    apCount (2*u) (2*r+1) = apCount (3*u) (3*r+2) := by
  funext n
  unfold apCount
  apply congrArg Finset.card
  ext i
  simp only [mem_filter]
  rw [show 2*u*i + (2*r+1) = 2*(u*i+r)+1 by ring, odd_eventual,
    show 3*(u*i+r)+2 = 3*u*i+(3*r+2) by ring]

private theorem split_twos (u : ℕ) (hu : 0 < u) :
    ∃ k m : ℕ, Odd m ∧ u = 2^k * m := by
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    by_cases h : u % 2 = 1
    · exact ⟨0, u, ⟨u/2, by omega⟩, by simp⟩
    · obtain ⟨k, m, hm, he⟩ := ih (u/2) (by omega) (by omega)
      refine ⟨k+1, m, hm, ?_⟩
      calc
        u = 2 * (u/2) := by omega
        _ = 2 * (2^k * m) := by rw [he]
        _ = 2^(k+1) * m := by rw [pow_succ]; ring

/-- Count powers of two in the step, since the odd-offset branch can
increase the step itself. Both branches keep the offset in range. -/
private theorem reduce_pow (k : ℕ) :
    ∀ m r : ℕ, Odd m → r < 2^k * m →
      ∃ v s : ℕ, Odd v ∧ s < v ∧ apCount (2^k * m) r = apCount v s := by
  induction k with
  | zero =>
    intro m r hm hr
    simp only [pow_zero, one_mul] at hr ⊢
    exact ⟨m, r, hm, hr, rfl⟩
  | succ k ih =>
    intro m r hm hr
    rw [show 2^(k+1)*m = 2*(2^k*m) by rw [pow_succ]; ring] at hr ⊢
    by_cases h : r % 2 = 0
    · rw [show r = 2*(r/2) by omega, ap_even]
      exact ih m (r/2) hm (by omega)
    · have h3 : 3*(2^k*m) = 2^k*(3*m) := by ring
      have hm3 : Odd (3*m) := by
        obtain ⟨j,hj⟩ := hm
        exact ⟨3*j+1, by omega⟩
      rw [show r = 2*(r/2)+1 by omega, ap_odd, h3]
      apply ih (3*m) (3*(r/2)+2) hm3
      rw [← h3]
      omega

theorem reduce_to_odd (u r : ℕ) (hr : r < u) :
    ∃ v s : ℕ, Odd v ∧ s < v ∧ apCount u r = apCount v s := by
  obtain ⟨k, m, hm, he⟩ := split_twos u (by omega)
  rw [he] at hr ⊢
  exact reduce_pow k m r hm hr

theorem all_iff_odd (δ : ℝ) : AllProgressions δ ↔ OddProgressions δ := by
  constructor
  · exact fun h u r _ hr => h u r hr
  · intro h u r hr
    obtain ⟨v, s, hv, hs, he⟩ := reduce_to_odd u r hr
    simpa only [he] using h v s hv hs

end CollatzMonks.CriticalResidue.R14
