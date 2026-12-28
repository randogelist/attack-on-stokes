import CollatzNaturalClock.NaturalClosure.Spine.Ratio

namespace CollatzNaturalClock.BX106d

open CollatzNaturalClock.BX106

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

def upper (B m k z : ℕ) : Prop :=
  ∀ i : ℕ, i ≤ 97*k/100 → 20 * tailOnes m i z ≤ 21*i + 20*B

/-- Expose the next pair but keep the earlier upper barrier. -/
def exposed (e B m d k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (4^m)).filter fun z =>
    oddCount z (2*m) = m-d ∧
    (∀ i : ℕ, i ≤ m → oddCount z (2*i) ≤ i) ∧ upper B m k z ∧
    site z (2*m) % 3^tailOnes m (k+1) z = 2^e % 3^tailOnes m (k+1) z

def starMass (e B m d k : ℕ) : ℕ :=
  ∑ z ∈ exposed e B m d k, 3^tailOnes m (k+1) z

def removed (e B m d k : ℕ) : ℕ := by
  classical
  exact ∑ z ∈ (exposed e B m d k).filter (fun z => ¬ upper B m (k+1) z),
    3^tailOnes m (k+1) z

theorem advance (e B m d k : ℕ) :
    starMass e B m d k = mass e B m d (k+1) + removed e B m d k := by
  classical
  have he : (exposed e B m d k).filter (upper B m (k+1)) = words e B m d (k+1) := by
    apply Finset.ext
    intro z
    rw [Finset.mem_filter, exposed, Finset.mem_filter, words, Finset.mem_filter]
    unfold test upper
    constructor
    · rintro ⟨⟨hz,ho,hb,_,hc⟩,hu⟩
      exact ⟨hz,ho,hb,hu,hc⟩
    · rintro ⟨hz,ho,hb,hu,hc⟩
      exact ⟨⟨hz,ho,hb,fun i hi => hu i (by omega),hc⟩,hu⟩
  unfold starMass mass removed
  rw [← he, Finset.sum_filter_add_sum_filter_not]

theorem stationary {e B m d k : ℕ} (h : 97*k/100 = 97*(k+1)/100) :
    removed e B m d k = 0 := by
  classical
  unfold removed
  apply Finset.sum_eq_zero
  intro z hz
  obtain ⟨hz,hn⟩ := Finset.mem_filter.mp hz
  rw [exposed,Finset.mem_filter] at hz
  have hu := hz.2.2.2.1
  unfold upper at hu hn
  rw [h] at hu
  exact False.elim (hn hu)

/-- Crossing the new line forces a large increment after every
    admissible earlier cut p. This uses the event before it is weighted. -/
theorem crossing {e B m d k z p : ℕ} (h : z ∈ exposed e B m d k)
    (hn : ¬upper B m (k+1) z) (hp : p ≤ 97*k/100) :
    let r := 97*(k+1)/100
    21*(r-p) < 20*(tailOnes m r z - tailOnes m p z) := by
  classical
  rw [exposed,Finset.mem_filter] at h
  have hu := h.2.2.2.1
  have he := hu p hp
  unfold upper at hn
  change 21*(97*(k+1)/100-p) < 20*(tailOnes m (97*(k+1)/100) z - tailOnes m p z)
  by_contra hb
  apply hn
  intro i hi
  by_cases hh : i ≤ 97*k/100
  · exact hu i hh
  · have hi' : i = 97*(k+1)/100 := by omega
    subst i
    omega

def P (k : ℕ) : ℕ := (k+1)*((k+1)*(k+2))
def bits (k : ℕ) : ℕ := 2*(k-94*k/100)
def cost (B k : ℕ) : ℝ := 4*((k:ℝ)+1)*(2*((94*k/100:ℕ):ℝ)+1)*(16*3^B)

theorem cost_nonneg (B k : ℕ) : 0 ≤ cost B k := by unfold cost; positivity

theorem cut_geometry {B k : ℕ} (hk : 100*(B+1) ≤ k) :
    94*k/100 ≤ 97*k/100 ∧ 12*k ≤ 100*bits k ∧
    ∀ h l : ℕ, 20*h ≤ 21*(94*k/100) + 20*B → l ≤ 2*(k+1-94*k/100) →
      3^(h+l) ≤ (4:ℕ)^(94*k/100) := by
  unfold bits
  refine ⟨by omega,by omega,?_⟩
  intro h l hh hl
  apply (Nat.pow_le_pow_iff_left (by decide : (4:ℕ) ≠ 0)).mp
  calc
    _ = 3^(4*(h+l)) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ 3^(5*(94*k/100)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (3^5)^(94*k/100) := pow_mul _ _ _
    _ ≤ (4^4)^(94*k/100) := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]

end
end CollatzNaturalClock.BX106d
