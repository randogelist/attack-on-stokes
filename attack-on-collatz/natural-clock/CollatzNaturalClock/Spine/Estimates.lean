import CollatzNaturalClock.Spine.Fair
import CollatzNaturalClock.Spine.Units

namespace CollatzNaturalClock.BX106

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Fair upper-barrier survival, with the no-odd word excluded. -/
def Survival (B C J : ℕ) : Prop :=
  ∀ k : ℕ, J ≤ k → 4^k ≤ C * (fairWords B k).card

/-- One-sided fixed-prefix comparison after clearing both fair denominators.
    The displacement d is uniform. The threshold may depend on the fixed cut. -/
def Prefix (B C J : ℕ) : Prop :=
  ∀ k : ℕ, J ≤ k → ∀ v e : ℕ, v%3 ≠ 0 → 2^e % 3^(2*k) = v % 3^(2*k) →
    ∃ M : ℕ, ∀ m d : ℕ, M ≤ m → Central m d →
      4^m * fairMass B k v ≤ C * 4^k * (m * mass e B m d k)

/-- A cubic rate suffices, with only downward changes bounded.
    The fair probability of the conditioning event is already included. -/
def Variation (B D J : ℕ) : Prop :=
  ∀ e m d k : ℕ, J ≤ m → Central m d → J ≤ k → k < m →
    (k+1) * ((k+1)*(k+2)) * (m * mass e B m d k) ≤
    (k+1) * ((k+1)*(k+2)) * (m * mass e B m d (k+1)) + D * 4^m

def Estimates : Prop :=
  ∃ B C D J : ℕ, 1 ≤ C ∧ Survival B C J ∧ Prefix B C J ∧ Variation B D J

private theorem seed_scale {C K V W f u : ℕ}
    (hW : 0 < W) (hK : 2*C^2 ≤ K+1) (hf : W ≤ C*f) (hu : V*f ≤ C*W*u) :
    (K+1+2*C^2)*V ≤ (K+1)*(2*C^2*u) := by
  have h : V ≤ C^2*u := by
    refine Nat.le_of_mul_le_mul_left ?_ hW
    calc
      _ ≤ C*f*V := Nat.mul_le_mul_right _ hf
      _ = C*(V*f) := by ring
      _ ≤ C*(C*W*u) := Nat.mul_le_mul_left _ hu
      _ = _ := by ring
  calc
    _ ≤ (K+1+(K+1))*V := Nat.mul_le_mul_right _ (Nat.add_le_add le_rfl hK)
    _ ≤ (K+1+(K+1))*(C^2*u) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

private theorem variation_scale {k D V u w : ℕ} (A : ℕ)
    (hD : D ≤ k+1)
    (h : (k+1)*((k+1)*(k+2))*u ≤ (k+1)*((k+1)*(k+2))*w + D*V) :
    (k+1)*(k+2)*(A*u) ≤ (k+1)*(k+2)*(A*w) + A*V := by
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < k+1 by omega)
  calc
    _ = A * ((k+1)*((k+1)*(k+2))*u) := by ring
    _ ≤ A * ((k+1)*((k+1)*(k+2))*w + D*V) := Nat.mul_le_mul_left _ h
    _ ≤ A * ((k+1)*((k+1)*(k+2))*w + (k+1)*V) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ hD))
    _ = _ := by ring

/-- Choose a single large cut, a favorable residue at that cut, and a
    single power of two lifting it. No infinite limiting function is used. -/
theorem control_of_estimates (h : Estimates) : Control := by
  obtain ⟨B,C,D,J,hC,hs,hp,hv⟩ := h
  let K := J + 2*C^2 + D
  have hJ : J ≤ K := (Nat.le_add_right J (2*C^2)).trans (Nat.le_add_right _ D)
  have hC₂ : 2*C^2 ≤ K := (Nat.le_add_left (2*C^2) J).trans (Nat.le_add_right _ D)
  have hD : D ≤ K := Nat.le_add_left D (J + 2*C^2)
  obtain ⟨v,hv₀,hf⟩ := fair_anchor (hs K hJ)
  obtain ⟨e,he,hmod⟩ := anchor_power v (2*K) (32*cap B) hv₀
  obtain ⟨M,hm⟩ := hp K hJ v e hv₀ hmod
  have hc : 0 < C := hC
  refine ⟨e,B,2*C^2,K,M+K+5,Nat.succ_le_of_lt (by positivity),
    by omega,by omega,he,?_⟩
  intro m d hM hd
  constructor
  · have h₀ := seed_scale (K := K) (C := C) (W := 4^K) (by positivity)
      (hC₂.trans (Nat.le_succ K)) hf
      (hm m d (by omega) hd)
    simpa only [mul_assoc] using h₀
  · intro k hk hkm
    have h₀ := variation_scale (k := k) (D := D) (2*C^2)
      ((hD.trans hk).trans (Nat.le_succ k))
      (hv e m d k (by omega) hd (hJ.trans hk) hkm)
    simpa only [mul_assoc] using h₀

end CollatzNaturalClock.BX106
