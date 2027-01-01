import CollatzDeltaOne.PrimeTransfer.Prices.Lifts

/-! Two odd positions give an affine phase to cubic precision.
The first difference is a multiple of 3T. After dividing it by 3T,
its own difference vanishes modulo T² because D + 1 vanishes modulo T. -/
namespace CollatzDeltaOne.CountRoutes.Native.Cubic
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

def K (s : ℕ) : ℕ := 2*3^(s-1)

private theorem cube {T U a : ℕ} (ht : 3 ∣ T) (hu : U = 1+T*a) :
    ∃ b : ℕ, U^3 = 1+3*T*b ∧ b ≡ a [MOD T] := by
  obtain ⟨v,hv⟩ := ht
  refine ⟨a+T*(a^2+v*a^3),?_,?_⟩
  · rw [hu,hv]
    ring
  · rw [Nat.add_modulus_mul_modEq_iff] <;> exact Nat.ModEq.rfl

private theorem unit_cycle (n : ℕ) :
    ∃ a : ℕ, a % 3 ≠ 0 ∧ 4^(3^n) = 1+3*3^n*a := by
  induction n with
  | zero => exact ⟨1,by decide,by decide⟩
  | succ n ih =>
    obtain ⟨a,ha,hu⟩ := ih
    have ht : 3 ∣ 3*3^n := dvd_mul_right _ _
    obtain ⟨b,hv,hb⟩ := cube ht hu
    refine ⟨b,?_,?_⟩
    · have h := hb.of_dvd ht
      change b % 3 = a % 3 at h
      omega
    · rw [pow_succ (3:ℕ) n, pow_mul (4:ℕ) (3^n) 3, hv]
      ring

private theorem half_cycle (n : ℕ) : 3*3^n ∣ 2^(3^n)+1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    let D := 2^(3^n)
    obtain ⟨c,hc⟩ : ∃ c : ℕ, D+1 = 3*3^n*c := ih
    obtain ⟨x,hx⟩ : ∃ x : ℕ, D = 3*x+2 := by
      rw [Nat.mul_assoc] at hc
      exact ⟨D/3, by omega⟩
    rw [pow_succ (3:ℕ) n, pow_mul (2:ℕ) (3^n) 3]
    refine ⟨c*(3*x^2+3*x+1),?_⟩
    change D^3+1 = 3*(3^n*3)*(c*(3*x^2+3*x+1))
    calc
      D^3+1 = 3*(D+1)*(3*x^2+3*x+1) := by rw [hx]; ring
      _ = _ := by rw [hc]; ring

private theorem difference {T U D a b : ℕ} (hu : U = 1+T*a)
    (hv : U^3 = 1+3*T*b) (hb : b ≡ a [MOD T]) (hd : T ∣ D+1) (m : ℕ) :
    b*(U^3)^m+3*D*a*U^m ≡ b+3*D*a [MOD T*T] := by
  induction m with
  | zero => simp [Nat.ModEq]
  | succ m ih =>
    have h₁ : U ≡ 1 [MOD T] := by
      rw [hu,Nat.add_modulus_mul_modEq_iff] <;> exact Nat.ModEq.rfl
    have h₃ : U^3 ≡ 1 [MOD T] := by simpa using h₁.pow 3
    have hz : b^2*(U^3)^m+D*a^2*U^m ≡ 0 [MOD T] := by
      have hD : D+1 ≡ 0 [MOD T] := Nat.modEq_zero_iff_dvd.mpr hd
      calc
        _ ≡ a^2*1^m+D*a^2*1^m [MOD T] :=
          ((hb.pow 2).mul (h₃.pow m)).add ((h₁.pow m).mul_left _)
        _ = (D+1)*a^2 := by rw [one_pow]; ring
        _ ≡ 0 [MOD T] := by simpa using hD.mul_right (a^2)
    obtain ⟨v,hv'⟩ := Nat.modEq_zero_iff_dvd.mp hz
    have he : b*(U^3)^(m+1)+3*D*a*U^(m+1) =
        b*(U^3)^m+3*D*a*U^m + T*T*(3*v) := by
      calc
        _ = b*(U^3)^m+3*D*a*U^m + 3*T*(b^2*(U^3)^m+D*a^2*U^m) := by
          rw [pow_succ (U^3) m,pow_succ U m,hv,hu]
          ring
        _ = _ := by rw [hv']; ring
    rw [he,Nat.add_modulus_mul_modEq_iff] <;> exact ih

private theorem affine {T U D a b : ℕ} (hu : U = 1+T*a)
    (hv : U^3 = 1+3*T*b) (hb : b ≡ a [MOD T]) (hd : T ∣ D+1) (m : ℕ) :
    (U^3)^m+9*(D*U^m) ≡ 1+9*D+3*T*(b+3*D*a)*m [MOD T*(T*T)] := by
  induction m with
  | zero => simp [Nat.ModEq]
  | succ m ih =>
    have he : (U^3)^(m+1)+9*(D*U^(m+1)) =
        (U^3)^m+9*(D*U^m)+3*(T*(b*(U^3)^m+3*D*a*U^m)) := by
      rw [pow_succ (U^3) m,pow_succ U m,hv,hu]
      ring
    rw [he,show 1+9*D+3*T*(b+3*D*a)*(m+1) =
        1+9*D+3*T*(b+3*D*a)*m+3*(T*(b+3*D*a)) by ring]
    exact ih.add (((difference hu hv hb hd m).mul_left' T).mul_left 3)

/-- The phase increment is 3^(s+1) times a unit, uniformly in the digit. -/
theorem phase {s : ℕ} (hs : 0 < s) :
    ∃ c : ℕ, c % 3 ≠ 0 ∧ ∀ m : ℕ,
      (2:ℕ)^(3*K s*m)+9*2^(K s/2+K s*m) ≡
        1+9*2^(K s/2)+3^(s+1)*c*m [MOD 3^(3*s)] := by
  have ht : (3:ℕ)^s = 3*3^(s-1) := by
    rw [← pow_succ', Nat.sub_add_cancel hs]
  have h3 : 3 ∣ (3:ℕ)^s := dvd_pow_self 3 hs.ne'
  obtain ⟨a,ha,h₀⟩ := unit_cycle (s-1)
  have hu : (2:ℕ)^(K s) = 1+3^s*a := by
    rw [K,pow_mul (2:ℕ) 2,show (2:ℕ)^2 = 4 by decide,ht]
    exact h₀
  have hd : (3:ℕ)^s ∣ 2^(K s/2)+1 := by
    rw [show K s/2 = 3^(s-1) by unfold K; omega,ht]
    exact half_cycle (s-1)
  obtain ⟨b,hv,hb⟩ := cube h3 hu
  refine ⟨b+3*2^(K s/2)*a,?_,?_⟩
  · have h := hb.of_dvd h3
    change b % 3 = a % 3 at h
    rw [Nat.mul_assoc 3]
    omega
  · intro m
    have he : (3:ℕ)^(3*s) = 3^s*(3^s*3^s) := by
      rw [show 3*s = s+(s+s) by omega,pow_add,pow_add]
    rw [Nat.mul_comm 3 (K s),pow_mul (2:ℕ) (K s*3) m,pow_mul (2:ℕ) (K s) 3,
      pow_add (2:ℕ) (K s/2) (K s*m),pow_mul (2:ℕ) (K s) m,he,pow_succ' (3:ℕ) s]
    exact affine hu hv hb hd m

end CollatzDeltaOne.CountRoutes.Native.Cubic
