import CollatzDeltaOne.CountRoutes.Native.Cubic.Spine.Phase
import CollatzDeltaOne.CountRoutes.Native.Cubic.Spine.Trace

/-! Four descending odd positions carry one radix digit. The two
moving positions are separated by a fixed one. The final fixed
position permits the remaining trace to be translated by b. -/
namespace CollatzDeltaOne.CountRoutes.Native.Cubic
open CollatzDeltaOne.Positive CollatzAP
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000

def radix (b : ℕ) : ℕ := 81*2^b
def slots (b h : ℕ) : ℕ := (3^h-1)*radix b
def width (s b h : ℕ) : ℕ := 3*K s*slots b h
def start (b h : ℕ) : ℕ := 3*slots b h + radix b
def block (s B u : ℕ) : ℕ :=
  2^(3*K s*(B+u)) + 3*(2^(2*K s*B) +
    3*(2^(K s/2 + K s*(B+u)) + 3*2^(K s*B)))

private theorem places (b h : ℕ) : slots b (h+1) = start b h + radix b := by
  have hp : 0 < (3:ℕ)^h := by positivity
  have hi : (3:ℕ)^(h+1)-1 = 3*(3^h-1)+1+1 := by rw [pow_succ]; omega
  unfold start slots
  rw [hi]
  ring

private theorem k_two (s : ℕ) : 2 ≤ K s := Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0 < (3:ℕ)) _)

theorem radix_pos (b : ℕ) : 0 < radix b := by unfold radix; positivity

private theorem room (s b h : ℕ) : width s b h + b ≤ K s * start b h := by
  have hb : b ≤ radix b := (Nat.lt_two_pow_self (n := b)).le.trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 81))
  have hk := hb.trans (Nat.le_mul_of_pos_left (radix b) (lt_of_lt_of_le (by decide : 0 < 2) (k_two s)))
  unfold width start
  rw [Nat.mul_add, show K s * (3*slots b h) = 3*K s*slots b h by ring]
  exact Nat.add_le_add_left hk _

private theorem position_order {k B q u : ℕ} (hk : 2 ≤ k) (hq : q ≤ B) (hu : u < q) :
    k*B < k/2+k*(B+u) ∧ k/2+k*(B+u) < 2*k*B ∧
    2*k*B < 3*k*(B+u) ∧ 3*k*(B+u) < 3*k*(B+q) := by
  have h₁ := Nat.mul_le_mul_left k (show u+1 ≤ B by omega)
  have h₂ : 0 < k*B := Nat.mul_pos (by omega) (by omega)
  have h₃ := Nat.mul_lt_mul_of_pos_left hu (by omega : 0 < k)
  rw [Nat.mul_add k u, Nat.mul_one] at h₁
  rw [Nat.mul_add k B u, Nat.mul_assoc 2 k B, Nat.mul_assoc 3 k (B+u),
    Nat.mul_assoc 3 k (B+q), Nat.mul_add k B u, Nat.mul_add k B q]
  omega

private theorem attach {s b h r S u : ℕ} (ht : Trace (width s b h) r S)
    (hu : u < radix b) :
    Trace (width s b (h+1)) (r+4) (block s (start b h) u + radix b*S) := by
  let B := start b h
  have hB : radix b ≤ B := Nat.le_add_left _ _
  obtain ⟨h₁,h₂,h₃,h₄⟩ := position_order (k_two s) hB hu
  have t₀ := (ht.shift b).extend (room s b h)
  have t₁ := Trace.cons h₄ (Trace.cons h₃ (Trace.cons h₂ (Trace.cons h₁ t₀)))
  rw [width, places]
  have he : block s B u + radix b*S =
      2^(3*K s*(B+u))+3*(2^(2*K s*B)+3*(2^(K s/2+K s*(B+u))+
        3*(2^(K s*B)+3*(2^b*S)))) := by
    unfold block radix
    ring
  change Trace (3*K s*(B+radix b)) (r+4) (block s B u + radix b*S)
  rw [he]
  exact t₁

private theorem unit_block (s B S : ℕ) :
    (block s B 0 + 81*S) % 3 ≠ 0 := by
  have hn (n : ℕ) : (2:ℕ)^n % 3 ≠ 0 := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  have h := hn (3*K s*(B+0))
  unfold block
  omega

/-- The constant part of the block is independent of the digit. -/
private theorem digit {s c : ℕ}
    (hc : ∀ m : ℕ, (2:ℕ)^(3*K s*m)+9*2^(K s/2+K s*m) ≡
      1+9*2^(K s/2)+3^(s+1)*c*m [MOD 3^(3*s)]) (B u : ℕ) :
    block s B u ≡ block s B 0 + 3^(s+1)*c*u [MOD 3^(3*s)] := by
  let F := fun m => (2:ℕ)^(3*K s*m)+9*2^(K s/2+K s*m)
  let A := 3*2^(2*K s*B)+27*2^(K s*B)
  have he (v : ℕ) : block s B v = F (B+v) + A := by unfold F A block; ring
  rw [he, he, Nat.add_zero, Nat.add_right_comm (F B) A]
  refine Nat.ModEq.add_right A ?_
  refine (hc (B+u)).trans ?_
  rw [Nat.mul_add (3^(s+1)*c) B u, ← Nat.add_assoc]
  exact (hc B).symm.add_right _

theorem digits {s c : ℕ}
    (hc : ∀ m : ℕ, (2:ℕ)^(3*K s*m)+9*2^(K s/2+K s*m) ≡
      1+9*2^(K s/2)+3^(s+1)*c*m [MOD 3^(3*s)]) (b h : ℕ) :
    ∃ S₀ : ℕ, (0 < h → S₀ % 3 ≠ 0) ∧ ∀ w < (radix b)^h,
      ∃ S, Trace (width s b h) (4*h) S ∧
        S ≡ S₀ + 3^(s+1)*c*w [MOD 3^(3*s)] := by
  induction h with
  | zero =>
    refine ⟨0, by omega, ?_⟩
    intro w hw
    rw [pow_zero] at hw
    simp only [show w = 0 by omega, Nat.mul_zero, Nat.zero_add]
    exact ⟨0,Trace.nil _,Nat.ModEq.rfl⟩
  | succ h ih =>
    obtain ⟨S₀,_,ih⟩ := ih
    let B := start b h
    let q := radix b
    refine ⟨block s B 0 + q*S₀, ?_, ?_⟩
    · intro _
      unfold q radix
      rw [Nat.mul_assoc 81]
      exact unit_block _ _ _
    intro w hw
    let v := w / q
    let u := w % q
    have hu : u < q := Nat.mod_lt _ (radix_pos b)
    have hv : v < q^h := by
      apply (Nat.div_lt_iff_lt_mul (radix_pos b)).mpr
      rw [pow_succ] at hw
      exact hw
    obtain ⟨S,ht,he⟩ := ih v hv
    have hw' : w = q*v+u := (Nat.div_add_mod _ _).symm
    rw [Nat.mul_succ 4 h]
    refine ⟨block s B u + q*S, attach ht hu, ?_⟩
    refine ((digit hc B u).add (he.mul_left q)).trans ?_
    have heq : block s B 0 + 3^(s+1)*c*u + q*(S₀+3^(s+1)*c*v) =
        block s B 0 + q*S₀ + 3^(s+1)*c*w := by
      rw [hw']
      ring
    rw [heq] <;> exact Nat.ModEq.rfl

end CollatzDeltaOne.CountRoutes.Native.Cubic
