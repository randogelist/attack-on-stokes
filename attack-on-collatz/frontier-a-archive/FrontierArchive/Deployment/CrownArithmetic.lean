import FrontierArchive.Deployment.Dynamics

/-
Exact CROWN arithmetic derived from the actual shortcut map T.
No Williams, Tao, Mazur, density, or trajectory-coverage assumptions are imported.

Repeated t digits act by x |-> 2*x+1; repeated two digits act by x |-> 3*x+2.
These affine maps commute. The resulting diagonal is an exact finite
segment of the ordinary shortcut trajectory, not a density approximation.
-/

namespace CollatzFiniteWitness

def binaryStack : Nat → Nat → Nat
  | 0, x => x
  | a + 1, x => 2 * binaryStack a x + 1

def ternaryStack : Nat → Nat → Nat
  | 0, x => x
  | b + 1, x => 3 * ternaryStack b x + 2

def crownNumber (x a b : Nat) : Nat :=
  ternaryStack b (binaryStack a x)

theorem binaryStack_add_one (a x : Nat) :
    binaryStack a x + 1 = (x + 1) * 2 ^ a := by
  induction a with
  | zero => simp [binaryStack]
  | succ a ih =>
      calc
        binaryStack (a + 1) x + 1 = 2 * (binaryStack a x + 1) := by
          simp only [binaryStack] <;> omega
        _ = 2 * ((x + 1) * 2 ^ a) := by rw [ih]
        _ = (x + 1) * 2 ^ (a + 1) := by
          simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem ternaryStack_add_one (b x : Nat) :
    ternaryStack b x + 1 = (x + 1) * 3 ^ b := by
  induction b with
  | zero => simp [ternaryStack]
  | succ b ih =>
      calc
        ternaryStack (b + 1) x + 1 = 3 * (ternaryStack b x + 1) := by
          simp only [ternaryStack] <;> omega
        _ = 3 * ((x + 1) * 3 ^ b) := by rw [ih]
        _ = (x + 1) * 3 ^ (b + 1) := by
          simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem crownNumber_add_one (x a b : Nat) :
    crownNumber x a b + 1 = (x + 1) * 2 ^ a * 3 ^ b := by
  unfold crownNumber
  rw [ternaryStack_add_one, binaryStack_add_one]

theorem crownNumber_eq (x a b : Nat) :
    crownNumber x a b = (x + 1) * 2 ^ a * 3 ^ b - 1 := by
  have h := crownNumber_add_one x a b
  omega

theorem ternaryStack_binary_commute (b x : Nat) :
    ternaryStack b (2 * x + 1) = 2 * ternaryStack b x + 1 := by
  induction b with
  | zero => rfl
  | succ b ih =>
      simp only [ternaryStack, ih]
      omega

theorem crownNumber_binary_succ (x a b : Nat) :
    crownNumber x (a + 1) b = 2 * crownNumber x a b + 1 := by
  exact ternaryStack_binary_commute b (binaryStack a x)

theorem crownNumber_ternary_succ (x a b : Nat) :
    crownNumber x a (b + 1) = 3 * crownNumber x a b + 2 := rfl

theorem crown_one_step (x a b : Nat) :
    T (crownNumber x (a + 1) b) = crownNumber x a (b + 1) := by
  rw [crownNumber_binary_succ, T_odd, crownNumber_ternary_succ]

/-- Every diagonal displacement is an actual shortcut trajectory segment. -/
theorem crown_diagonal (x a k b : Nat) :
    iterate T k (crownNumber x (a + k) b) = crownNumber x a (k + b) := by
  induction k generalizing b with
  | zero => simp [iterate]
  | succ k ih =>
      have hsum : a + (k + 1) = (a + k) + 1 := by omega
      rw [hsum, iterate, crown_one_step, ih]
      have hsum' : k + (b + 1) = (k + 1) + b := by omega
      rw [hsum']

theorem crown_shortcut (x a b : Nat) :
    iterate T a (crownNumber x a b) = crownNumber x 0 (a + b) := by
  simpa only [Nat.zero_add] using crown_diagonal x 0 a b

/-- Every step consumed by the macro starts at an odd natural. -/
theorem crown_prefix_odd (x a b k : Nat) (hk : k < a) :
    iterate T k (crownNumber x a b) % 2 = 1 := by
  have ha : a = (a - k) + k := by omega
  have hd := crown_diagonal x (a - k) k b
  rw [← ha] at hd
  rw [hd]
  cases hrem : a - k with
  | zero => omega
  | succ r =>
      rw [crownNumber_binary_succ]
      omega

theorem crown_iterate_add (f : Nat → Nat) (a b n : Nat) :
    iterate f (a + b) n = iterate f b (iterate f a n) := by
  induction a generalizing n with
  | zero => simp only [Nat.zero_add, iterate]
  | succ a ih =>
      simpa only [Nat.succ_add, iterate] using ih (f n)

theorem iterate_halving (h m : Nat) :
    iterate T h (2 ^ h * m) = m := by
  induction h with
  | zero => simp [iterate]
  | succ h ih =>
      have hv : 2 ^ (h + 1) * m = 2 * (2 ^ h * m) := by
        simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      rw [hv, iterate, T_even]
      exact ih

/-- A supplied power-of-two factorization gives an exact subsequent segment. -/
theorem crown_exit_from_factorization (x a b h m : Nat)
    (hf : crownNumber x 0 (a + b) = 2 ^ h * m) :
    iterate T (a + h) (crownNumber x a b) = m := by
  rw [crown_iterate_add, crown_shortcut, hf, iterate_halving]

theorem crown_row_eq (q a b : Nat) (hq : 0 < q) :
    crownNumber (2 * q - 1) a b = q * 2 ^ (a + 1) * 3 ^ b - 1 := by
  have hbase : 2 * q - 1 + 1 = 2 * q := by omega
  rw [crownNumber_eq, hbase]
  simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem crown_row_odd (q a b : Nat) (hq : 0 < q) :
    crownNumber (2 * q - 1) a b % 2 = 1 := by
  have hbase : 2 * q - 1 + 1 = 2 * q := by omega
  have hv : crownNumber (2 * q - 1) a b + 1 =
      2 * (q * 2 ^ a * 3 ^ b) := by
    rw [crownNumber_add_one, hbase]
    simp only [Nat.mul_assoc]
  omega

/-- Every nonterminal interior row point is 3 modulo 4. -/
theorem crown_row_interior_mod_four (q a b : Nat) (hq : 0 < q) :
    crownNumber (2 * q - 1) (a + 1) b % 4 = 3 := by
  have h := crown_row_odd q a b hq
  rw [crownNumber_binary_succ]
  omega

/-- The usual CROWN row formula with a positive skeleton q. -/
theorem crown_row_dynamics (q a b : Nat) (hq : 0 < q) :
    iterate T a (q * 2 ^ (a + 1) * 3 ^ b - 1) =
      2 * q * 3 ^ (a + b) - 1 := by
  rw [← crown_row_eq q a b hq, crown_shortcut, crownNumber_eq]
  have hbase : 2 * q - 1 + 1 = 2 * q := by omega
  simp only [hbase, Nat.pow_zero, Nat.mul_one]

theorem three_pow_odd (c : Nat) : 3 ^ c % 2 = 1 := by
  induction c with
  | zero => rfl
  | succ c ih => simp [Nat.pow_succ, Nat.mul_mod, ih]

theorem three_pow_positive (c : Nat) : 0 < 3 ^ c := by
  induction c with
  | zero => decide
  | succ c ih =>
      rw [Nat.pow_succ]
      exact Nat.mul_pos ih (by decide)

/-- For odd skeletons the terminal row point is 1 modulo 4. -/
theorem crown_boundary_mod_four (q c : Nat)
    (hq : 0 < q) (hodd : q % 2 = 1) :
    crownNumber (2 * q - 1) 0 c % 4 = 1 := by
  have hp : (q * 3 ^ c) % 2 = 1 := by
    rw [Nat.mul_mod, hodd, three_pow_odd] <;> decide
  have hbase : 2 * q - 1 + 1 = 2 * q := by omega
  have hv : crownNumber (2 * q - 1) 0 c + 1 = 2 * (q * 3 ^ c) := by
    rw [crownNumber_add_one, hbase]
    simp only [Nat.pow_zero, Nat.mul_one, Nat.mul_assoc]
  omega

theorem crown_boundary_divisible_four (q c : Nat)
    (hq : 0 < q) (hodd : q % 2 = 1) :
    (3 * crownNumber (2 * q - 1) 0 c + 1) % 4 = 0 := by
  have h := crown_boundary_mod_four q c hq hodd
  omega

theorem T_twice_sub_one (p : Nat) (hp : 0 < p) :
    T (2 * p - 1) = 3 * p - 1 := by
  have hv : 2 * p - 1 = 2 * (p - 1) + 1 := by omega
  rw [hv, T_odd]
  omega

/-- Includes the boundary's odd shortcut step, before further halving. -/
theorem crown_row_after_boundary (q a b : Nat) (hq : 0 < q) :
    iterate T (a + 1) (q * 2 ^ (a + 1) * 3 ^ b - 1) =
      q * 3 ^ (a + b + 1) - 1 := by
  rw [crown_iterate_add]
  change T (iterate T a (q * 2 ^ (a + 1) * 3 ^ b - 1)) = _
  rw [crown_row_dynamics q a b hq]
  have hpow : 0 < 3 ^ (a + b) := three_pow_positive (a + b)
  have hp : 0 < q * 3 ^ (a + b) := Nat.mul_pos hq hpow
  have hv : 2 * q * 3 ^ (a + b) = 2 * (q * 3 ^ (a + b)) :=
    Nat.mul_assoc 2 q (3 ^ (a + b))
  rw [hv, T_twice_sub_one (q * 3 ^ (a + b)) hp]
  simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/--
Exact row exit when the post-boundary value is factored as 2^h*m.
If m is odd, this supplies the corresponding odd endpoint directly.
No equality to a separately defined odd-part algorithm is assumed.
-/
theorem crown_row_exit_from_factorization (q a b h m : Nat)
    (hq : 0 < q) (hf : q * 3 ^ (a + b + 1) - 1 = 2 ^ h * m) :
    iterate T ((a + 1) + h) (q * 2 ^ (a + 1) * 3 ^ b - 1) = m := by
  rw [crown_iterate_add, crown_row_after_boundary q a b hq, hf, iterate_halving]

end CollatzFiniteWitness
