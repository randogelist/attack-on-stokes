import FrontierArchive.Deployment.CrownAlgebra
import FrontierArchive.Deployment.CrownArithmetic
import FrontierArchive.Deployment.QuantitativeDynamics

namespace CollatzFiniteWitness

/- Arithmetic reading is left to right; the certificate interpretation is
right to left. These are separate semantics on the same exact word. -/
def digitAction : Symbol → Nat → Nat
  | .L, _ => 1
  | .R, x => x
  | .f, x => 2 * x
  | .t, x => 2 * x + 1
  | .zero, x => 3 * x
  | .one, x => 3 * x + 1
  | .two, x => 3 * x + 2

def valueOfDigits : Word → Nat → Nat
  | [], x => x
  | s :: w, x => valueOfDigits w (digitAction s x)

theorem valueOfDigits_append (p q : Word) (x : Nat) :
    valueOfDigits (p ++ q) x = valueOfDigits q (valueOfDigits p x) := by
  induction p generalizing x with
  | nil => rfl
  | cons s p ih => exact ih (digitAction s x)

theorem repeatSymbol_snoc (s : Symbol) (a : Nat) :
    repeatSymbol s (a + 1) = repeatSymbol s a ++ [s] := by
  induction a with
  | zero => rfl
  | succ a ih =>
    change s :: repeatSymbol s (a + 1) = s :: (repeatSymbol s a ++ [s])
    rw [ih]

theorem valueOfDigits_binaryWord (u : Binary) (x : Nat) :
    valueOfDigits (binaryWord u) x = binaryValue u := by
  induction u with
  | one => rfl
  | bit0 u ih =>
    simp only [binaryWord, valueOfDigits_append, valueOfDigits, digitAction,
      binaryValue, ih]
  | bit1 u ih =>
    simp only [binaryWord, valueOfDigits_append, valueOfDigits, digitAction,
      binaryValue, ih]

theorem valueOfDigits_t_repeat (a x : Nat) :
    valueOfDigits (repeatSymbol .t a) x = binaryStack a x := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [repeatSymbol_snoc, valueOfDigits_append, ih] <;> rfl

theorem valueOfDigits_two_repeat (b x : Nat) :
    valueOfDigits (repeatSymbol .two b) x = ternaryStack b x := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [repeatSymbol_snoc, valueOfDigits_append, ih] <;> rfl

theorem crownWord_numeral (u : Binary) (a b x : Nat) :
    valueOfDigits (crownWord (binaryWord u) a b) x =
      crownNumber (binaryValue u) a b := by
  simp only [crownWord, valueOfDigits_append, valueOfDigits_binaryWord,
    valueOfDigits_t_repeat, valueOfDigits_two_repeat, valueOfDigits,
    digitAction, crownNumber]

theorem repeatSymbol_length (s : Symbol) (a : Nat) :
    (repeatSymbol s a).length = a := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [repeatSymbol, List.length_cons, ih]

theorem crownWord_binary_length (u : Binary) (a b : Nat) :
    (crownWord (binaryWord u) a b).length = bitLength u + a + b + 2 := by
  simp only [crownWord, List.length_append, binaryWord_length,
    repeatSymbol_length, List.length_cons, List.length_nil]
  omega

theorem binaryStack_length_lt_of_value_lt_pow (u : Binary) (a L : Nat)
    (h : binaryStack a (binaryValue u) < 2 ^ L) : bitLength u + a < L := by
  induction a generalizing L with
  | zero =>
    simpa only [Nat.add_zero] using bitLength_lt_of_value_lt_pow u L h
  | succ a ih =>
    cases L with
    | zero =>
      simp only [binaryStack, Nat.pow_zero] at h
      omega
    | succ L =>
      have hv : binaryStack a (binaryValue u) < 2 ^ L := by
        simp only [binaryStack, Nat.pow_succ] at h
        omega
      have hl := ih L hv
      omega

theorem crown_digits_lt_of_value_lt_pow (u : Binary) (a b L : Nat)
    (h : crownNumber (binaryValue u) a b < 2 ^ L) :
    bitLength u + a + b < L := by
  induction b generalizing L with
  | zero =>
    simpa only [Nat.add_zero] using
      binaryStack_length_lt_of_value_lt_pow u a L h
  | succ b ih =>
    cases L with
    | zero =>
      simp only [crownNumber, ternaryStack, Nat.pow_zero] at h
      omega
    | succ L =>
      have hv : crownNumber (binaryValue u) a b < 2 ^ L := by
        rw [crownNumber_ternary_succ, Nat.pow_succ] at h
        omega
      have hl := ih L hv
      omega

/-- The numeric cutoff controls length of its actual mixed-base encoding. -/
theorem crownWord_length_le_of_value_lt_pow (u : Binary) (a b L : Nat)
    (h : crownNumber (binaryValue u) a b < 2 ^ L) :
    (crownWord (binaryWord u) a b).length ≤ L + 2 := by
  rw [crownWord_binary_length]
  have hl := crown_digits_lt_of_value_lt_pow u a b L h
  omega

end CollatzFiniteWitness
