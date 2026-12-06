import Frontdoor.ProjectInputs
import Frontdoor.GeometryContracts

/-!
# Identifying the fixed FRONTDOOR construction with the generic system

The definitions on both sides are fixed independently. These proof bodies
identify their alphabets, codes, values, prefixes, family, cylinder counts,
and cover widths. They do not assume any irrationality or measure conclusion.

`alphabet_two_of_admitted` uses only the retained admission hypotheses.
No additional project axiom is introduced here.

Static source candidate; no native compilation is asserted.
-/

noncomputable section

namespace NumberTheory.Frontdoor

def cubicSystem (b : ℕ) (s : ℝ) : General.System where
  p0 := (seed b : ℤ)
  q := denom b
  r := ratio b
  w := weight b s

@[simp]
theorem cubicSystem_alphabet (b : ℕ) (s : ℝ) (n : ℕ) :
    General.alphabet (cubicSystem b s) n = alphabet b s n := rfl

@[simp]
theorem cubicSystem_admissible (b : ℕ) (s : ℝ) (c : ℕ → ℕ) :
    General.Admissible (cubicSystem b s) c ↔ Admissible b s c := Iff.rfl

@[simp]
theorem cubicSystem_value (b : ℕ) (s : ℝ) (c : ℕ → ℕ) :
    General.value (cubicSystem b s) c = value b c := by
  simp only [General.value, cubicSystem, value, Int.cast_natCast]

@[simp]
theorem cubicSystem_prefixNum (b : ℕ) (s : ℝ) (c : ℕ → ℕ) (n : ℕ) :
    General.prefixNum (cubicSystem b s) c n = (prefixNum b c n : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change (ratio b n : ℤ) * General.prefixNum (cubicSystem b s) c n + (c n : ℤ) =
        ((ratio b n * prefixNum b c n + c n : ℕ) : ℤ)
      simp only [ih, Nat.cast_add, Nat.cast_mul]

@[simp]
theorem cubicSystem_family (b : ℕ) (s : ℝ) :
    General.H (cubicSystem b s) = H b s := by
  have hvalue : General.value (cubicSystem b s) = value b := by
    funext c
    exact cubicSystem_value b s c
  change General.value (cubicSystem b s) '' {c : ℕ → ℕ | Admissible b s c} =
    value b '' {c : ℕ → ℕ | Admissible b s c}
  exact congrArg
    (fun f : (ℕ → ℕ) → ℝ => f '' {c : ℕ → ℕ | Admissible b s c}) hvalue

@[simp]
theorem cubicSystem_prefixCount (b : ℕ) (s : ℝ) (n : ℕ) :
    General.prefixCount (cubicSystem b s) n = prefixCount b s n := rfl

@[simp]
theorem cubicSystem_coverWidth (b : ℕ) (s : ℝ) (n : ℕ) :
    General.coverWidth (cubicSystem b s) n = coverWidth b s n := rfl

/-- Admission guarantees at least two digits at every coordinate. -/
theorem alphabet_two_of_admitted {b : ℕ} {s : ℝ}
    (h : General.Admitted (cubicSystem b s)) (n : ℕ) :
    2 ≤ alphabet b s n := by
  have hw4 : 4 ≤ weight b s n := h.weights_ge_four n
  have hwpos : 0 < weight b s n :=
    lt_of_lt_of_le (by decide : (0 : ℕ) < 4) hw4
  change 2 ≤ ratio b n / weight b s n
  exact (Nat.le_div_iff_mul_le hwpos).2 (h.ratio_admits n)

end NumberTheory.Frontdoor
