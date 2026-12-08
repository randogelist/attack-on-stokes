import DivisorComplement
import Mathlib.Tactic

/-!
# Fixed points of divisor complementation

The complement involution `d ↦ n / d` has a fixed divisor exactly when `n`
is a square.  The fixed divisor is unique.  This is the orbit-theoretic source
of the single unpaired divisor in the square case.

Prepared source is universal and example-free. It is not a native work pass or
final certification claim.
-/

set_option autoImplicit false
noncomputable section

namespace FactorExtrema
namespace DivisorComplement

/-- Elementary square predicate, kept independent of any square-root API. -/
def IsNatSquare (n : ℕ) : Prop :=
  ∃ r : ℕ, r * r = n

/-- A fixed point of divisor complementation. -/
def IsFixed {n : ℕ} (hn : n ≠ 0) (d : Divisor n) : Prop :=
  complement hn d = d

/-- A divisor is fixed exactly when its square is `n`. -/
theorem complement_fixed_iff_square {n : ℕ} (hn : n ≠ 0)
    (d : Divisor n) :
    IsFixed hn d ↔ d.1 * d.1 = n := by
  constructor
  · intro hfixed
    have hprod := divisor_mul_complement hn d
    rw [hfixed] at hprod
    exact hprod
  · intro hsquare
    apply Subtype.ext
    exact (Nat.div_eq_iff_eq_mul_left
      (Nat.pos_of_mem_divisors d.2)
      (Nat.dvd_of_mem_divisors d.2)).2 hsquare.symm

/-- Complementation has a fixed divisor exactly for a square integer. -/
theorem complement_fixed_exists_iff_square {n : ℕ} (hn : n ≠ 0) :
    (∃ d : Divisor n, IsFixed hn d) ↔ IsNatSquare n := by
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d.1, (complement_fixed_iff_square hn d).mp hd⟩
  · rintro ⟨r, hr⟩
    have hrdvd : r ∣ n := ⟨r, hr.symm⟩
    let d : Divisor n :=
      ⟨r, Nat.mem_divisors.mpr ⟨hrdvd, hn⟩⟩
    exact ⟨d, (complement_fixed_iff_square hn d).mpr hr⟩

/-- The fixed divisor, when it exists, is unique. -/
theorem complement_fixed_unique {n : ℕ} (hn : n ≠ 0)
    {d e : Divisor n} (hd : IsFixed hn d) (he : IsFixed hn e) :
    d = e := by
  have hdsq : d.1 ^ 2 = n := by
    simpa [pow_two] using (complement_fixed_iff_square hn d).mp hd
  have hesq : e.1 ^ 2 = n := by
    simpa [pow_two] using (complement_fixed_iff_square hn e).mp he
  apply Subtype.ext
  exact Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0)
    (hdsq.trans hesq.symm)

/-- A supplied square root gives the unique complement-fixed divisor. -/
theorem square_root_is_unique_fixed {n r : ℕ} (hn : n ≠ 0)
    (hr : r * r = n) :
    ∃! d : Divisor n, d.1 = r ∧ IsFixed hn d := by
  have hrdvd : r ∣ n := ⟨r, hr.symm⟩
  let d : Divisor n :=
    ⟨r, Nat.mem_divisors.mpr ⟨hrdvd, hn⟩⟩
  refine ⟨d, ⟨rfl, (complement_fixed_iff_square hn d).mpr hr⟩, ?_⟩
  intro e he
  exact complement_fixed_unique hn
    ((complement_fixed_iff_square hn e).mpr (by simpa [he.1] using hr))
    ((complement_fixed_iff_square hn d).mpr hr)

/-- Bundled orbit structure of the divisor complement involution. -/
def ComplementOrbitStructure (n : ℕ) : Prop :=
  ∀ hn : n ≠ 0,
    ((∃ d : Divisor n, IsFixed hn d) ↔ IsNatSquare n) ∧
    (∀ d e : Divisor n, IsFixed hn d → IsFixed hn e → d = e)

/-- Every positive integer has the square/fixed-point orbit structure. -/
theorem COMPLEMENT_ORBIT_STRUCTURE {n : ℕ} (hn : 0 < n) :
    ComplementOrbitStructure n := by
  intro hne
  constructor
  · exact complement_fixed_exists_iff_square hne
  · intro d e hd he
    exact complement_fixed_unique hne hd he

end DivisorComplement
end FactorExtrema
