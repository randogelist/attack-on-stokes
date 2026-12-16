import BKQRH_OZDI.Unbounded.Spine.Resolution
namespace BKQRH_OZDI.Unbounded
open BKQ BKQ.RHRamanujan
-- Candidate arithmetic adapter; the native kernel must construct it.
def CX_INTEGER_TRANSPORT (B : ℕ → Prop) (R : Resolution B) : Prop :=
  AllOddIrrational → ∀ P : Phase.Probe, P ≠ 0 →
    ∃ d : ℕ, ∀ m : ℕ, B m → d ≤ R.order m →
      Phase.value P = 0 →
      ∃ z : ℤ, 0 < (z : ℝ) ∧
        (z : ℝ) ≤ (R.denominator m : ℝ) * R.error m
theorem extension_of_transport (B : ℕ → Prop) (h : Supported B)
    (R : Resolution B) (ht : CX_INTEGER_TRANSPORT B R) :
    BKQRH_EXTENSION := by
  intro ho
  change Function.Injective (MvPolynomial.aeval OZDI.jet)
  intro P Q he
  by_contra hn
  have hp : P - Q ≠ 0 := sub_ne_zero.mpr hn
  have hz : Phase.value (P-Q) = 0 := by
    change MvPolynomial.aeval OZDI.jet (P-Q) = 0
    rw [map_sub, he, sub_self]
  obtain ⟨d, hd⟩ := ht ho (P-Q) hp
  obtain ⟨m, hb, hr, hs⟩ := select B h R d
  obtain ⟨z, hpz, hzle⟩ := hd m hb hr hz
  exact Accelerated.integer_gap z hpz (lt_of_le_of_lt hzle hs)
end BKQRH_OZDI.Unbounded
