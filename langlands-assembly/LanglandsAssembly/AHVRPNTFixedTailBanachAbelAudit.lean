import LanglandsAssembly.AHVRPNTFixedTailBanachAbel

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace LanglandsAssembly
namespace AHVRPNTFixedTailBanachAbelAudit

open AHVRPNTFixedTailBanachAbel

/-!
# Banach Abel fixed-tail audit

Theorems here are pure normed-space statements.  They do not consume
AHVRPNT reconstruction, RH, GRH, or any arithmetic provider.
-/

example
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℕ → ℝ) (z : ℕ → E) (B : ℝ)
    (hf0 : ∀ n, 0 ≤ f n)
    (hanti : Antitone f)
    (hB : ∀ n, ‖∑ i ∈ Finset.range n, z i‖ ≤ B)
    (n : ℕ) :
    ‖∑ i ∈ Finset.range n, f i • z i‖ ≤ B * f 0 :=
  norm_weighted_range_le f z B hf0 hanti hB n

example
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → E) (f : ℕ → ℝ) (B : ℝ)
    (hA : ∀ n, ‖A n‖ ≤ B)
    (hf0 : ∀ n, 0 ≤ f n)
    (hanti : Antitone f)
    (m N : ℕ) :
    ‖∑ i ∈ Finset.range N,
        f (m + i) • (A (m + i + 1) - A (m + i))‖ ≤
      (2 * B) * f m :=
  norm_weighted_increment_block_le A f B hA hf0 hanti m N

example (b : ℝ) (hb : 0 ≤ b) :
    Antitone (powerWeight b) :=
  powerWeight_antitone b hb

example
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → E) (B b : ℝ)
    (hA : ∀ n, ‖A n‖ ≤ B)
    (hb : 0 ≤ b)
    (m N : ℕ) :
    ‖∑ i ∈ Finset.range N,
        powerWeight b (m + i) •
          (A (m + i + 1) - A (m + i))‖ ≤
      (2 * B) * powerWeight b m :=
  norm_power_weighted_increment_block_le A B b hA hb m N

#print axioms LanglandsAssembly.AHVRPNTFixedTailBanachAbel.norm_weighted_range_le
#print axioms LanglandsAssembly.AHVRPNTFixedTailBanachAbel.norm_weighted_increment_block_le
#print axioms LanglandsAssembly.AHVRPNTFixedTailBanachAbel.powerWeight_nonneg
#print axioms LanglandsAssembly.AHVRPNTFixedTailBanachAbel.powerWeight_antitone
#print axioms LanglandsAssembly.AHVRPNTFixedTailBanachAbel.norm_power_weighted_increment_block_le

end AHVRPNTFixedTailBanachAbelAudit
end LanglandsAssembly
