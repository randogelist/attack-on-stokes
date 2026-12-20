import FRONTIER_PRIME.AxisUnit.PrimeDefs

/-! The finite difference reads precisely the prime powers up to the
height. For each prime the number of such powers is the local cutoff in ψ. -/

namespace FrontierPrime.AU
set_option autoImplicit false

private theorem prime_cutoff {m n q v : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hv : 2 ≤ v)
    (hq : q.Prime) (l : ℕ) :
    normPower m n (q, l) ≤ v ↔ l < Nat.log q v / UC.inertiaDegree m n q := by
  have hf := (UC.local_facts hm hn hq).1
  change q ^ (UC.inertiaDegree m n q * (l + 1)) ≤ v ↔
    l + 1 ≤ Nat.log q v / UC.inertiaDegree m n q
  rw [← Nat.le_log_iff_pow_le hq.one_lt (show v ≠ 0 by omega),
    Nat.le_div_iff_mul_le hf, Nat.mul_comm (l + 1)]

private theorem prime_read_term {m n q v : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hv : 2 ≤ v)
    (hq : q.Prime) (l : ℕ) :
    readout v (primeProfile m n (q, l)) =
      if l < Nat.log q v / UC.inertiaDegree m n q then weight m n q else 0 := by
  change readout v (fun t => weight m n q * ramp (normPower m n (q, l)) t) = _
  rw [read_mul, ramp_read hv (hq.two_le.trans (normPower_ge hm hn hq l))]
  by_cases h : l < Nat.log q v / UC.inertiaDegree m n q
  · rw [if_pos ((prime_cutoff hm hn hv hq l).mpr h), if_pos h, mul_one]
  · rw [if_neg (mt (prime_cutoff hm hn hv hq l).mp h), if_neg h, mul_zero]

private theorem prime_read_local {m n q v : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hv : 2 ≤ v)
    (hq : q.Prime) :
    (∑ l ∈ Finset.range v, readout v (primeProfile m n (q, l))) = UC.localMass m n v q := by
  let L := Nat.log q v / UC.inertiaDegree m n q
  have hL : L ≤ v := (Nat.div_le_self _ _).trans (Nat.log_le_self q v)
  calc
    _ = ∑ l ∈ Finset.range L, readout v (primeProfile m n (q, l)) := by
      symm
      refine Finset.sum_subset (Finset.range_mono hL) ?_
      intro l _ hl
      have h : ¬ l < L := fun he => hl (Finset.mem_range.mpr he)
      rw [prime_read_term hm hn hv hq l, if_neg h]
    _ = ∑ _l ∈ Finset.range L, weight m n q := by
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [prime_read_term hm hn hv hq l, if_pos (Finset.mem_range.mp hl)]
    _ = UC.localMass m n v q := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, weight, if_pos hq,
        UC.localMass, Nat.cast_mul]
      unfold L
      ring

theorem prime_read_sum {m n v : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hv : 2 ≤ v) :
    HasSum (fun p : ℕ × ℕ => readout v (primeProfile m n p)) (UC.psi m n v) := by
  let P := (Finset.Icc 2 v).filter Nat.Prime
  have he : (∑ p ∈ P ×ˢ Finset.range v, readout v (primeProfile m n p)) = UC.psi m n v := by
    rw [Finset.sum_product, UC.psi]
    refine Finset.sum_congr rfl fun q hq => ?_
    exact prime_read_local hm hn hv (Finset.mem_filter.mp hq).2
  rw [← he]
  apply hasSum_sum_of_ne_finset_zero
  rintro ⟨q, l⟩ h
  by_cases hq : q.Prime
  · rw [prime_read_term hm hn hv hq l]
    apply if_neg
    intro hl
    have hqv := (normPower_ge hm hn hq l).trans ((prime_cutoff hm hn hv hq l).mpr hl)
    have hlv := hl.trans_le ((Nat.div_le_self _ _).trans (Nat.log_le_self q v))
    exact h (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hq.two_le, hqv⟩, hq⟩, Finset.mem_range.mpr hlv⟩)
  · change readout v (fun t => weight m n q * ramp (normPower m n (q, l)) t) = 0
    rw [read_mul, weight, if_neg hq, zero_mul]

end FrontierPrime.AU
