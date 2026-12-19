import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.Spine.Series
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! The two progressions at the endpoints of the dyadic expansion.
Both are obtained by splitting or shifting absolutely summable series. -/

noncomputable section

namespace Secondgen.Admission.Anchored

open OZDIAsym OZDIAsym.OddDensity

/-- Real Dirichlet series after deleting the initial term at 1. -/
theorem centered_sites (k : ℕ) :
    HasSum (fun i : ℕ => 1 / ((i : ℝ) + 2) ^ (2 * k + 3)) (centered k) := by
  have h : HasSum (fun i : ℕ => ((GP.weight i * point i ^ k : ℝ) : ℂ))
      (riemannZeta ((2 * k + 3 : ℕ) : ℂ)) := by
    simpa [shiftedJet, zetaJet, GP.feature, Complex.ofReal_mul, Complex.ofReal_pow]
      using shiftedJet_hasSum k (0, 0)
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one] at h
  have hc : HasSum (fun i : ℕ => ((GP.weight (i + 1) * point (i + 1) ^ k : ℝ) : ℂ))
      (riemannZeta ((2 * k + 3 : ℕ) : ℂ) - 1) := by
    simpa [GP.weight, point] using h
  have hr : HasSum (fun i : ℕ => GP.weight (i + 1) * point (i + 1) ^ k)
      (centered k) := by
    simpa only [centered, Complex.ofReal_re] using Complex.hasSum_re hc
  refine hr.congr_fun ?_
  intro i
  simp only [GP.weight, point, Nat.cast_add, Nat.cast_one]
  rw [show (i : ℝ) + 1 + 1 = (i : ℝ) + 2 by ring, div_pow, one_pow, ← pow_mul,
    div_mul_div_comm, one_mul, ← pow_add, Nat.add_comm 3 (2 * k)]

private def oddSite (p i : ℕ) : ℝ := 1 / (2 * (i : ℝ) + 3) ^ p

private theorem oddSite_summable (p : ℕ) (hp : 1 < p) : Summable (oddSite p) := by
  have hi : Function.Injective (fun i : ℕ => 2 * i + 3) := by
    intro i j h
    dsimp at h
    omega
  have hs := (Real.summable_one_div_nat_pow.mpr hp).comp_injective hi
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, oddSite] using hs

private theorem oddSite_tail (p : ℕ) (hp : 1 < p) :
    HasSum (fun i : ℕ => oddSite p (i + 1)) ((∑' i, oddSite p i) - 1 / (3 : ℝ) ^ p) := by
  have ht := (hasSum_nat_add_iff' 1).mpr (oddSite_summable p hp).hasSum
  rw [Finset.sum_range_one, show oddSite p 0 = 1 / (3 : ℝ) ^ p by simp [oddSite]] at ht
  exact ht

private theorem oddSite_left (p i : ℕ) :
    1 / (2 * ((i : ℝ) + 2) - 1) ^ p = oddSite p i := by
  rw [oddSite, show 2 * ((i : ℝ) + 2) - 1 = 2 * (i : ℝ) + 3 by ring]

private theorem oddSite_right (p i : ℕ) :
    1 / (2 * ((i : ℝ) + 2) + 1) ^ p = oddSite p (i + 1) := by
  rw [oddSite, Nat.cast_add, Nat.cast_one,
    show 2 * ((i : ℝ) + 2) + 1 = 2 * ((i : ℝ) + 1) + 3 by ring]

/-- The two positive progressions count every odd integer from 3 twice,
except for 3 itself. The even part of the original series rescales by 2⁻ᵖ. -/
theorem even_sites (k : ℕ) :
    HasSum (fun i : ℕ =>
      1 / (2 * ((i : ℝ) + 2) - 1) ^ (2 * k + 3) +
      1 / (2 * ((i : ℝ) + 2) + 1) ^ (2 * k + 3))
      ((2 - (1 / 2 : ℝ) ^ (2 * k + 2)) * centered k -
        1 / (2 : ℝ) ^ (2 * k + 2) - 1 / (3 : ℝ) ^ (2 * k + 3)) := by
  let p := 2 * k + 3
  let f : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 2) ^ p
  let a := 1 / (2 : ℝ) ^ p
  have hf : HasSum f (centered k) := centered_sites k
  have he : HasSum (fun i : ℕ => f (2 * i)) (a * centered k + a) := by
    have ht : HasSum (fun i : ℕ => f (2 * (i + 1))) (a * centered k) := by
      refine (hf.mul_left a).congr_fun ?_
      intro i
      simp only [f, a, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      rw [show 2 * ((i : ℝ) + 1) + 2 = 2 * ((i : ℝ) + 2) by ring, mul_pow,
        div_mul_div_comm, one_mul]
    have hfull := (hasSum_nat_add_iff (f := fun i : ℕ => f (2 * i)) 1).mp ht
    rw [Finset.sum_range_one, show f (2 * 0) = a by simp [f, a]] at hfull
    exact hfull
  have hp : 1 < p := by
    unfold p
    omega
  have hg := (oddSite_summable p hp).hasSum
  have ho : HasSum (fun i : ℕ => f (2 * i + 1)) (∑' i, oddSite p i) := by
    refine hg.congr_fun ?_
    intro i
    simp only [f, oddSite, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [show 2 * (i : ℝ) + 1 + 2 = 2 * (i : ℝ) + 3 by ring]
  have hsplit := hf.unique (HasSum.even_add_odd (f := f) he ho)
  have hodd : (∑' i, oddSite p i) = centered k - (a * centered k + a) := by
    linarith only [hsplit]
  have ha : 2 * a = 1 / (2 : ℝ) ^ (2 * k + 2) := by
    unfold a p
    rw [show 2 * k + 3 = 2 * k + 2 + 1 by omega, pow_succ]
    field_simp <;> ring
  have hb : (1 / 2 : ℝ) ^ (2 * k + 2) = 2 * a := by rw [div_pow, one_pow, ha]
  have hvalue : (2 - (1 / 2 : ℝ) ^ (2 * k + 2)) * centered k -
      1 / (2 : ℝ) ^ (2 * k + 2) - 1 / (3 : ℝ) ^ (2 * k + 3) =
      (∑' i, oddSite p i) + ((∑' i, oddSite p i) - 1 / (3 : ℝ) ^ p) := by
    rw [hb, ← ha]
    change (2 - 2 * a) * centered k - 2 * a - 1 / (3 : ℝ) ^ p = _
    rw [hodd]
    ring
  rw [hvalue]
  refine (hg.add (oddSite_tail p hp)).congr_fun ?_
  intro i
  rw [oddSite_left, oddSite_right]

/-- Subtracting the shift telescopes, leaving only the term at 3. -/
theorem odd_sites (k : ℕ) :
    HasSum (fun i : ℕ =>
      1 / (2 * ((i : ℝ) + 2) - 1) ^ (2 * k + 2) -
      1 / (2 * ((i : ℝ) + 2) + 1) ^ (2 * k + 2))
      (1 / (3 : ℝ) ^ (2 * k + 2)) := by
  have hp : 1 < 2 * k + 2 := by omega
  have hs := (oddSite_summable _ hp).hasSum.sub (oddSite_tail _ hp)
  rw [sub_sub_cancel] at hs
  refine hs.congr_fun ?_
  intro i
  rw [oddSite_left, oddSite_right]

end Secondgen.Admission.Anchored

end
