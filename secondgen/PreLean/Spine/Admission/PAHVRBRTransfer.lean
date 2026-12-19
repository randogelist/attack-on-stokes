import PreLean.Spine.Admission.PAHVRBRDecay
import PreLean.Spine.Admission.PAHVRBRNoise

/-!
# Transferring decay to the original arithmetic cutoff

An absolute o(1) comparison before shifting gives an o(2^d) comparison
after shifting. This also applies to the single diagonal on a relation.
-/

namespace Secondgen.Admission

open Filter
open scoped Topology

theorem brShift_const_mul (u : ℕ → ℂ) (c : ℂ) (d N : ℕ) :
    brShift d (fun i => c * u i) N = c * brShift d u N := by
  induction d generalizing N with
  | zero => rfl
  | succ d ih =>
    simp only [brShift, ih]
    ring

theorem brShift_exact_limit (p : Poly) (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (hc : ∀ᶠ N in atTop, N ≤ (d N + 2) ^ 3) :
    Tendsto (fun N => brShift (d N) (brExact p) N) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [pow_zero, one_mul] using (brShift_exact_summable p d hd hc 0).tendsto_atTop_zero

theorem brShift_transfer (p : Poly) (u : ℕ → ℂ) (c : ℂ)
    (h : Tendsto (fun N => u N - c * brExact p N) atTop (𝓝 0))
    (d : ℕ → ℕ) (hd : Tendsto d atTop atTop) (hc : ∀ᶠ N in atTop, N ≤ (d N + 2) ^ 3) :
    Tendsto (fun N => brShift (d N) u N / (2 : ℂ) ^ (d N)) atTop (𝓝 0) := by
  have he : Tendsto (fun N => brShift (d N) (brExact p) N / (2 : ℂ) ^ (d N))
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_div, norm_pow, Complex.norm_two] using
      (brShift_exact_limit p d hd hc).norm.div_atTop
        ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp hd)
  have ht := (brShift_noise_limit _ h d).add (he.const_mul c)
  rw [mul_zero, add_zero] at ht
  refine ht.congr' ?_
  filter_upwards with N
  rw [brShift_sub, brShift_const_mul, sub_div, mul_div_assoc, sub_add_cancel]

theorem brAdjusted_shift_limit (p : Poly) (k l : ℕ → ℕ)
    (hk : ∀ᶠ N in atTop, N ≤ k N) (hl : ∀ᶠ N in atTop, k N < l N)
    (d : ℕ → ℕ) (hd : Tendsto d atTop atTop) (hc : ∀ᶠ N in atTop, N ≤ (d N + 2) ^ 3) :
    Tendsto (fun N => brShift (d N) (brAdjusted p k l) N / (2 : ℂ) ^ (d N)) atTop (𝓝 0) :=
  brShift_transfer p _ _ (brAdjusted_error p k l hk hl) d hd hc

theorem brDifference_shift_limit (p : Poly) (hp : Relation p) (k l : ℕ → ℕ)
    (hk : ∀ᶠ N in atTop, N ≤ k N) (hl : ∀ᶠ N in atTop, k N < l N)
    (d : ℕ → ℕ) (hd : Tendsto d atTop atTop) (hc : ∀ᶠ N in atTop, N ≤ (d N + 2) ^ 3) :
    Tendsto (fun N => brShift (d N) (brDifference p k l) N / (2 : ℂ) ^ (d N)) atTop (𝓝 0) :=
  brShift_transfer p _ _ (brDifference_relation_error p k l hk hl hp) d hd hc

theorem brSingle_shift_limit (p : Poly) (hp : Relation p)
    (d : ℕ → ℕ) (hd : Tendsto d atTop atTop) (hc : ∀ᶠ N in atTop, N ≤ (d N + 2) ^ 3) :
    Tendsto (fun N => brShift (d N) (brSingle p) N / (2 : ℂ) ^ (d N)) atTop (𝓝 0) :=
  brShift_transfer p _ _ (brSingle_error p hp) d hd hc

theorem brAdjusted_sqrt_limit (p : Poly) (k l : ℕ → ℕ)
    (hk : ∀ᶠ N in atTop, N ≤ k N) (hl : ∀ᶠ N in atTop, k N < l N) :
    Tendsto (fun N => brShift (Nat.sqrt N) (brAdjusted p k l) N / (2 : ℂ) ^ Nat.sqrt N)
      atTop (𝓝 0) :=
  brAdjusted_shift_limit p k l hk hl Nat.sqrt brSqrt_sublinear.1 brSqrt_cube.1

theorem brSingle_sqrt_limit (p : Poly) (hp : Relation p) :
    Tendsto (fun N => brShift (Nat.sqrt N) (brSingle p) N / (2 : ℂ) ^ Nat.sqrt N)
      atTop (𝓝 0) :=
  brSingle_shift_limit p hp Nat.sqrt brSqrt_sublinear.1 brSqrt_cube.1

end Secondgen.Admission
