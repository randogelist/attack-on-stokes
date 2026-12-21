import Mathlib

/-! The inverse different makes the trace pairing integral on paired ideals. -/
namespace FrontierPrime.Expanded.IdealOrbit
open NumberField
open scoped nonZeroDivisors
set_option autoImplicit false

variable (K : Type) [Field K] [NumberField K]

theorem trace_integer {J J' : Ideal (𝓞 K)} {a x y : 𝓞 K} (ha : a ≠ 0)
    (he : Ideal.span {a} = differentIdeal ℤ (𝓞 K) * J * J') (hx : x ∈ J) (hy : y ∈ J') :
    ∃ n : ℤ, Algebra.trace ℚ K (((x : K) * (y : K)) / (a : K)) = (n : ℚ) := by
  have ha' : (a : K) ≠ 0 := (Subalgebra.coe_eq_zero _).not.mpr ha
  have hD : (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
    rw [coeIdeal_differentIdeal ℤ ℚ K (𝓞 K)]
    exact inv_ne_zero (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
  have hp : (x : K) * (y : K) / (a : K) ∈
      (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
    refine (FractionalIdeal.mem_inv_iff hD).mpr ?_
    intro z hz
    obtain ⟨d,hd,rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mp hz
    have hm : d * x * y ∈ Ideal.span {a} := by
      rw [he]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_mul hd hx) hy
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hm
    have hb' : (d : K) * (x : K) * (y : K) = (a : K) * (b : K) :=
      congrArg (fun u : 𝓞 K => (u : K)) hb
    refine (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mpr ⟨b,?_⟩
    change (b : K) = (x : K) * (y : K) / (a : K) * (d : K)
    rw [div_mul_eq_mul_div, eq_div_iff ha', mul_comm (b : K), ← hb']
    ring
  rw [coeIdeal_differentIdeal ℤ ℚ K (𝓞 K), inv_inv] at hp
  obtain ⟨n,hn⟩ := (FractionalIdeal.mem_dual one_ne_zero).mp hp 1
    ((FractionalIdeal.mem_one_iff (𝓞 K)⁰).mpr ⟨1, map_one _⟩)
  rw [Algebra.traceForm_apply, mul_one] at hn
  exact ⟨n, by simpa using hn.symm⟩

end FrontierPrime.Expanded.IdealOrbit
