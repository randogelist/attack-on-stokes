import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckePlaces
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeNewtonFactor

/-!
# WX-01. The local degree of a number-field standard

At p^m the relevant place powers correspond exactly to the primes
above p whose residue degree divides m. This gives a trace sequence
of degree at most [K : ℚ] at every prime, including the ramified ones.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX01.PlaceLog

open NumberField WX02 Newton
open scoped Classical

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

abbrev rationalIdeal (p : Nat.Primes) := Ideal.span {(p.val : ℤ)}

abbrev Above (K : Type) [Field K] [NumberField K] (p : Nat.Primes) :=
  (rationalIdeal p).primesOver (𝓞 K)

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}

def placeOf (P : ↥(Above K p)) : Place K :=
  ⟨P.val, P.property.1, Ideal.ne_bot_of_mem_primesOver
    (show rationalIdeal p ≠ ⊥ by simpa [rationalIdeal] using p.property.ne_zero) P.property⟩

def residue (P : ↥(Above K p)) : ℕ := P.val.inertiaDeg ℤ

theorem residue_pos (P : ↥(Above K p)) : 0 < residue P :=
  P.val.inertiaDeg_pos ℤ

theorem residue_sum_le (K : Type) [Field K] [NumberField K] (p : Nat.Primes) :
    (∑ P : ↥(Above K p), residue P) ≤ Module.finrank ℚ K := by
  rw [← RingOfIntegers.rank K, ← Ideal.sum_ramification_inertia_eq_finrank
    (rationalIdeal p) (𝓞 K)]
  exact Finset.sum_le_sum fun P _ => Nat.le_mul_of_pos_left _ (P.val.ramificationIdx_pos ℤ)

/-- The unique power giving index p^m, with exponent stored one below
its mathematical value. Only used when the residue degree divides m > 0. -/
private def slot (m : ℕ) (P : ↥(Above K p)) : Place K × ℕ :=
  (placeOf P, m / residue P - 1)

private theorem slot_injective (m : ℕ) :
    Function.Injective (slot (K := K) (p := p) m) := by
  intro P Q he
  exact Subtype.ext (congrArg (fun x : Place K × ℕ => x.1.asIdeal) he)

private theorem quotient_pos (P : ↥(Above K p)) {m : ℕ} (hm : 0 < m)
    (hd : residue P ∣ m) : 0 < m / residue P :=
  Nat.div_pos (Nat.le_of_dvd hm hd) (residue_pos P)

private theorem slot_mem (P : ↥(Above K p)) {m : ℕ} (hm : 0 < m)
    (hd : residue P ∣ m) : slot m P ∈ powers K (p.val ^ m) := by
  apply mem_powers.mpr
  change Ideal.absNorm P.val ^ (m / residue P - 1 + 1) = p.val ^ m
  rw [Nat.sub_add_cancel (quotient_pos P hm hd), ← Ideal.pow_inertiaDeg p.val P.val,
    ← pow_mul]
  exact congrArg (p.val ^ ·) (Nat.mul_div_cancel' hd)

private theorem slot_preimage {x : Place K × ℕ} {m : ℕ} (hx : x ∈ powers K (p.val ^ m)) :
    ∃ P : ↥(Above K p), residue P ∣ m ∧ slot m P = x := by
  rcases x with ⟨v, j⟩
  have he := mem_powers.mp hx
  have hb : below v = p.val := (over_power p.property he).1
  let hv : v.asIdeal.LiesOver (Ideal.span {(p.val : ℤ)}) := by
    rw [← hb]
    exact Int.liesOver_span_absNorm v.asIdeal
  let P : ↥(Above K p) := ⟨v.asIdeal, v.isPrime, hv⟩
  have hj : residue P * (j + 1) = m := by
    apply Nat.pow_right_injective p.property.two_le
    change p.val ^ (v.asIdeal.inertiaDeg ℤ * (j + 1)) = p.val ^ m
    rw [pow_mul, Ideal.pow_inertiaDeg p.val v.asIdeal]
    exact he
  refine ⟨P, ⟨j + 1, hj.symm⟩, ?_⟩
  change (v, m / residue P - 1) = (v, j)
  rw [← hj, Nat.mul_div_cancel_left _ (residue_pos P), Nat.add_sub_cancel]

private theorem slot_weight (a : Place K → ℂ) (P : ↥(Above K p)) {m : ℕ}
    (hm : 0 < m) (hd : residue P ∣ m) :
    ray (residue P) (a (placeOf P)) m = (m : ℂ) * weight a (slot m P) := by
  have hn : ((m / residue P : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (quotient_pos P hm hd).ne'
  have he : (residue P : ℂ) * ((m / residue P : ℕ) : ℂ) = (m : ℂ) := by
    exact_mod_cast Nat.mul_div_cancel' hd
  rw [ray, if_pos ⟨hd, hm⟩, weight, ← Nat.cast_add_one]
  change _ = (m : ℂ) * (a (placeOf P) ^ (m / residue P - 1 + 1) /
    ((m / residue P - 1 + 1 : ℕ) : ℂ))
  rw [Nat.sub_add_cancel (quotient_pos P hm hd), ← he, mul_assoc, mul_div_cancel₀ _ hn]

/-- Finite trace at a single rational prime, including the zero terms
at places whose residue degree does not divide the exponent. -/
def primeTrace (a : Place K → ℂ) (p : Nat.Primes) (m : ℕ) : ℂ :=
  ∑ P : ↥(Above K p), ray (residue P) (a (placeOf P)) m

/-- Recover all weighted powers from the original logarithmic coefficient
definition. In particular this counts distinct places of equal degree. -/
theorem trace_formula (a : Place K → ℂ) (p : Nat.Primes) (m : ℕ) :
    traceSeq (coeff a) p.val m = primeTrace a p m := by
  unfold primeTrace
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [traceSeq]
  let S := (Finset.univ : Finset ↥(Above K p)).filter fun P => residue P ∣ m
  have hs : (∑ P ∈ S, ray (residue P) (a (placeOf P)) m) =
      ∑ P : ↥(Above K p), ray (residue P) (a (placeOf P)) m := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun P hP hn => ?_
    unfold ray
    apply if_neg
    exact fun h => hn (Finset.mem_filter.mpr ⟨hP, h.1⟩)
  rw [← hs, traceSeq, coeff, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun P _ => slot m P)
    (fun P hP => slot_mem P hm (Finset.mem_filter.mp hP).2)
    (fun _ _ _ _ he => slot_injective m he) ?_
    (fun P hP => slot_weight a P hm (Finset.mem_filter.mp hP).2)
  intro x hx
  obtain ⟨P, hd, he⟩ := slot_preimage (p := p) hx
  exact ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, he⟩

theorem trace_degree (a : Place K → ℂ) (p : Nat.Primes) :
    Degree (traceSeq (coeff a) p.val) (Module.finrank ℚ K) := by
  have he : traceSeq (coeff a) p.val =
      ∑ P : ↥(Above K p), ray (residue P) (a (placeOf P)) := by
    funext m
    rw [Finset.sum_apply, trace_formula, primeTrace]
  rw [he]
  refine Degree.mono ?_ (residue_sum_le K p)
  exact Degree.sum Finset.univ (fun P : ↥(Above K p) => ray (residue P) (a (placeOf P)))
    residue fun P _ => ray_degree (residue_pos P) _

#print axioms residue_sum_le
#print axioms trace_formula
#print axioms trace_degree

end Secondgen.Admission.OddURH.WX01.PlaceLog

end
