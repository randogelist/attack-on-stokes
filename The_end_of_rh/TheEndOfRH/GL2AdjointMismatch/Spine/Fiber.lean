import TheEndOfRH.GrandRHGL12.Spine.Arithmetic
import Mathlib.NumberTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Data.Fintype.EquivFin

/-! The number of places above any rational prime is at most the field degree. -/

set_option autoImplicit false
noncomputable section

namespace GL2Mismatch

open GrandRHGL12.Arithmetic NumberField IsDedekindDomain
open scoped NumberField Classical

universe u
variable (K : Type u) [Field K] [NumberField K]

private theorem fiberEmbedding (P : Ideal ℤ) [P.IsMaximal] :
    Nonempty (↥(P.primesOver (𝓞 K)) ↪ Fin (Module.finrank ℚ K)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fin, ← RingOfIntegers.rank K,
    ← Ideal.sum_ramification_inertia_eq_finrank P (𝓞 K),
    ← Finset.card_univ, Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun I _ => ?_
  exact Nat.mul_pos (I.val.ramificationIdx_pos ℤ) (I.val.inertiaDeg_pos ℤ)

/-- Give each prime ideal a rational prime, a positive residue degree and
a slot that distinguishes it from all other ideals over the same prime. -/
theorem place_data :
    ∃ (d : ℕ) (p f : PrimePlace K → ℕ) (slot : PrimePlace K → Fin d),
      (∀ v, (p v).Prime) ∧ (∀ v, 0 < f v) ∧ (∀ v, q v = p v ^ f v) ∧
      Function.Injective (fun v => (p v, slot v)) := by
  let base (n : ℕ) : Ideal ℤ := Ideal.span {(n : ℤ)}
  let p (v : PrimePlace K) := Ideal.absNorm (Ideal.under ℤ v.asIdeal)
  let f (v : PrimePlace K) := (base (p v)).inertiaDeg' v.asIdeal
  have hp (v : PrimePlace K) : (p v).Prime := by
    letI : NeZero v.asIdeal := ⟨v.ne_bot⟩
    exact Nat.absNorm_under_prime v.asIdeal
  have hq (v : PrimePlace K) : q v = p v ^ f v := by
    letI : v.asIdeal.LiesOver (Ideal.span {(p v : ℤ)}) :=
      Int.liesOver_span_absNorm v.asIdeal
    exact Ideal.absNorm_eq_pow_inertiaDeg' v.asIdeal (hp v)
  have hf (v : PrimePlace K) : 0 < f v := by
    apply Nat.pos_of_ne_zero
    intro hz
    have h := hq v
    rw [hz, pow_zero] at h
    change Ideal.absNorm v.asIdeal = 1 at h
    exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  let code (n : ℕ) (hn : n.Prime) :
      ↥((base n).primesOver (𝓞 K)) ↪ Fin (Module.finrank ℚ K) := by
    letI : Fact n.Prime := ⟨hn⟩
    letI : (base n).IsMaximal := Int.ideal_span_isMaximal_of_prime n
    exact Classical.choice (fiberEmbedding K (base n))
  have mem (v : PrimePlace K) (n : ℕ) (he : p v = n) :
      v.asIdeal ∈ (base n).primesOver (𝓞 K) := by
    subst n
    exact ⟨v.isPrime, Int.liesOver_span_absNorm v.asIdeal⟩
  let slot (v : PrimePlace K) :=
    code (p v) (hp v) ⟨v.asIdeal, mem v (p v) rfl⟩
  have hslot (v : PrimePlace K) (n : ℕ) (hn : n.Prime) (he : p v = n) :
      slot v = code n hn ⟨v.asIdeal, mem v n he⟩ := by
    subst n
    rfl
  refine ⟨Module.finrank ℚ K, p, f, slot, hp, hf, hq, ?_⟩
  intro v w h
  have he : p v = p w := congrArg Prod.fst h
  have hs : slot v = slot w := congrArg Prod.snd h
  rw [hslot v (p w) (hp w) he, hslot w (p w) (hp w) rfl] at hs
  have hI := (code (p w) (hp w)).injective hs
  exact HeightOneSpectrum.ext (congrArg
    (fun I : ↥((base (p w)).primesOver (𝓞 K)) => I.val) hI)

end GL2Mismatch
end
