import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandAdditive

/-!
# Recognizing a finite character product

Each imprimitive presentation contributes the entire function at its
conductor. A comparison through p and p² gives the strip Re s > 1/3.
Two-sided reflection of the marks recovers the remaining strip. The
list is fixed before any zero is chosen.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

open Filter LanglandsAssembly TheEndOfRH

theorem Completed.reflect_mark {Z : ℂ → Prop} (A : Completed Z) {s : ℂ} (hs : Z s) :
    Z (1 - star s) := by
  obtain ⟨_, _, he⟩ := A.equation
  exact (A.marks _).mpr (by rw [he, (A.marks _).mp hs, star_zero, mul_zero])

def characterMarks (T : WX01.DirichletTwist) : ℂ → Prop :=
  WX01.twistedPrimitiveMarks.nontrivialZero (T.primitive, T.shift)

def characterTerm (T : WX01.DirichletTwist) : Completed (characterMarks T) :=
  Primitive.object T.primitive T.shift

structure CharacterPresentation (Z : ℂ → Prop) where
  count : ℕ
  term : Fin count → WX01.DirichletTwist
  marks : ∀ s, Z s ↔ ∃ i, characterMarks (term i) s

namespace CharacterPresentation

variable {Z : ℂ → Prop} {n : ℕ} (T : Fin n → WX01.DirichletTwist)

theorem term_iff (U : WX01.DirichletTwist) (s : ℂ) :
    characterMarks U s ↔ InCriticalStrip s ∧ U.value s = 0 :=
  ⟨fun h => ⟨h.1, (U.zero_iff h.1).mpr h.2⟩,
    fun h => ⟨h.1, (U.zero_iff h.1).mp h.2⟩⟩

def of_product {f : ℂ → ℂ} (hz : ∀ s, Z s ↔ InCriticalStrip s ∧ f s = 0)
    (h : WX01.OmitsFactors f (fun s => ∏ i, (T i).value s)) : CharacterPresentation Z where
  count := n
  term := T
  marks := by
    intro s
    rw [hz]
    constructor
    · rintro ⟨hs, he⟩
      obtain ⟨i, hi⟩ := (WX01.product_zero T h hs).mp he
      exact ⟨i, hs, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨hi.1, (WX01.product_zero T h hi.1).mpr ⟨i, hi.2⟩⟩

/-- At degree one the good prime values determine all good powers.
This route does not need reflection of the supplied marks. -/
def of_primes (U : WX01.DirichletTwist) (V : WX01.EulerBranch)
    (hz : ∀ s, Z s ↔ InCriticalStrip s ∧ V.value s = 0) (hv : WX01.LinearEuler V.coeff)
    (agree : ∀ᶠ p : ℕ in atTop, p.Prime → V.coeff p = U.localValue p) :
    CharacterPresentation Z where
  count := 1
  term := fun _ => U
  marks := by
    have he : ∀ᶠ p : ℕ in atTop, p.Prime → V.coeff p = U.branch.coeff p := by
      filter_upwards [agree] with p hp
      intro h
      exact (hp h).trans (U.coeff_prime h).symm
    intro s
    rw [hz]
    constructor
    · rintro ⟨hs, h⟩
      exact ⟨0, (term_iff U s).mpr ⟨hs, (V.zero_iff_of_primes U.branch hv U.linear he hs).mp h⟩⟩
    · rintro ⟨_, h⟩
      obtain ⟨hs, hu⟩ := (term_iff U s).mp h
      exact ⟨hs, (V.zero_iff_of_primes U.branch hv U.linear he hs).mpr hu⟩

def branch : WX01.EulerBranch := WX01.EulerBranch.prod (fun i => (T i).branch)

theorem branch_marks (s : ℂ) :
    (InCriticalStrip s ∧ (branch T).value s = 0) ↔ ∃ i, characterMarks (T i) s :=
  (of_product (Z := fun w => InCriticalStrip w ∧ (branch T).value w = 0)
    (f := (branch T).value) T (fun _ => Iff.rfl)
    (WX01.OmitsFactors.of_eq (fun _ _ => rfl))).marks s

def of_two_powers (V : WX01.EulerBranch)
    (hz : ∀ s, Z s ↔ InCriticalStrip s ∧ V.value s = 0)
    (hr : ∀ s, Z s → Z (1 - star s)) (h : WX01.PrimeMatch V.coeff (branch T).coeff 3) :
    CharacterPresentation Z where
  count := n
  term := T
  marks := by
    have hi (s : ℂ) : 1 - star (1 - star s) = s := by simp
    have he (s : ℂ) (hs : 1/3 < s.re) : Z s ↔ ∃ i, characterMarks (T i) s := by
      rw [hz, ← branch_marks]
      exact and_congr_right (fun hs' =>
        V.zero_iff (branch T) h hs' (by norm_num) (by simpa using hs))
    intro s
    by_cases hs : 1/3 < s.re
    · exact he s hs
    have ht : 1/3 < (1 - star s).re := by
      rw [Complex.sub_re, Complex.one_re, Complex.star_def, Complex.conj_re]
      linarith
    constructor
    · intro hm
      obtain ⟨i, hu⟩ := (he _ ht).mp (hr _ hm)
      exact ⟨i, by simpa only [hi s] using (characterTerm (T i)).reflect_mark hu⟩
    · rintro ⟨i, hu⟩
      have hm := (he _ ht).mpr ⟨i, (characterTerm (T i)).reflect_mark hu⟩
      simpa only [hi s] using hr _ hm

theorem branch_bound (k : ℕ) (hk : k ≠ 0) : ‖(branch T).coeff k‖ ≤ (n : ℝ) := by
  change ‖(∑ i, (T i).logCoeff) k‖ ≤ _
  rw [Finset.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => (T i).coeff_bound hk)

def of_primes_squares (V : WX01.EulerBranch)
    (hz : ∀ s, Z s ↔ InCriticalStrip s ∧ V.value s = 0)
    (hr : ∀ s, Z s → Z (1 - star s))
    (support : ∀ k, ¬ IsPrimePow k → V.coeff k = 0)
    (C : ℝ) (hc : 0 ≤ C) (bound : ∀ k, k ≠ 0 → ‖V.coeff k‖ ≤ C)
    (S : Finset ℕ) (good : ∀ p : ℕ, p.Prime → p ∉ S →
      V.coeff p = (branch T).coeff p ∧ V.coeff (p^2) = (branch T).coeff (p^2)) :
    CharacterPresentation Z := by
  refine of_two_powers T V hz hr (WX01.PrimeMatch.of_primes_squares S ?_ good ?_)
  · intro k hk
    by_contra hn
    apply hk
    rw [support k hn]
    change 0 = (∑ i, (T i).logCoeff) k
    rw [Finset.sum_apply]
    exact (Finset.sum_eq_zero fun i _ => (T i).linear.support k hn).symm
  · refine ⟨C + n, by positivity, fun p hp m _ => ?_⟩
    have hn := pow_ne_zero m hp.ne_zero
    exact (norm_sub_le _ _).trans (add_le_add (bound _ hn) (branch_bound T _ hn))

end CharacterPresentation

end Secondgen.Admission.OddURH.GrandReadout

end
