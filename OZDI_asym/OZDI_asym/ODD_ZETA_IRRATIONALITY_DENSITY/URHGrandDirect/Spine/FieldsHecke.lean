import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHGrandDirect.Spine.Identification
import GaloisDedekindRH.Statement

/-! The field criterion also provides nonvacuous continuation existence.
Finite-order labels may inherit models through additional Euler deletions. -/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandDirect

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.GrandRHArithmeticSkeleton

variable {U : AutomorphicUniverse}

/-- For normalized reciprocal factors of degree at most d, the first d
positive prime-power coefficients already determine the denominator.
Pad shorter denominator lists by zero before applying the lemma. -/
theorem recover_denominator {a b : ℕ → ℂ} {p d : ℕ} {c e : ℕ → ℂ}
    (ha : a 1 = 1) (hb : b 1 = 1)
    (ra : LocalRecurrence a p d c) (rb : LocalRecurrence b p d e)
    (initial : ∀ k : ℕ, 0 < k → k ≤ d → a (p ^ k) = b (p ^ k)) :
    ∀ i : ℕ, i < d → c i = e i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have same := initial (i + 1) (Nat.succ_pos _) hi
    have hmin : min d (i + 1) = i + 1 := min_eq_right hi
    rw [ra i, rb i, hmin, Finset.sum_range_succ, Finset.sum_range_succ,
      Nat.sub_self, pow_zero, ha, hb, mul_one, mul_one] at same
    have prev : (∑ j ∈ Finset.range i, c j * a (p ^ (i - j))) =
        ∑ j ∈ Finset.range i, e j * b (p ^ (i - j)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hji := Finset.mem_range.mp hj
      rw [ih j hji (hji.trans hi), initial (i - j) (Nat.sub_pos_of_lt hji)
        ((Nat.sub_le i j).trans hi.le)]
    rw [prev] at same
    exact add_left_cancel same

/-- All primes are required, but a finite window at each prime suffices
even when the two known local recurrences start with different data. -/
theorem common_of_prime_windows {a b : ℕ → ℂ}
    (ha : a 1 = 1) (hb : b 1 = 1)
    (ma : ∀ x y : ℕ, Nat.Coprime x y → a (x * y) = a x * a y)
    (mb : ∀ x y : ℕ, Nat.Coprime x y → b (x * y) = b x * b y)
    (windows : ∀ p : ℕ, p.Prime → ∃ (d : ℕ) (c e : ℕ → ℂ),
      LocalRecurrence a p d c ∧ LocalRecurrence b p d e ∧
      ∀ k : ℕ, 0 < k → k ≤ d → a (p ^ k) = b (p ^ k)) :
    CommonEulerFactors a b := by
  refine ⟨ha, hb, ma, mb, ?_⟩
  intro p hp
  obtain ⟨d, c, e, ra, rb, win⟩ := windows p hp
  have he := recover_denominator ha hb ra rb win
  refine ⟨d, c, ra, ?_⟩
  intro n
  rw [rb n]
  apply Finset.sum_congr rfl
  intro i hi
  rw [he i (lt_of_lt_of_le (Finset.mem_range.mp hi) (min_le_left _ _))]

#print axioms recover_denominator
#print axioms common_of_prime_windows

open WX02 in
theorem euler_of_values (h : FieldValues U) : EulerFields U := by
  intro K fld nf
  obtain ⟨k, π, hol, val⟩ := h K
  refine ⟨k, π, fun _ => 1, hol, fun _ => by simp, ?_, ?_⟩
  · intro s hs
    have eq : twistedFactor (∅ : Finset (Place K)) (fun _ => 1) s =
        localFactor (∅ : Finset (Place K)) s := by
      funext v
      simp [twistedFactor, localFactor]
    rw [eq, val s hs]
    simpa [correction] using (trivial_euler (∅ : Finset (Place K)) hs)
  · rw [val 2 (by norm_num)]

theorem euler_iff_values : EulerFields U ↔ FieldValues U :=
  ⟨values_of_euler, euler_of_values⟩

theorem continuations_of_values (h : FieldValues U) : AllDedekindContinuationsExist := by
  intro K fld nf
  obtain ⟨k, π, hol, val⟩ := h K
  exact ⟨⟨U.standardL k 1 π, hol, val⟩⟩

/-- Existence and the line law for every continuation, including fields
that had no chosen continuation in the initial representation. -/
theorem all_fields_of_values (h : FieldValues U) (cx : GRAND_RH_on U) :
    ALL_FIELD_DEDEKIND_RH :=
  ALL_FIELD_DEDEKIND_OF_LITERAL (continuations_of_values h)
    (literal_of_trivial (fields_of_values h) cx)

theorem galois_of_euler (h : EulerFields U) (cx : GRAND_RH_on U) :
    GALOIS_DEDEKIND_RH :=
  fun K _ _ _ => all_fields_of_values (values_of_euler h) cx K

#print axioms euler_iff_values
#print axioms continuations_of_values
#print axioms all_fields_of_values
#print axioms galois_of_euler

/-- Compose two finite sets of deleted Euler factors without merging
different places of the same norm. -/
theorem compose_omissions {f g v : ℂ → ℂ}
    (fg : WX01.OmitsFactors f g) (gv : WX01.OmitsFactors g v) :
    WX01.OmitsFactors f v := by
  obtain ⟨S, q, a, hs, left⟩ := fg
  obtain ⟨T, r, b, ht, right⟩ := gv
  let e (i : ℕ) := 2 * i
  let o (i : ℕ) := 2 * i + 1
  let N (k : ℕ) := if k % 2 = 0 then q (k / 2) else r (k / 2)
  let A (k : ℕ) := if k % 2 = 0 then a (k / 2) else b (k / 2)
  have he (i : ℕ) : N (e i) = q i ∧ A (e i) = a i := by
    have eq : e i % 2 = 0 := by unfold e; omega
    have div : e i / 2 = i := by unfold e; omega
    simp [N, A, eq, div]
  have ho (i : ℕ) : N (o i) = r i ∧ A (o i) = b i := by
    have eq : o i % 2 ≠ 0 := by unfold o; omega
    have div : o i / 2 = i := by unfold o; omega
    simp [N, A, eq, div]
  have dis : Disjoint (T.image o) (S.image e) := by
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hk
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hk'
    unfold o at hi
    unfold e at hj
    omega
  refine ⟨T.image o ∪ S.image e, N, A, ?_, ?_⟩
  · intro k hk
    rcases Finset.mem_union.mp hk with h | h
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      rw [(ho i).1, (ho i).2]
      exact ht i hi
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      rw [(he i).1, (he i).2]
      exact hs i hi
  · intro s h
    have io : Set.InjOn o ↑T := by
      intro i _ j _ eq
      unfold o at eq
      omega
    have ie : Set.InjOn e ↑S := by
      intro i _ j _ eq
      unfold e at eq
      omega
    rw [left s h, right s h, mul_assoc, Finset.prod_union dis,
      Finset.prod_image io, Finset.prod_image ie]
    have hn (i : ℕ) := (ho i).1
    have ha (i : ℕ) := (ho i).2
    have hn' (i : ℕ) := (he i).1
    have ha' (i : ℕ) := (he i).2
    simp only [hn, ha, hn', ha']

/-- The selected finite-order function may delete extra Euler factors.
A general label with a character presentation would force the same for
the finite label, contradicting membership in its remainder. -/
theorem finite_of_hecke_omissions {H J : StripLFamily}
    (general : O04.GL1Model (R03.remainder H) U)
    (link : ∀ L : (R03.remainder J).Object, ∃ m : H.Object,
      WX01.OmitsFactors ((R03.remainder J).value L) (H.value m)) :
    FiniteMatch (R03.remainder J) U := by
  refine Or.inl ((R03.remainder_model_iff J U).mpr ?_)
  intro L hL
  obtain ⟨m, hm⟩ := link ⟨L, hL⟩
  have residual : ¬ R03.Presented (H.value m) := by
    rintro ⟨n, twists, p⟩
    exact hL ⟨n, twists, compose_omissions hm p⟩
  obtain ⟨K, π, p⟩ := (R03.remainder_model_iff H U).mp general m residual
  exact ⟨K, π, compose_omissions hm p⟩

#print axioms compose_omissions
#print axioms finite_of_hecke_omissions

theorem realization_of_shared_hecke {F : RHFamilyData}
    (fields : FieldValues U) (grand : GrandRows F.grand U)
    (hecke : DegreeOneRows (R03.remainder F.hecke) U)
    (link : ∀ L : (R03.remainder F.finiteHecke).Object, ∃ m : F.hecke.Object,
      WX01.OmitsFactors ((R03.remainder F.finiteHecke).value L) (F.hecke.value m)) :
    Realization F U :=
  ⟨fields_of_values fields, grand_of_rows grand, gl1_of_rows hecke,
    finite_of_hecke_omissions (H := F.hecke) (J := F.finiteHecke) (gl1_of_rows hecke) link⟩

#print axioms realization_of_shared_hecke

end Secondgen.Admission.OddURH.GrandDirect

end
