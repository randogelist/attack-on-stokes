import BUGEAUD_DURAND.PrimeHitSeed
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.FieldSimp

/-! Source-only support receiver. Selected coprime hits at disjoint shells
give infinitely many witnesses in the literal remote approximation predicate.
No dimension, arithmetic collision, or CI claim. -/
namespace BugeaudDurand.PrimeRealSupport

open Set BugeaudDurand.Prefix BugeaudDurand.Seed BugeaudDurand.PrimeHitSeed
open BugeaudDurand.Cover BugeaudDurand.PrimeHitSandwich

noncomputable section

variable (S : HitSchedule)

theorem BD_real_mem_selected_cylinder (u : SeedSpace (hitPlan S)) (j : ℕ) :
    realValue S u ∈ cylinderInterval (path (hitPlan S) u j) := by
  unfold realValue
  rw [Real.ofDigits_eq_sum_add_ofDigits (digits S u) (S.depth j),
    BD_digit_prefix_sum (digits S u) (BD_digits_allowed S u) (S.depth j),
    BD_wordOfDigits_path S u j]
  have hr := BD_cylinderRadius_pos (S.depth j)
  have h0 := Real.ofDigits_nonneg (fun i : ℕ => digits S u (i+S.depth j))
  have h1 := Real.ofDigits_le_one (fun i : ℕ => digits S u (i+S.depth j))
  change cylinderAnchor (path (hitPlan S) u j) ≤
      cylinderAnchor (path (hitPlan S) u j) +
        cylinderRadius (S.depth j) * Real.ofDigits (fun i => digits S u (i+S.depth j)) ∧ _
  constructor
  · linarith [mul_nonneg hr.le h0]
  · change cylinderAnchor (path (hitPlan S) u j) +
        cylinderRadius (S.depth j) * Real.ofDigits (fun i => digits S u (i+S.depth j)) ≤
      cylinderAnchor (path (hitPlan S) u j) + cylinderRadius (S.depth j)
    linarith [mul_le_mul_of_nonneg_left h1 hr.le]

/-- Retain the actual sampled numerator/denominator after selecting a child. -/
def selectedPair (u : SeedSpace (hitPlan S)) (j : ℕ) : ℕ × ℕ :=
  (chosenHit S j (path (hitPlan S) u j)
    (u ⟨j,path (hitPlan S) u j⟩)).1.2

theorem BD_selectedPair_mem (u : SeedSpace (hitPlan S)) (j : ℕ) :
    selectedPair S u j ∈ primeHitPairs (S.shell j) S.c (path (hitPlan S) u (j+1)) := by
  unfold selectedPair
  rw [path_succ]
  exact (Finset.mem_sigma.mp
    (chosenHit S j (path (hitPlan S) u j)
      (u ⟨j,path (hitPlan S) u j⟩)).2).2

theorem BD_selectedPair_prime (u : SeedSpace (hitPlan S)) (j : ℕ) :
    (selectedPair S u j).1.Prime :=
  (Finset.mem_filter.mp (BD_selectedPair_mem S u j)).2

theorem BD_selectedPair_bounds (u : SeedSpace (hitPlan S)) (j : ℕ) :
    S.shell j ≤ (selectedPair S u j).1 ∧
    (selectedPair S u j).1 < 2*S.shell j ∧
    (selectedPair S u j).2 ≤ (selectedPair S u j).1 ∧
    Nat.Coprime (selectedPair S u j).2 (selectedPair S u j).1 ∧
    |((selectedPair S u j).1 : ℤ) *
        (ternaryNumerator (path (hitPlan S) u (j+1)) : ℤ) -
      (3 : ℤ)^(S.depth (j+1))*((selectedPair S u j).2 : ℤ)| ≤
        (S.c : ℤ)*((selectedPair S u j).1 : ℤ) := by
  have h := (Finset.mem_filter.mp (BD_selectedPair_mem S u j)).1
  unfold hitPairs at h
  obtain ⟨hprod,hb⟩ := Finset.mem_filter.mp h
  have hi := Finset.mem_Ico.mp (Finset.mem_product.mp hprod).1
  exact ⟨hi.1,hi.2,hb.1,hb.2.1,hb.2.2⟩

/-- Turn the exact integer residual into the real endpoint-radius budget. -/
theorem BD_selectedPair_approx (u : SeedSpace (hitPlan S)) (j : ℕ)
    (hq0 : 0 < S.shell j) :
    |realValue S u - ((selectedPair S u j).2 : ℝ) / ((selectedPair S u j).1 : ℝ)| ≤
      ((S.c : ℝ)+1)*cylinderRadius (S.depth (j+1)) := by
  let a := path (hitPlan S) u (j+1)
  let q := (selectedPair S u j).1
  let p := (selectedPair S u j).2
  have hb := BD_selectedPair_bounds S u j
  have hq : (0 : ℝ) < q := by
    exact_mod_cast hq0.trans_le hb.1
  have hM : (0 : ℝ) < (3 : ℝ)^(S.depth (j+1)) := by positivity
  have hres :
      |(q : ℝ)*(ternaryNumerator a : ℝ) -
        (3 : ℝ)^(S.depth (j+1))*(p : ℝ)| ≤ (S.c : ℝ)*(q : ℝ) := by
    exact_mod_cast hb.2.2.2.2
  have he := BD_scaled_residual (q : ℝ) (p : ℝ) (ternaryNumerator a : ℝ)
    ((3 : ℝ)^(S.depth (j+1))) hq hM
  rw [he] at hres
  have hnear :
      |cylinderAnchor a - (p : ℝ)/(q : ℝ)| ≤ (S.c : ℝ)*cylinderRadius (S.depth (j+1)) := by
    unfold cylinderAnchor cylinderRadius
    apply (mul_le_mul_iff_of_pos_left (mul_pos hq hM)).mp
    calc
      _ ≤ (S.c : ℝ)*(q : ℝ) := hres
      _ = _ := by field_simp <;> ring
  exact BD_cylinder_hit_forward a (realValue S u) ((p : ℝ)/(q : ℝ))
    (S.c : ℝ) (BD_real_mem_selected_cylinder S u (j+1)) hnear

/-- Actual integer pair, in precisely the p,q order of the remote predicate. -/
def selectedWitness (u : SeedSpace (hitPlan S)) (j : ℕ) : ℤ × ℤ :=
  (((selectedPair S u j).2 : ℤ), ((selectedPair S u j).1 : ℤ))

theorem BD_selectedWitness_good (u : SeedSpace (hitPlan S)) (t : ℝ) (ht : 0 < t)
    (j : ℕ) (hq0 : 0 < S.shell j)
    (hscale : ((S.c : ℝ)+1)*cylinderRadius (S.depth (j+1)) <
      (2*(S.shell j : ℝ))^(-t)) :
    selectedWitness S u j ∈ rationalWitnesses (realValue S u) t := by
  have hb := BD_selectedPair_bounds S u j
  have hqN := hq0.trans_le hb.1
  have hqR : (0 : ℝ) < (selectedPair S u j).1 := by exact_mod_cast hqN
  have hqU : ((selectedPair S u j).1 : ℝ) ≤ 2*(S.shell j : ℝ) := by
    exact_mod_cast hb.2.1.le
  have hpow := Real.rpow_le_rpow_of_nonpos hqR hqU (neg_nonpos.mpr ht.le)
  refine ⟨?_, ?_, ?_⟩
  · change (0 : ℤ) < ((selectedPair S u j).1 : ℤ)
    exact_mod_cast hqN
  · unfold selectedWitness
    rw [Int.gcd_natCast_natCast]
    exact hb.2.2.2.1
  · unfold selectedWitness
    push_cast
    exact ((BD_selectedPair_approx S u j hq0).trans_lt hscale).trans_le hpow

/-- Disjoint growing denominator shells produce distinct rational pairs. -/
theorem BD_selectedWitness_injective (u : SeedSpace (hitPlan S))
    (hgap : ∀ j, 2*S.shell j ≤ S.shell (j+1)) :
    Function.Injective (selectedWitness S u) := by
  have hq : StrictMono (fun j => (selectedPair S u j).1) := by
    apply strictMono_nat_of_lt_succ
    intro j
    exact ((BD_selectedPair_bounds S u j).2.1.trans_le (hgap j)).trans_le
      (BD_selectedPair_bounds S u (j+1)).1
  intro j k he
  apply hq.injective
  have hd := congrArg Prod.snd he
  change ((selectedPair S u j).1 : ℤ) = ((selectedPair S u k).1 : ℤ) at hd
  change (selectedPair S u j).1 = (selectedPair S u k).1
  exact_mod_cast hd

/-- All irrational points produced by the actual hit-seed tree belong to
the literal strict-approximation set. Removing rationals requires a
non-atomic probability argument, not an assumption of irrationality of every path. -/
theorem BD_realValue_mem_approximationSet (u : SeedSpace (hitPlan S)) (t : ℝ)
    (ht : 0 < t) (hirr : Irrational (realValue S u))
    (hQ : ∀ j, 0 < S.shell j)
    (hgap : ∀ j, 2*S.shell j ≤ S.shell (j+1))
    (hscale : ∀ j, ((S.c : ℝ)+1)*cylinderRadius (S.depth (j+1)) <
      (2*(S.shell j : ℝ))^(-t)) :
    realValue S u ∈ approximationSet t := by
  refine ⟨BD_real_mem_cantor S u,hirr,?_⟩
  have hInf : (Set.range (selectedWitness S u)).Infinite :=
    Set.infinite_range_of_injective (BD_selectedWitness_injective S u hgap)
  apply hInf.mono
  rintro z ⟨j,rfl⟩
  exact BD_selectedWitness_good S u t ht j (hQ j) (hscale j)

#print axioms BD_real_mem_selected_cylinder
#print axioms BD_selectedPair_prime
#print axioms BD_selectedPair_approx
#print axioms BD_selectedWitness_good
#print axioms BD_selectedWitness_injective
#print axioms BD_realValue_mem_approximationSet

end
end BugeaudDurand.PrimeRealSupport
