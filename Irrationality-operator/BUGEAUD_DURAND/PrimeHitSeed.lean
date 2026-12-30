import BUGEAUD_DURAND.SeedPrelean
import BUGEAUD_DURAND.PrimeHitSandwich
import BUGEAUD_DURAND.CoverPrelean
import Mathlib.Data.Finset.Sigma

/-! Prime-only transport of the verified HitSeedPrelean seed alphabet.
Only primeHitPairs and primeHitMultiplicity replace the full hit law.
Every choice is a literal reduced numerator/denominator and child word.
This stage is source-only prelean, not a closure attempt. -/

namespace BugeaudDurand.PrimeHitSeed

open scoped BigOperators ENNReal
open Set MeasureTheory BugeaudDurand.Prefix BugeaudDurand.Seed
open BugeaudDurand.PrimeHitSandwich

noncomputable section

/-- All hit pairs for all extending fine words, keeping multiplicities. -/
def childHits {h m : ℕ} (hh : h ≤ m) (Q c : ℕ) (w : Word h) :
    Finset (Σ _ : Word m, ℕ × ℕ) := by
  classical
  exact (extensions hh w).sigma (primeHitPairs Q c)

theorem BD_childHits_card {h m : ℕ} (hh : h ≤ m) (Q c : ℕ) (w : Word h) :
    (childHits hh Q c w).card = prefixMass hh (primeHitMultiplicity Q c) w := by
  classical
  simp [childHits, Finset.card_sigma, prefixMass, primeHitMultiplicity]

noncomputable def hitEquiv {h m : ℕ} (hh : h ≤ m) (Q c : ℕ) (w : Word h) :
    ↥(childHits hh Q c w) ≃ Fin (childHits hh Q c w).card :=
  (Fintype.equivFin _).trans (finCongr (Fintype.card_coe _))

/-- The arithmetic scheduling input. Positivity is an occupancy obligation,
not imported as an axiom. Growth/scale and collision inputs will refine it. -/
structure HitSchedule where
  depth : ℕ → ℕ
  shell : ℕ → ℕ
  c : ℕ
  depth_zero : depth 0 = 0
  depth_strict : StrictMono depth
  occupancy : ∀ j (w : Word (depth j)),
    0 < prefixMass (depth_strict.monotone (Nat.le_succ j))
      (primeHitMultiplicity (shell j) c) w

variable (S : HitSchedule)

def stepLE (j : ℕ) : S.depth j ≤ S.depth (j+1) :=
  S.depth_strict.monotone (Nat.le_succ j)

def hits (j : ℕ) (w : Word (S.depth j)) :
    Finset (Σ _ : Word (S.depth (j+1)), ℕ × ℕ) :=
  childHits (stepLE S j) (S.shell j) S.c w

def chosenHit (j : ℕ) (w : Word (S.depth j)) (i : Fin (hits S j w).card) :
    ↥(hits S j w) :=
  (hitEquiv (stepLE S j) (S.shell j) S.c w).symm i

def hitPlan : Plan S.depth where
  mono := S.depth_strict.monotone
  root := fun _ => false
  choices := fun j w => (hits S j w).card
  positive := by
    intro j w
    unfold hits
    rw [BD_childHits_card]
    exact S.occupancy j w
  select := fun j w i => (chosenHit S j w i).1.1
  extendsParent := by
    intro j w i
    have hi := (chosenHit S j w i).2
    have he := (Finset.mem_sigma.mp hi).1
    exact (BD_mem_extensions (stepLE S j) w _).mp he

/-- Selected child carries an actual hit pair, never merely a chosen point. -/
theorem BD_selected_hit (j : ℕ) (w : Word (S.depth j))
    (i : Fin ((hitPlan S).choices j w)) :
    ∃ qp ∈ primeHitPairs (S.shell j) S.c ((hitPlan S).select j w i), True := by
  let a := chosenHit S j w i
  exact ⟨a.1.2, (Finset.mem_sigma.mp a.2).2, trivial⟩

/-- The root contains no digits, hence every finite prescribed path is root
compatible. -/
theorem BD_root_compatible {k : ℕ} (w : Word (S.depth k)) :
    restrictWord ((hitPlan S).mono (Nat.zero_le k)) w = (hitPlan S).root := by
  funext i
  have h := i.isLt
  have h0 := S.depth_zero
  omega

theorem BD_depth_ge (j : ℕ) : j ≤ S.depth j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    exact Nat.succ_le_of_lt (ih.trans_lt (S.depth_strict (Nat.lt_succ_self j)))

/-- The nth digit is read from the stage n+1 word (whose length exceeds n). -/
def digits (u : SeedSpace (hitPlan S)) (n : ℕ) : Fin 3 :=
  if path (hitPlan S) u (n+1)
      ⟨n, Nat.lt_of_succ_le (BD_depth_ge S (n+1))⟩ then 2 else 0

def realValue (u : SeedSpace (hitPlan S)) : ℝ := Real.ofDigits (digits S u)

/-- Every compatible finite word agrees with the infinite seed digits. -/
theorem BD_digit_agrees (u : SeedSpace (hitPlan S)) (j : ℕ)
    (i : Fin (S.depth j)) :
    digits S u i.val = if path (hitPlan S) u j i then 2 else 0 := by
  unfold digits
  let i' : Fin (S.depth (i.val+1)) :=
    ⟨i.val, Nat.lt_of_succ_le (BD_depth_ge S (i.val+1))⟩
  have ha :
      path (hitPlan S) u (i.val+1) i' = path (hitPlan S) u j i := by
    rcases le_total (i.val+1) j with h | h
    · have hp := congrFun (BD_path_restrict (hitPlan S) u h) i'
      change path (hitPlan S) u j (Fin.castLE ((hitPlan S).mono h) i') =
        path (hitPlan S) u (i.val+1) i' at hp
      have he : Fin.castLE ((hitPlan S).mono h) i' = i := Fin.ext rfl
      rw [he] at hp
      exact hp.symm
    · have hp := congrFun (BD_path_restrict (hitPlan S) u h) i
      change path (hitPlan S) u (i.val+1) (Fin.castLE ((hitPlan S).mono h) i) =
        path (hitPlan S) u j i at hp
      have he : Fin.castLE ((hitPlan S).mono h) i = i' := Fin.ext rfl
      rwa [he] at hp
  change (if path (hitPlan S) u (i.val+1) i' then (2 : Fin 3) else 0) = _
  rw [ha]

theorem BD_digits_allowed (u : SeedSpace (hitPlan S)) (n : ℕ) : digits S u n ≠ 1 := by
  unfold digits
  split <;> decide

theorem BD_real_mem_cantor (u : SeedSpace (hitPlan S)) : realValue S u ∈ cantorSet := by
  rw [cantorSet_eq_zero_two_ofDigits]
  exact ⟨digits S u, BD_digits_allowed S u, rfl⟩

theorem BD_wordOfDigits_path (u : SeedSpace (hitPlan S)) (j : ℕ) :
    BugeaudDurand.Cover.wordOfDigits (digits S u) (S.depth j) = path (hitPlan S) u j := by
  funext i
  unfold BugeaudDurand.Cover.wordOfDigits
  rw [BD_digit_agrees S u j i]
  cases path (hitPlan S) u j i <;> decide

/-- The measurable event for an actual stage is a finite seed rectangle. -/
theorem BD_measurable_path_event (j : ℕ) (w : Word (S.depth j)) :
    MeasurableSet {u : SeedSpace (hitPlan S) | path (hitPlan S) u j = w} := by
  rw [BD_path_event_rectangle (hitPlan S) w (BD_root_compatible S w)]
  exact MeasurableSet.pi (seedCoordinates (hitPlan S) w).countable_toSet
    (fun i _ => (Set.toFinite _).measurableSet)

theorem BD_measurable_path (j : ℕ) :
    Measurable (fun u : SeedSpace (hitPlan S) => path (hitPlan S) u j) := by
  intro A hA
  have he : (fun u : SeedSpace (hitPlan S) => path (hitPlan S) u j) ⁻¹' A =
      ⋃ a : A, {u | path (hitPlan S) u j = a.val} := by
    ext u
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_setOf, Subtype.exists]
    exact ⟨fun h => ⟨_,h,rfl⟩, fun ⟨a,ha,he⟩ => he.symm ▸ ha⟩
  rw [he]
  exact MeasurableSet.iUnion (fun a => BD_measurable_path_event S j a.val)

theorem BD_measurable_digits :
    Measurable (digits S : SeedSpace (hitPlan S) → ℕ → Fin 3) := by
  apply measurable_pi_lambda
  intro n
  exact (measurable_of_countable
    (fun w : Word (S.depth (n+1)) =>
      if w ⟨n,Nat.lt_of_succ_le (BD_depth_ge S (n+1))⟩ then (2 : Fin 3) else 0)).comp
    (BD_measurable_path S (n+1))

theorem BD_measurable_realValue : Measurable (realValue S) :=
  Real.continuous_ofDigits.measurable.comp (BD_measurable_digits S)

/-- The actual real measure is obtained from the existing product probability. -/
def realLaw : Measure ℝ := (seedMeasure (hitPlan S)).map (realValue S)

instance realLaw_isProbability : IsProbabilityMeasure (realLaw S) := by
  constructor
  rw [realLaw, Measure.map_apply (BD_measurable_realValue S) MeasurableSet.univ]
  simp

/-- Cardinality of a prescribed child's seed fiber: the next exact bridge
connects this to the multiplicity flow. -/
noncomputable def selectedFiberEquiv (j : ℕ) (w : Word (S.depth j))
    (v : Word (S.depth (j+1))) (hv : v ∈ extensions (stepLE S j) w) :
    {i : Fin ((hitPlan S).choices j w) // (hitPlan S).select j w i = v} ≃
      ↥(primeHitPairs (S.shell j) S.c v) where
  toFun := fun i =>
    ⟨(chosenHit S j w i.val).1.2, by
      have h := (Finset.mem_sigma.mp (chosenHit S j w i.val).2).2
      have he : (chosenHit S j w i.val).1.1 = v := i.property
      rw [he] at h
      exact h⟩
  invFun := fun qp =>
    ⟨hitEquiv (stepLE S j) (S.shell j) S.c w
        ⟨⟨v, qp.val⟩, Finset.mem_sigma.mpr ⟨hv,qp.property⟩⟩, by
      change ((hitEquiv (stepLE S j) (S.shell j) S.c w).symm
        (hitEquiv (stepLE S j) (S.shell j) S.c w
          ⟨⟨v,qp.val⟩,Finset.mem_sigma.mpr ⟨hv,qp.property⟩⟩)).val.1 = v
      rw [Equiv.symm_apply_apply]⟩
  left_inv := by
    intro i
    apply Subtype.ext
    have he : (chosenHit S j w i.val).1.1 = v := i.property
    have hhit := (Finset.mem_sigma.mp (chosenHit S j w i.val).2).2
    rw [he] at hhit
    have hm : (⟨v, (chosenHit S j w i.val).1.2⟩ : Σ _ : Word (S.depth (j+1)), ℕ × ℕ) ∈
        hits S j w := Finset.mem_sigma.mpr ⟨hv,hhit⟩
    change hitEquiv (stepLE S j) (S.shell j) S.c w
      ⟨⟨v, (chosenHit S j w i.val).1.2⟩, hm⟩ = i.val
    have hh : (⟨⟨v, (chosenHit S j w i.val).1.2⟩, hm⟩ :
        ↥(hits S j w)) = chosenHit S j w i.val := by
      apply Subtype.ext
      exact Sigma.ext he.symm (HEq.rfl)
    exact (congrArg (hitEquiv (stepLE S j) (S.shell j) S.c w) hh).trans
      (Equiv.apply_symm_apply _ _)
  right_inv := by
    intro qp
    apply Subtype.ext
    change ((hitEquiv (stepLE S j) (S.shell j) S.c w).symm
      (hitEquiv (stepLE S j) (S.shell j) S.c w ⟨⟨v,qp.val⟩,_⟩)).val.2 = qp.val
    rw [Equiv.symm_apply_apply]

theorem BD_selected_fiber_card (j : ℕ) (w : Word (S.depth j))
    (v : Word (S.depth (j+1))) (hv : v ∈ extensions (stepLE S j) w) :
    Fintype.card {i : Fin ((hitPlan S).choices j w) //
      (hitPlan S).select j w i = v} = primeHitMultiplicity (S.shell j) S.c v := by
  classical
  simpa [primeHitMultiplicity] using Fintype.card_congr (selectedFiberEquiv S j w v hv)

#print axioms BD_childHits_card
#print axioms BD_selected_hit
#print axioms BD_digit_agrees
#print axioms BD_measurable_realValue
#print axioms BD_selected_fiber_card

end
end BugeaudDurand.PrimeHitSeed
