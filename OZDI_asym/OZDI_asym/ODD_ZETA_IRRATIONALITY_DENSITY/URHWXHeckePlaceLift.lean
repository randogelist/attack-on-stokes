import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckePlaceSamples
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeEulerCases

/-!
# WX-01. From two local traces to an Euler lift

The auxiliary and Grand standards may have their own fields, parameters
and exceptional places. Their logarithmic coefficients add in products.
The source and target need only agree on two traces at each good prime.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX01

open Filter LanglandsAssembly TheEndOfRH WX02

/-- The second trace uses twice the logarithmic coefficient. -/
structure LocalTraces (B : EulerBranch) where
  one : ℕ → ℂ
  two : ℕ → ℂ
  prime : ∀ p : ℕ, p.Prime → B.coeff p = one p
  square : ∀ p : ℕ, p.Prime → 2 * B.coeff (p ^ 2) = two p
  vanish : ∀ n, ¬IsPrimePow n → B.coeff n = 0
  bound : ℝ
  nonneg : 0 ≤ bound
  estimate : ∀ n : ℕ, n ≠ 0 → ‖B.coeff n‖ ≤ bound

namespace LocalTraces

variable {B C : EulerBranch} {K : Type} [Field K] [NumberField K]

def unit : LocalTraces EulerBranch.unit where
  one := 0
  two := 0
  prime := fun _ _ => rfl
  square := fun _ _ => mul_zero _
  vanish := fun _ _ => rfl
  bound := 0
  nonneg := le_rfl
  estimate := fun _ _ => norm_zero.le

def linear (h : LinearEuler B.coeff) : LocalTraces B where
  one := B.coeff
  two := fun p => B.coeff p ^ 2
  prime := fun _ _ => rfl
  square := by
    intro p hp
    rw [h.powers p hp 2 (by decide)]
    norm_num <;> ring
  vanish := h.support
  bound := 1
  nonneg := zero_le_one
  estimate := h.bounded

def ofPlaces {a : Place K → ℂ} (ha : ∀ v, ‖a v‖ ≤ 1)
    (h : ∀ n, B.coeff n = PlaceLog.coeff a n) : LocalTraces B where
  one := PlaceLog.traceOne a
  two := PlaceLog.traceTwo a
  prime := fun p hp => (h p).trans (PlaceLog.coeff_prime a hp)
  square := fun p hp => by rw [h, PlaceLog.coeff_square a hp]
  vanish := fun n hn => (h n).trans (PlaceLog.coeff_vanish a hn)
  bound := Module.finrank ℚ K
  nonneg := Nat.cast_nonneg _
  estimate := fun n _ => by rw [h]; exact PlaceLog.coeff_le ha n

def standard (S : PlaceStandard K) : LocalTraces S.branch :=
  ofPlaces (PlaceLog.retain_le S.bounded) (fun _ => rfl)

/-- An existing branch can be tested independently. Its value at index zero
must be normalized separately because the L-series ignores this entry. -/
def ofSamples {Q : Finset (Place K)} {a : Place K → ℂ} (h0 : B.coeff 0 = 0)
    (ha : ∀ v ∉ Q, ‖a v‖ ≤ 1) (hs : PlaceLog.Samples Q a B.value) : LocalTraces B := by
  refine ofPlaces (PlaceLog.retain_le ha) fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · exact h0.trans (PlaceLog.coeff_vanish _ not_isPrimePow_zero).symm
  · exact PlaceLog.Samples.coeff_eq (B := B) hs ha hn

def mul (t : LocalTraces B) (u : LocalTraces C) : LocalTraces (B.mul C) where
  one := t.one + u.one
  two := t.two + u.two
  prime := fun p hp => congrArg₂ (· + ·) (t.prime p hp) (u.prime p hp)
  square := by
    intro p hp
    change 2 * (B.coeff (p ^ 2) + C.coeff (p ^ 2)) = t.two p + u.two p
    rw [mul_add, t.square p hp, u.square p hp]
  vanish := fun n hn => by
    change B.coeff n + C.coeff n = 0
    rw [t.vanish n hn, u.vanish n hn, add_zero]
  bound := t.bound + u.bound
  nonneg := add_nonneg t.nonneg u.nonneg
  estimate := fun n hn => (norm_add_le _ _).trans (add_le_add (t.estimate n hn) (u.estimate n hn))

def prod {k : ℕ} {T : Fin k → EulerBranch} (t : ∀ i, LocalTraces (T i)) :
    LocalTraces (EulerBranch.prod T) where
  one := fun p => ∑ i, (t i).one p
  two := fun p => ∑ i, (t i).two p
  prime := by
    intro p hp
    change (∑ i, (T i).coeff) p = _
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (t i).prime p hp
  square := by
    intro p hp
    change 2 * (∑ i, (T i).coeff) (p ^ 2) = _
    rw [Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (t i).square p hp
  vanish := by
    intro n hn
    change (∑ i, (T i).coeff) n = 0
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => (t i).vanish n hn
  bound := ∑ i, (t i).bound
  nonneg := Finset.sum_nonneg fun i _ => (t i).nonneg
  estimate := by
    intro n hn
    change ‖(∑ i, (T i).coeff) n‖ ≤ _
    rw [Finset.sum_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (t i).estimate n hn)

/-- No comparison at a higher power is an input. -/
theorem match_three (t : LocalTraces B) (u : LocalTraces C) (E : Finset ℕ)
    (he : ∀ p : ℕ, p.Prime → p ∉ E → t.one p = u.one p ∧ t.two p = u.two p) :
    PrimeMatch B.coeff C.coeff 3 := by
  apply PrimeMatch.of_primes_squares E
  · intro n hn
    by_contra h
    exact hn ((t.vanish n h).trans (u.vanish n h).symm)
  · intro p hp hout
    obtain ⟨h₁, h₂⟩ := he p hp hout
    constructor
    · rw [t.prime p hp, u.prime p hp, h₁]
    · apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
      rw [t.square p hp, u.square p hp, h₂]
  · refine ⟨t.bound + u.bound, add_nonneg t.nonneg u.nonneg, fun p hp m _ => ?_⟩
    have hn := pow_ne_zero m hp.ne_zero
    exact (norm_sub_le _ _).trans (add_le_add (t.estimate _ hn) (u.estimate _ hn))

end LocalTraces

/-- At each good rational prime compare the two explicit place sums,
including the auxiliary contributions, to the labelled list. -/
structure PlaceTest (F : LanglandsFamily) (f : ℂ → ℂ) (K : Type) [Field K] [NumberField K] where
  source : PlaceStandard K
  omissions : OmitsFactors f source.value
  aux : EulerBranch
  auxTraces : LocalTraces aux
  targets : GrandEulerList F
  traces : ∀ i, LocalTraces (targets.term i)
  bad : Finset ℕ
  good : ∀ p : ℕ, p.Prime → p ∉ bad →
    PlaceLog.traceOne (PlaceLog.retain source.deleted source.param) p + auxTraces.one p =
      ∑ i, (traces i).one p ∧
    PlaceLog.traceTwo (PlaceLog.retain source.deleted source.param) p + auxTraces.two p =
      ∑ i, (traces i).two p

variable {F : LanglandsFamily} {f : ℂ → ℂ} {K : Type} [Field K] [NumberField K]

def PlaceTest.lift (M : PlaceTest F f K) : EulerLift F f 3 where
  source := M.source.branch
  omissions := M.omissions
  aux := M.aux
  targets := M.targets
  matchP := ((LocalTraces.standard M.source).mul M.auxTraces).match_three
    (LocalTraces.prod M.traces) M.bad M.good

theorem PlaceTest.transfer (M : PlaceTest F f K) {s : ℂ} (hs : InCriticalStrip s)
    (hz : f s = 0) (hx : 1/3 < s.re) : ∃ g, F.nontrivialZero g s :=
  M.lift.transfer hs hz (by decide) (by simpa using hx)

#print axioms LocalTraces.standard
#print axioms LocalTraces.ofSamples
#print axioms LocalTraces.match_three
#print axioms PlaceTest.lift
#print axioms PlaceTest.transfer

end Secondgen.Admission.OddURH.WX01

end
