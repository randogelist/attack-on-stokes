import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeNewtonPlaces
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckePlaceLift

/-!
# WX-01. Degree bounds on the good primes

The degree requirement only applies eventually. The separate estimate
in PrimeMatch still controls the exceptional primes. Degrees add under
products of standards, since the logarithmic coefficient sequences add.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX01

open Filter Newton WX02

def DegreeBound (a : ℕ → ℂ) (d : ℕ) : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime → Degree (traceSeq a p) d

namespace DegreeBound

variable {a b : ℕ → ℂ} {d e : ℕ} {K : Type} [Field K] [NumberField K]

theorem mono (h : DegreeBound a d) (hle : d ≤ e) : DegreeBound a e :=
  Filter.Eventually.mono h fun _ hp hprime => (hp hprime).mono hle

theorem unit : DegreeBound EulerBranch.unit.coeff 0 := by
  refine Eventually.of_forall fun p _ => ?_
  have he : traceSeq EulerBranch.unit.coeff p = 0 := by
    funext m
    exact mul_zero (m : ℂ)
  rw [he]
  exact Degree.zero

theorem add (h : DegreeBound a d) (k : DegreeBound b e) :
    DegreeBound (a + b) (d + e) := by
  filter_upwards [h, k] with p ha hb
  intro hp
  have he : traceSeq (a + b) p = traceSeq a p + traceSeq b p := by
    funext m
    exact mul_add (m : ℂ) (a (p ^ m)) (b (p ^ m))
  rw [he]
  exact (ha hp).add (hb hp)

theorem sum {ι : Type} [Fintype ι] {c : ι → ℕ → ℂ} {r : ι → ℕ}
    (h : ∀ i, DegreeBound (c i) (r i)) : DegreeBound (∑ i, c i) (∑ i, r i) := by
  have hh : ∀ᶠ p : ℕ in atTop, ∀ i, p.Prime → Degree (traceSeq (c i) p) (r i) :=
    eventually_all.mpr h
  filter_upwards [hh] with p hp
  intro hprime
  have he : traceSeq (∑ i, c i) p = ∑ i, traceSeq (c i) p := by
    funext m
    rw [Finset.sum_apply]
    change (m : ℂ) * (∑ i, c i) (p ^ m) = ∑ i, (m : ℂ) * c i (p ^ m)
    rw [Finset.sum_apply, Finset.mul_sum]
  rw [he]
  exact Degree.sum Finset.univ (fun i => traceSeq (c i) p) r fun i _ => hp i hprime

theorem places (a : Place K → ℂ) :
    DegreeBound (PlaceLog.coeff a) (Module.finrank ℚ K) :=
  Eventually.of_forall fun p hp => PlaceLog.trace_degree a ⟨p, hp⟩

theorem standard (S : PlaceStandard K) : DegreeBound S.branch.coeff (Module.finrank ℚ K) :=
  places (PlaceLog.retain S.deleted S.param)

/-- A different normalization at the unused index zero is harmless here. -/
theorem of_samples {B : EulerBranch} {Q : Finset (Place K)} {a : Place K → ℂ}
    (ha : ∀ v ∉ Q, ‖a v‖ ≤ 1) (hs : PlaceLog.Samples Q a B.value) :
    DegreeBound B.coeff (Module.finrank ℚ K) := by
  refine Eventually.of_forall fun p hp => ?_
  have he : traceSeq B.coeff p = traceSeq (PlaceLog.coeff (PlaceLog.retain Q a)) p := by
    funext m
    exact congrArg ((m : ℂ) * ·)
      (PlaceLog.Samples.coeff_eq (B := B) hs ha (pow_ne_zero m hp.ne_zero))
  rw [he]
  exact PlaceLog.trace_degree _ ⟨p, hp⟩

theorem linear (h : LinearEuler a) : DegreeBound a 1 := by
  refine Eventually.of_forall fun p hp => ?_
  have he : traceSeq a p = ray 1 (a p) := by
    funext m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [traceSeq]
    rw [traceSeq, h.powers p hp m hm, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne'),
      ray, if_pos ⟨one_dvd _, hm⟩, Nat.cast_one, one_mul, Nat.div_one]
  rw [he]
  exact ray_degree (by decide) _

/-- A list of local parameters, padded by zeros if needed. No choice
of a consistent ordering across primes is required. -/
theorem of_parameters (h : ∀ᶠ p : ℕ in atTop, p.Prime → ∃ z : Fin d → ℂ,
    ∀ m : ℕ, 0 < m → traceSeq a p m = ∑ i, z i ^ m) : DegreeBound a d := by
  filter_upwards [h] with p hp
  intro hprime
  obtain ⟨z, hz⟩ := hp hprime
  have he : traceSeq a p = ∑ i, ray 1 (z i) := by
    funext m
    rw [Finset.sum_apply]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [traceSeq]
    rw [hz m hm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ray, if_pos ⟨one_dvd _, hm⟩, Nat.cast_one, one_mul, Nat.div_one]
  rw [he]
  have hd := Degree.sum Finset.univ (fun i => ray 1 (z i)) (fun _ => 1)
    (fun _ _ => ray_degree (by decide) _)
  simpa using hd

/-- At each sufficiently large prime the same initial comparison now
identifies the whole sequence. The prime threshold is independent of m. -/
theorem all_powers (h : DegreeBound a d) (k : DegreeBound b e)
    (he : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ m : ℕ, 0 < m → m ≤ max d e →
      traceSeq a p m = traceSeq b p m) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ m : ℕ, 0 < m → a (p ^ m) = b (p ^ m) := by
  filter_upwards [h, k, he] with p ha hb hh
  intro hp m hm
  have ht := (ha hp).eq_of_initial (hb hp) (hh hp)
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm.ne' : (m : ℂ) ≠ 0)
    (congrFun ht m)

end DegreeBound

/-- The higher-power estimate is preserved by increasing the cutoff.
Only the low-power clause is strengthened by Newton's identities. -/
theorem PrimeMatch.extend {a b : ℕ → ℂ} {d e n k : ℕ} (h : PrimeMatch a b n)
    (ha : DegreeBound a d) (hb : DegreeBound b e) (hc : max d e < n) (hk : n ≤ k) :
    PrimeMatch a b k := by
  obtain ⟨C, hC, hi⟩ := h.high
  refine ⟨h.support, ?_, C, hC, fun p hp m hm => hi p hp m (hk.trans hm)⟩
  have hl := ha.all_powers hb (h.low.mono fun p hh hp m hm hle =>
    congrArg ((m : ℂ) * ·) (hh hp m hm (hle.trans_lt hc)))
  exact hl.mono fun _ hh hp m hm _ => hh hp m hm

#print axioms DegreeBound.standard
#print axioms DegreeBound.of_samples
#print axioms DegreeBound.linear
#print axioms DegreeBound.of_parameters
#print axioms DegreeBound.all_powers
#print axioms PrimeMatch.extend

end Secondgen.Admission.OddURH.WX01

end
