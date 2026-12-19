import PreLean.Spine.Admission.PAHVRBRDifference
import PreLean.Spine.Admission.PAHVRBRRatio
import PreLean.Spine.Admission.PAHVRBRTraceSchedule
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Asymptotics of two readings at a common cutoff

Each fixed prefix has a next coefficient, which may be zero. A nonzero
gradient gives a first nonzero coefficient at a prime power. Its location
determines both the consecutive ratio and the logarithmic growth rate.
-/

namespace Secondgen.Admission

open Filter
open scoped Topology

private theorem brTail_limit_of_error (u : ℕ → ℂ) (p : Poly)
    (h : Tendsto (fun N => u N - (8 / 27 : ℂ) * brExact p N) atTop (𝓝 0)) (M : ℕ) :
    Tendsto (fun N => (u N - (8 / 27 : ℂ) * brPrefix p M N) / ((1 + point M : ℝ) : ℂ) ^ N)
      atTop (𝓝 ((8 / 27 : ℂ) * mangoldtBeta p.vars p M)) := by
  have ha : 1 < 1 + point M := lt_add_of_pos_right _ (by unfold point; positivity)
  have hd : Tendsto (fun N => (u N - (8 / 27 : ℂ) * brExact p N) /
      ((1 + point M : ℝ) : ℂ) ^ N) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_div, norm_pow, Complex.norm_of_nonneg (zero_lt_one.trans ha).le] using
      h.norm.div_atTop (tendsto_pow_atTop_atTop_of_one_lt ha)
  have ht := hd.add ((brExact_tail_limit p M).const_mul (8 / 27 : ℂ))
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards with N
  ring

/-- The first surviving coefficient, the consecutive ratio and its inverse
index, and the positive exponential growth rate for one sequence. -/
structure BRLeadingAsymptotics (p : Poly) (u : ℕ → ℂ) (m : ℕ) : Prop where
  primePower : IsPrimePow (m + 1)
  first : ∀ i, i < m → mangoldtBeta p.vars p i = 0
  nonzero : mangoldtBeta p.vars p m ≠ 0
  leading : Tendsto (fun N => u N / ((1 + point m : ℝ) : ℂ) ^ N)
    atTop (𝓝 ((8 / 27 : ℂ) * mangoldtBeta p.vars p m))
  eventuallyNe : ∀ᶠ N in atTop, u N ≠ 0
  ratio : Tendsto (fun N => u (N + 1) / u N) atTop (𝓝 ((1 + point m : ℝ) : ℂ))
  recovered : Tendsto (fun N => Real.sqrt ((‖u (N + 1) / u N‖ - 1)⁻¹))
    atTop (𝓝 ((m + 1 : ℕ) : ℝ))
  growth : Tendsto (fun N => Real.log (1 + ‖u N‖) / (N : ℝ))
    atTop (𝓝 (Real.log (1 + point m)))
  positive : 0 < Real.log (1 + point m)

private theorem brLeading_of_error (p : Poly) (u : ℕ → ℂ)
    (hg : ∃ i ∈ p.vars, gradient p i ≠ 0)
    (h : Tendsto (fun N => u N - (8 / 27 : ℂ) * brExact p N) atTop (𝓝 0)) :
    ∃ m, BRLeadingAsymptotics p u m := by
  obtain ⟨m, hm, hmin, hne, _⟩ := exists_ahvr_leading_prime_power p.vars p hg
  have hz (N : ℕ) : brPrefix p m N = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [hmin i (Finset.mem_range.mp hi), zero_mul]
  have ht := brTail_limit_of_error u p h m
  simp only [hz, mul_zero, sub_zero] at ht
  obtain ⟨hev, hr, hq, hl⟩ :=
    brRatio_and_rate (u := u) (m := m) (mul_ne_zero (by norm_num : (8 / 27 : ℂ) ≠ 0) hne) ht
  exact ⟨m, hm, hmin, hne, ht, hev, hr, hq, hl,
    Real.log_pos (lt_add_of_pos_right _ (by unfold point; positivity))⟩

section
variable (p : Poly) (k l : ℕ → ℕ) (hk : ∀ᶠ N in atTop, N ≤ k N) (hl : ∀ᶠ N in atTop, k N < l N)

include hk hl

/-- Subtracting the first M terms reveals precisely the coefficient at M. -/
theorem brAdjusted_tail_limit (M : ℕ) :
    Tendsto (fun N => (brAdjusted p k l N - (8 / 27 : ℂ) * brPrefix p M N) /
      ((1 + point M : ℝ) : ℂ) ^ N) atTop (𝓝 ((8 / 27 : ℂ) * mangoldtBeta p.vars p M)) :=
  brTail_limit_of_error _ p (brAdjusted_error p k l hk hl) M

theorem brAdjusted_remainder_isBigO (M : ℕ) :
    (fun N => brAdjusted p k l N - (8 / 27 : ℂ) * brPrefix p M N) =O[atTop]
      (fun N => ((1 + point M : ℝ) : ℂ) ^ N) := by
  have hpos : 0 < 1 + point M := add_pos_of_pos_of_nonneg zero_lt_one (point_mem M).1
  refine Asymptotics.isBigO_of_div_tendsto_nhds ?_ _ (brAdjusted_tail_limit p k l hk hl M)
  exact Eventually.of_forall fun N hz => (pow_ne_zero N (Complex.ofReal_ne_zero.mpr hpos.ne') hz).elim

theorem brAdjusted_asymptotics (hg : ∃ i ∈ p.vars, gradient p i ≠ 0) :
    ∃ m, BRLeadingAsymptotics p (brAdjusted p k l) m :=
  brLeading_of_error p _ hg (brAdjusted_error p k l hk hl)

/-- For a relation the raw divided difference already has the desired expansion. -/
theorem brDifference_relation_error (hp : Relation p) :
    Tendsto (fun N => brDifference p k l N - (8 / 27 : ℂ) * brExact p N) atTop (𝓝 0) := by
  simpa only [(relation_iff_eval_eq_zero p).mp hp, mul_zero, zero_mul, add_zero] using
    brDifference_error p k l hk hl

theorem brDifference_tail_limit (hp : Relation p) (M : ℕ) :
    Tendsto (fun N => (brDifference p k l N - (8 / 27 : ℂ) * brPrefix p M N) /
      ((1 + point M : ℝ) : ℂ) ^ N) atTop (𝓝 ((8 / 27 : ℂ) * mangoldtBeta p.vars p M)) :=
  brTail_limit_of_error _ p (brDifference_relation_error p k l hk hl hp) M

theorem brDifference_asymptotics (hp : Relation p) (hg : ∃ i ∈ p.vars, gradient p i ≠ 0) :
    ∃ m, BRLeadingAsymptotics p (brDifference p k l) m :=
  brLeading_of_error p _ hg (brDifference_relation_error p k l hk hl hp)

end

/-- In particular, consecutive choices on a Ball–Rivoal schedule work.
Both readings within the difference still use the same stage N. -/
theorem BRTraceSchedule.adjusted_asymptotics {k : ℕ → ℕ} (s : BRTraceSchedule k)
    (p : Poly) (hg : ∃ i ∈ p.vars, gradient p i ≠ 0) :
    ∃ m, BRLeadingAsymptotics p (brAdjusted p k (fun N => k (N + 1))) m :=
  brAdjusted_asymptotics p k _ (Eventually.of_forall fun N => s.strictMono.id_le N)
    (Eventually.of_forall fun N => s.strictMono (Nat.lt_succ_self N)) hg

end Secondgen.Admission
