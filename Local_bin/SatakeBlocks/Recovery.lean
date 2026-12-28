import Mathlib

/-!
# Quantitative recovery of each radius from consecutive traces

Standalone check of WA03a. Project definitions are reproduced inside
`Recovery` from randogelist/attack-on-stokes at
04e1c12fb487a74702da34c9b40a2cc33bc39020.
Sources are LanglandsAssembly/PoissonLelongTopLevel.lean and
RamanujansPackage/Spine/{AX01_AHVRPNT_RS_Data, AX02_RS_QuadraticReadout, Contracts}.lean.

The finite-difference method is inspired by @winsid96's
https://github.com/lefttosolve2/open-math-agents/pull/359020.
Here the induction is on distinct competing values. It gives an explicit
constant for every starting index and requires no expanding hypothesis.
-/

set_option autoImplicit false
noncomputable section

namespace Recovery
open Finset

structure SatakeDatum where
  rank : ℕ
  rank_pos : 0 < rank
  q : ℝ
  q_gt_one : 1 < q
  alpha : Fin rank → ℂ
  alpha_ne_zero : ∀ j, alpha j ≠ 0

structure RSData where
  L : ℂ → ℂ
  coeff : ℕ → ℝ
  conductor : ℝ
  conductor_pos : 0 < conductor
  gammaRank : ℕ
  gammaShift : Fin gammaRank → ℂ

structure RSFamily where
  Representation : Type
  datum : Representation → RSData
  Place : Representation → Type
  prime : (π : Representation) → Place π → ℕ
  prime_isPrime : ∀ π v, (prime π v).Prime
  satake : (π : Representation) → Place π → SatakeDatum
  residue_eq : ∀ π v, (satake π v).q = (prime π v : ℝ)

def traceEnergy (S : SatakeDatum) (k : ℕ) : ℝ :=
  ‖∑ j : Fin S.rank, S.alpha j ^ k‖ ^ 2

def SatakeBlockRecovery (F : RSFamily) : Prop :=
  ∀ (π : F.Representation) (v : F.Place π),
    ∃ (d : ℕ) (A : ℝ), 0 < d ∧ 0 < A ∧
      ∀ (k : ℕ) (j : Fin (F.satake π v).rank),
        ∃ r : ℕ, r < d ∧
          ‖(F.satake π v).alpha j‖ ^ (2 * k) ≤
            A * traceEnergy (F.satake π v) (k + r)

/-- Cost of eliminating the frequency b when recovering the frequency a. -/
def factor (a b : ℂ) : ℝ := (1 + ‖b‖) / ‖a - b‖

private lemma choose_neighbor (b : ℂ) (P : ℕ → ℂ) (r : ℕ) :
    ∃ t ≤ r+1, ‖P (r+1) - b * P r‖ ≤ (1 + ‖b‖) * ‖P t‖ := by
  have ht := norm_sub_le (P (r+1)) (b * P r)
  rw [norm_mul] at ht
  rcases le_total ‖P r‖ ‖P (r+1)‖ with h|h
  · refine ⟨r+1, le_rfl, ht.trans ?_⟩
    rw [add_mul, one_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  · refine ⟨r, Nat.le_succ _, ht.trans ?_⟩
    rw [add_mul, one_mul]
    exact add_le_add h le_rfl

/-- Eliminate one competing value at a time. Equal copies have the same weight,
so the remaining copies of the target reinforce each other. -/
theorem weighted_recovery {n : ℕ} (z : Fin n → ℂ) (a : Fin n)
    (s : Finset ℂ) (w : ℂ → ℂ) (ha : z a ∉ s)
    (hw : ∀ i, z i ≠ z a → z i ∉ s → w (z i) = 0) (k : ℕ) :
    ∃ r ≤ s.card, ‖w (z a)‖ * ‖z a‖ ^ k ≤
      (∏ b ∈ s, factor (z a) b) * ‖∑ i, w (z i) * z i ^ (k+r)‖ := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty =>
    let t := univ.filter (fun i => z i = z a)
    have ht : a ∈ t := by simp [t]
    have hc : (1 : ℝ) ≤ t.card := by
      exact_mod_cast (show 1 ≤ t.card from card_pos.mpr ⟨a,ht⟩)
    have hid : (∑ i, w (z i) * z i ^ k) = (t.card : ℂ) * (w (z a) * z a ^ k) := by
      calc
        _ = ∑ i ∈ t, w (z i) * z i ^ k := by
          symm
          apply sum_subset (subset_univ t)
          intro i _ h
          have hne : z i ≠ z a := by simpa [t] using h
          rw [hw i hne (notMem_empty _), zero_mul]
        _ = ∑ _i ∈ t, w (z a) * z a ^ k := by
          refine sum_congr rfl ?_
          intro i hi
          rw [(mem_filter.mp hi).2]
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    refine ⟨0, by simp, ?_⟩
    rw [Nat.add_zero, hid, norm_mul, Complex.norm_natCast, norm_mul, norm_pow,
      prod_empty, one_mul]
    exact le_mul_of_one_le_left (by positivity) hc
  | insert b s hb ih =>
    have hne : z a ≠ b := fun he => ha (mem_insert.mpr (.inl he))
    have hx : z a ∉ s := fun hs => ha (mem_insert.mpr (.inr hs))
    have hw' : ∀ i, z i ≠ z a → z i ∉ s → w (z i) * (z i-b) = 0 := by
      intro i hi hs
      by_cases he : z i = b
      · rw [he, sub_self, mul_zero]
      · rw [hw i hi (by simp [he,hs]), zero_mul]
    obtain ⟨r,hr,hrb⟩ := ih (fun x => w x * (x-b)) hx hw'
    let P (u : ℕ) := ∑ i, w (z i) * z i ^ (k+u)
    have diff : (∑ i, w (z i) * (z i-b) * z i ^ (k+r)) =
        P (r+1) - b * P r := by
      unfold P
      rw [mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      rw [← Nat.add_assoc, pow_succ]
      ring
    obtain ⟨t,ht,htb⟩ := choose_neighbor b P r
    rw [norm_mul, diff] at hrb
    have hpos : 0 < ‖z a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hcost : 0 ≤ ∏ c ∈ s, factor (z a) c :=
      prod_nonneg (fun _ _ => by unfold factor; positivity)
    refine ⟨t, by rw [card_insert_of_notMem hb]; omega, ?_⟩
    rw [prod_insert hb]
    change _ ≤ (factor (z a) b * _) * ‖P t‖
    calc
      _ = (‖w (z a)‖ * ‖z a - b‖ * ‖z a‖ ^ k) / ‖z a - b‖ := by field_simp
      _ ≤ ((∏ c ∈ s, factor (z a) c) * ((1 + ‖b‖) * ‖P t‖)) / ‖z a - b‖ :=
        div_le_div_of_nonneg_right (hrb.trans (mul_le_mul_of_nonneg_left htb hcost)) hpos.le
      _ = _ := by unfold factor; ring

/-- The number of distinct parameter values, with repeated entries counted once. -/
def width {n : ℕ} (z : Fin n → ℂ) : ℕ := (univ.image z).card

/-- Row bound for recovering a single parameter from adjacent power sums. -/
def cost {n : ℕ} (z : Fin n → ℂ) (a : Fin n) : ℝ :=
  ∏ b ∈ (univ.image z).erase (z a), factor (z a) b

theorem cost_pos {n : ℕ} (z : Fin n → ℂ) (a : Fin n) : 0 < cost z a := by
  apply prod_pos
  intro b hb
  have hd : 0 < ‖z a - b‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (mem_erase.mp hb).1.symm)
  unfold factor
  positivity

theorem radius_recovery {n : ℕ} (z : Fin n → ℂ) (a : Fin n) (k : ℕ) :
    ∃ r < width z, ‖z a‖ ^ k ≤ cost z a * ‖∑ i, z i ^ (k+r)‖ := by
  have hm : z a ∈ univ.image z := mem_image_of_mem z (mem_univ a)
  have hc : 0 < (univ.image z).card := card_pos.mpr ⟨_,hm⟩
  obtain ⟨r,hr,h⟩ := weighted_recovery z a ((univ.image z).erase (z a))
    (fun _ => 1) (notMem_erase _ _) (by
      intro i hi hs
      exact (hs (mem_erase.mpr ⟨hi, mem_image_of_mem z (mem_univ i)⟩)).elim) k
  rw [card_erase_of_mem hm] at hr
  refine ⟨r, by unfold width; omega, ?_⟩
  simpa only [cost, norm_one, one_mul] using h

/-- The packet constant can be taken as the maximum squared row bound.
It depends on the tuple, never on the starting exponent. -/
theorem packet_recovery (S : SatakeDatum) :
    ∃ a : Fin S.rank, 0 < width S.alpha ∧ 0 < cost S.alpha a ^ 2 ∧
      ∀ (k : ℕ) (j : Fin S.rank), ∃ r < width S.alpha,
        ‖S.alpha j‖ ^ (2 * k) ≤ cost S.alpha a ^ 2 * traceEnergy S (k+r) := by
  let i : Fin S.rank := ⟨0, S.rank_pos⟩
  obtain ⟨a,_,hmax⟩ := exists_max_image univ (cost S.alpha) ⟨i, mem_univ i⟩
  have hd : 0 < width S.alpha :=
    card_pos.mpr ⟨_, mem_image_of_mem S.alpha (mem_univ i)⟩
  refine ⟨a, hd, pow_pos (cost_pos _ _) _, ?_⟩
  intro k j
  obtain ⟨r,hr,h⟩ := radius_recovery S.alpha j k
  refine ⟨r, hr, ?_⟩
  have hm := h.trans (mul_le_mul_of_nonneg_right (hmax j (mem_univ j)) (norm_nonneg _))
  rw [Nat.mul_comm, pow_mul, traceEnergy, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hm 2

/-- WA03a with exactly the project predicate. -/
theorem WA03a (F : RSFamily) : SatakeBlockRecovery F := by
  intro π v
  obtain ⟨a,hd,hA,hr⟩ := packet_recovery (F.satake π v)
  exact ⟨_, _, hd, hA, hr⟩

#print axioms weighted_recovery
#print axioms radius_recovery
#print axioms packet_recovery
#print axioms WA03a
end Recovery
end
