import CanonicalURH.Spine.Twists
import EmporerAllDimensions.HerglotzDynamics.Next.main

/-! BX08. A real off-line mark fires the first stage of row zero.
The observations use the original Herglotz chart at the imaginary unit. -/
set_option autoImplicit false
noncomputable section
namespace CanonicalURH

open EmporerAllDimensions.HerglotzDynamics
open EmporerAllDimensions.HerglotzDynamics.Cross
open EmporerAllDimensions.HerglotzDynamics.Cross.Next
open scoped Classical

def slopeHit (C : Set ℂ) (N : ℕ) : Prop :=
  ∃ z ∈ C, |z.im| < (N : ℝ) * |z.re - 1/2|

def cuspRows (C : Set ℂ) : Tests :=
  fun j N => if j = 0 ∧ slopeHit C N then true else false

def observation (C : Set ℂ) (t : ℕ) : ℝ :=
  sample (shift^[t] (origin (cuspRows C)))

def alarm : Model := chart (binaryCube (frozen (singletonBit 0)))

theorem alarm_bound : 1 ≤ sample alarm := by
  rw [alarm, sample_binary]
  have hb : frozen (singletonBit 0) (Nat.pair 0 0) = true := by
    simp [frozen, singletonBit]
  have he := (reading_summable (frozen (singletonBit 0))).le_tsum (Nat.pair 0 0) (by
    intro i _
    split
    · unfold digitWeight
      positivity
    · exact le_rfl)
  rw [if_pos hb] at he
  exact le_trans (by norm_num [digitWeight, Nat.pair]) he

theorem alarm_term (k j : ℕ) :
    (if frozen (singletonBit 0) (Nat.pair k j) then digitWeight (Nat.pair k j) else 0) =
      if j = 0 then 2 / (1 + (4 : ℝ) ^ (k * (k+1))) else 0 := by
  by_cases hj : j = 0
  · subst j
    have he : Nat.pair k 0 = k * (k+1) := by simp [Nat.pair, Nat.mul_add]
    simp only [frozen, singletonBit, Nat.unpair_pair]
    simp [digitWeight, he]
  · simp [frozen, singletonBit, hj]

/-- Exact evaluation of the nonzero branch, with the original pairing. -/
theorem alarm_series :
    sample alarm = ∑' k : ℕ, 2 / (1 + (4 : ℝ) ^ (k * (k+1))) := by
  let f : ℕ → ℝ := fun n => if frozen (singletonBit 0) n then digitWeight n else 0
  let g := fun k : ℕ => Nat.pair k 0
  have inj : Function.Injective g := by
    intro i j h
    simpa [g] using congrArg Nat.unpair h
  have supp : Function.support f ⊆ Set.range g := by
    intro n hn
    have h : (Nat.unpair n).2 = 0 := by
      by_contra he
      exact hn (by simp [f, frozen, singletonBit, he])
    exact ⟨(Nat.unpair n).1, (congrArg (Nat.pair (Nat.unpair n).1) h.symm).trans
      (Nat.pair_unpair n)⟩
  rw [alarm, sample_binary]
  change (∑' n, f n) = _
  rw [← inj.tsum_eq supp]
  apply tsum_congr
  intro k
  change (if frozen (singletonBit 0) (Nat.pair k 0) then digitWeight (Nat.pair k 0) else 0) = _
  rw [alarm_term, if_pos rfl]

variable {C : Set ℂ}

theorem slope_test (h : Twists C) (N : ℕ) (hN : 0 < N) : slopeHit C N ↔ ¬ Line C := by
  constructor
  · rintro ⟨z,hz,hl⟩ hline
    rw [hline z hz, sub_self, abs_zero, mul_zero] at hl
    exact (abs_nonneg z.im).not_gt hl
  · intro hn
    obtain ⟨σ,hs,_,hz⟩ := real_witness h hn
    refine ⟨(σ : ℂ),hz,?_⟩
    rw [Complex.ofReal_im, abs_zero, Complex.ofReal_re]
    exact mul_pos (by exact_mod_cast hN) (abs_pos.mpr (sub_pos.mpr hs).ne')

/-- Both branches hold for the entire matrix at every shift, including zero. -/
theorem matrix_split (h : Twists C) (t : ℕ) :
    shift^[t] (origin (cuspRows C)) = if Line C then basePoint else alarm := by
  rw [shifted_frame]
  by_cases hl : Line C
  · have hb : frame (cuspRows C) t = fun _ => false := by
      funext n
      have hh : ¬ slopeHit C ((Nat.unpair n).1 + t + 1) :=
        fun hx => (slope_test h _ (Nat.succ_pos _)).mp hx hl
      simp [frame, cuspRows, hh]
    simp only [hb, if_pos hl, basePoint]
  · have hb : frame (cuspRows C) t = frozen (singletonBit 0) := by
      funext n
      have hh : slopeHit C ((Nat.unpair n).1 + t + 1) :=
        (slope_test h _ (Nat.succ_pos _)).mpr hl
      by_cases hj : (Nat.unpair n).2 = 0 <;>
        simp [frame, cuspRows, hh, frozen, singletonBit, hj]
    simp only [hb, if_neg hl, alarm]

theorem observation_split (h : Twists C) (t : ℕ) :
    observation C t = if Line C then 0 else sample alarm := by
  rw [observation, matrix_split h t]
  by_cases hl : Line C
  · simp only [if_pos hl, basePoint, sample_binary, reading_false]
  · simp only [if_neg hl]

theorem fixed_alarm (h : Twists C) (hn : ¬ Line C) (t : ℕ) :
    observation C t = sample alarm ∧ 1 ≤ observation C t := by
  rw [observation_split h t, if_neg hn]
  exact ⟨rfl,alarm_bound⟩

theorem initial_gap (h : Twists C) (t : ℕ) : Line C ↔ observation C t < 1 := by
  constructor
  · intro hl
    rw [observation_split h t, if_pos hl]
    exact zero_lt_one
  · intro he
    by_contra hn
    exact (fixed_alarm h hn t).2.not_gt he

theorem observation_zero (h : Twists C) (t : ℕ) : Line C ↔ observation C t = 0 := by
  constructor
  · intro hl
    rw [observation_split h t, if_pos hl]
  · intro he
    exact (initial_gap h t).mpr (he.trans_lt zero_lt_one)

theorem sample_stability (h : Twists C) (t : ℕ) {u : ℝ} (hu : |u - observation C t| < 1/2) :
    Line C ↔ u < 1/2 := by
  obtain ⟨lo,hi⟩ := abs_lt.mp hu
  constructor
  · intro hl
    rwa [(observation_zero h t).mp hl, sub_zero] at hi
  · intro hu'
    apply (initial_gap h t).mpr
    linarith

#print axioms alarm_bound
#print axioms alarm_term
#print axioms matrix_split
#print axioms initial_gap
#print axioms sample_stability

end CanonicalURH
end
