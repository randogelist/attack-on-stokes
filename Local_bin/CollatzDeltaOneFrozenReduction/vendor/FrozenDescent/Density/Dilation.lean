/- Adapted from Level.Descent.Density.Dilation by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Bias

/-! Stability under the shortcut gives approximate homogeneity at 2 and at 3. -/

@[expose] public section
namespace CollatzLocal.Descent
open Finset CollatzPosDens.Level.FixedTime
variable {F : ℕ → Prop} {p r : ℕ}

noncomputable def lane (p r n : ℕ) : ℝ := if n % p = r then p else 0

theorem lane_mean (hr : r < p) : PeriodMean (lane p r) p 1 where
  pos := by omega
  shift := by intro x; simp [lane, Nat.add_mod]
  total := by
    rw [sum_eq_single_of_mem r (mem_range.mpr hr)]
    · simp [lane,Nat.mod_eq_of_lt hr]
    · intro i hi h
      simp [lane,Nat.mod_eq_of_lt (mem_range.mp hi), h]

noncomputable def progression (F : ℕ → Prop) (p r n : ℕ) :=
  ∑ i ∈ range n, lamp F (p*i+r)

theorem measured_lane (F : ℕ → Prop) (hr : r < p) (n : ℕ) :
    measured F (lane p r) (p*n) = p * progression F p r n := by
  induction n with
  | zero => simp [measured,progression]
  | succ n ih =>
    unfold measured progression at ih ⊢
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, mul_add,
      sum_eq_single_of_mem r (mem_range.mpr hr)]
    · simp [lane,Nat.mul_add_mod,Nat.mod_eq_of_lt hr,mul_comm]
    · intro j hj h
      simp [lane,Nat.mul_add_mod,Nat.mod_eq_of_lt (mem_range.mp hj), h]

theorem progression_error (hf : Stable F) (hr : r < p) :
    Sublinear fun n => (p:ℝ) * progression F p r n - tally F (p*n) := by
  apply ((periodic_error hf (lane_mean hr)).reindex p).congr
  intro n
  rw [measured_lane F hr,one_mul]

theorem eventually_same (F : ℕ → Prop) {a b : ℕ → ℕ} {K : ℕ}
    (he : ∀ i, K ≤ i → (F (a i) ↔ F (b i))) :
    Sublinear (fun n => ∑ i ∈ range n, lamp F (a i) - ∑ i ∈ range n, lamp F (b i)) := by
  apply Sublinear.bounded (B := K)
  intro n
  calc
    _ ≤ ∑ i ∈ range n, if i < K then (1:ℝ) else 0 := by
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs ..).trans
      refine sum_le_sum fun i _ => ?_
      split
      · rw [abs_sub_le_iff]
        constructor <;> linarith [lamp_mem F (a i), lamp_mem F (b i)]
      · next h =>
        have eq : lamp F (a i) = lamp F (b i) := by
          have h' := he i (le_of_not_gt h)
          unfold lamp
          split <;> split <;> first | rfl | tauto
        rw [eq,sub_self,abs_zero]
    _ ≤ (K:ℝ) := by
      rw [← sum_filter, sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast (card_le_card (show (range n).filter (fun i => i < K) ⊆ range K
        from fun _ hi => mem_range.mpr (mem_filter.mp hi).2)).trans_eq (card_range K)

def Dilation (F : ℕ → Prop) (a : ℕ) : Prop :=
  0 < a ∧ Sublinear fun n => tally F (a*n) - a * tally F n

theorem dilate_two (hf : Stable F) : Dilation F 2 := by
  have he : Sublinear (fun n => progression F 2 0 n - tally F n) := by
    apply eventually_same F (a := fun i => 2*i+0) (b := id) (K := 2^640)
    intro i hi
    have hh := hf (2*i) (by omega)
    simpa [tmap] using hh.symm
  refine ⟨by decide, ((he.const_mul 2).sub (progression_error hf
    (by decide : 0 < (2:ℕ)))).congr fun n => ?_⟩
  push_cast
  ring

theorem dilate_three (hf : Stable F) : Dilation F 3 := by
  have he : Sublinear (fun n => progression F 2 1 n - progression F 3 2 n) := by
    apply eventually_same F (a := fun i => 2*i+1) (b := fun i => 3*i+2) (K := 2^640)
    intro i hi
    have hh := hf (2*i+1) (by omega)
    rwa [show tmap (2*i+1) = 3*i+2 by unfold tmap; split <;> omega, iff_comm] at hh
  have h2 := (progression_error hf (by decide : 1 < (2:ℕ))).add (dilate_two hf).2
  have h3 := (h2.const_mul (3/2)).sub (he.const_mul 3)
  refine ⟨by decide, (h3.sub (progression_error hf (by decide : 2 < (3:ℕ)))).congr
    fun n => ?_⟩
  push_cast
  ring

theorem Dilation.mul {a b : ℕ} (ha : Dilation F a) (hb : Dilation F b) :
    Dilation F (a*b) := by
  refine ⟨Nat.mul_pos ha.1 hb.1,
    ((ha.2.reindex b).add (hb.2.const_mul a)).congr fun n => ?_⟩
  rw [Nat.cast_mul,Nat.mul_assoc]
  ring

theorem Dilation.pow {a : ℕ} (ha : Dilation F a) (k : ℕ) : Dilation F (a^k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact ⟨by decide, Sublinear.zero.congr fun _ => by simp⟩
  | succ k ih => rw [pow_succ]; exact ih.mul ha

end CollatzLocal.Descent
end
