import PengCore
import RunBound

/-! Fully checked instances independent of the four-window calculation.
The estimate from the extracted Leaner proof gives a strict concentration
requirement on any counterexample at the new coefficient.
-/
namespace Peng
open Finset OMA.S_arxiv_2606_27606
open OldroydBConcentration (longMass)

abbrev HasRun (N : ℕ) (x : ℕ → ℝ) : Prop :=
  ∃ n a : ℕ, 0 < n ∧ n ≤ N ∧ 0 < x n ∧ 6*n < a ∧
    (∀ k < 29, 0 < x (a+k*n)) ∧ 34*n < a+28*n ∧ a+28*n ≤ N

theorem necessary_for_excess (N : ℕ) (x : ℕ → ℝ)
    (hx : ∀ i, 0 ≤ x i) (cut : ∀ i, N < i → x i = 0)
    (bad : (2002927 / 1000000) * A N x * E3 N x < C N x) :
    (3257 / 9570) * A N x * E3 N x < longMass N x 29 34 ∧ HasRun N x := by
  have hp : C N x ≤ (199967/100000) * A N x * E3 N x +
      (957/100000) * longMass N x 29 34 :=
    OldroydBConcentration.concentration_P N x hx cut
  have hn : 0 ≤ A N x * E3 N x := by
    exact mul_nonneg (sum_nonneg (fun i _ => hx i))
      (sum_nonneg (fun i _ => by positivity))
  refine ⟨by linarith only [hp,bad], ?_⟩
  have he : (199967/100000) * A N x * E3 N x < C N x := by
    linarith only [hn,bad]
  exact OldroydBConcentration.progression_of_excess N x hx cut he

theorem bound_of_concentration (N : ℕ) (x : ℕ → ℝ)
    (hx : ∀ i, 0 ≤ x i) (cut : ∀ i, N < i → x i = 0)
    (small : longMass N x 29 34 ≤ (3257 / 9570) * A N x * E3 N x) :
    C N x ≤ (2002927 / 1000000) * A N x * E3 N x :=
  le_of_not_gt fun bad => (not_le_of_gt (necessary_for_excess N x hx cut bad).1) small

theorem bound_of_no_run (N : ℕ) (x : ℕ → ℝ)
    (hx : ∀ i, 0 ≤ x i) (cut : ∀ i, N < i → x i = 0)
    (h : ¬ HasRun N x) :
    C N x ≤ (2002927 / 1000000) * A N x * E3 N x :=
  le_of_not_gt fun bad => h (necessary_for_excess N x hx cut bad).2

theorem bound_34 {N : ℕ} (hN : N ≤ 34) (x : ℕ → ℝ)
    (hx : ∀ i, 0 ≤ x i) (cut : ∀ i, N < i → x i = 0) :
    C N x ≤ (2002927 / 1000000) * A N x * E3 N x := by
  apply bound_of_no_run N x hx cut
  rintro ⟨n,a,hn,_,_,_,_,hfar,hend⟩
  omega

theorem bound_sparse (N : ℕ) (x : ℕ → ℝ)
    (hx : ∀ i, 0 ≤ x i) (cut : ∀ i, N < i → x i = 0)
    (hs : ((Icc 1 N).filter (fun i => 0 < x i)).card ≤ 29) :
    C N x ≤ (2002927 / 1000000) * A N x * E3 N x := by
  apply bound_of_no_run N x hx cut
  rintro ⟨n,a,hn,hnN,hxₙ,han,hpos,_,hend⟩
  let f := fun k : ℕ => a+k*n
  have hf : Function.Injective f := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_right hn (Nat.add_left_cancel h)
  have hnon : n ∉ (range 29).image f := by
    intro h
    obtain ⟨k, _, he⟩ := mem_image.mp h
    unfold f at he
    omega
  have hsub : insert n ((range 29).image f) ⊆ (Icc 1 N).filter (fun i => 0 < x i) := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hn,hnN⟩,hxₙ⟩
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    have hu := mem_range.mp hk
    have hm := Nat.mul_le_mul_right n (show k ≤ 28 by omega)
    exact mem_filter.mpr ⟨mem_Icc.mpr (by unfold f; omega),hpos k hu⟩
  have h := (card_le_card hsub).trans hs
  rw [card_insert_of_notMem hnon, card_image_of_injective _ hf,card_range] at h
  omega

end Peng
