import OZDI_asym.DensityOne.Tests
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# Distinct roots of an exponential sum

The determinant in the elimination step is a sum of exponentials whose
rates are logarithms of distinct positive bases. Rolle's theorem gives the
finite interpolation result for arbitrary distinct real arguments.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

/-- Between any two consecutive zeros there is a derivative zero.
The last conjunct keeps the derivative zeros to the right of the least
element of the original set, so a new leftmost interval adds a fresh root. -/
private theorem rolle_finset (f g : ℝ → ℝ) (hd : ∀ x, HasDerivAt f (g x) x)
    (Z : Finset ℝ) :
    (∀ x ∈ Z, f x = 0) →
    ∃ T : Finset ℝ, Z.card ≤ T.card + 1 ∧ (∀ x ∈ T, g x = 0) ∧
      ∀ x ∈ T, ∃ z ∈ Z, z < x := by
  classical
  induction Z using Finset.induction_on_min with
  | empty => exact fun _ => ⟨∅, by simp⟩
  | insert a S ha ih =>
    intro hz
    have hS : ∀ x ∈ S, f x = 0 := fun x hx => hz x (Finset.mem_insert_of_mem hx)
    by_cases hne : S.Nonempty
    · obtain ⟨T, hc, hT, hinter⟩ := ih hS
      have hmin := S.min'_mem hne
      have hf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
      obtain ⟨y, hy, hgy⟩ := exists_hasDerivAt_eq_zero (f' := g)
        (ha _ hmin) hf.continuousOn
        ((hz a (Finset.mem_insert_self _ _)).trans (hS _ hmin).symm)
        (fun x _ => hd x)
      have hyT : y ∉ T := by
        intro h
        obtain ⟨z, hzS, hzy⟩ := hinter y h
        exact (not_lt_of_ge (S.min'_le z hzS)) (hzy.trans hy.2)
      have haS : a ∉ S := fun h => (lt_irrefl a) (ha _ h)
      refine ⟨insert y T, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem haS, Finset.card_insert_of_notMem hyT]
        exact Nat.succ_le_succ hc
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact hgy
        · exact hT x hxT
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact ⟨a, Finset.mem_insert_self _ _, hy.1⟩
        · obtain ⟨z, hzS, hzx⟩ := hinter x hxT
          exact ⟨z, Finset.mem_insert_of_mem hzS, hzx⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨∅, by simp⟩

/-- Uniqueness from as many distinct samples as frequencies. The coefficients
may include zeros. Dividing by a single exponential drops one frequency
when taking the derivative, and the remaining rates are still distinct. -/
theorem exp_sum_unique {α : Type*} (s : Finset α) :
    ∀ (r c : α → ℝ), Set.InjOn r (↑s : Set α) →
      ∀ Z : Finset ℝ, s.card ≤ Z.card →
        (∀ x ∈ Z, (∑ j ∈ s, c j * Real.exp (x * r j)) = 0) →
          ∀ j ∈ s, c j = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    intro r c hr Z hc hz
    rw [Finset.card_insert_of_notMem ha] at hc
    let d (j : α) := r j - r a
    let f (x : ℝ) := ∑ j ∈ insert a s, c j * Real.exp (x * d j)
    let g (x : ℝ) := ∑ j ∈ s, (c j * d j) * Real.exp (x * d j)
    have hf : ∀ x ∈ Z, f x = 0 := by
      intro x hx
      calc
        f x = (∑ j ∈ insert a s, c j * Real.exp (x * r j)) / Real.exp (x * r a) := by
          unfold f
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl ?_
          intro j _
          unfold d
          rw [mul_sub, Real.exp_sub, mul_div_assoc]
        _ = 0 := by rw [hz x hx, zero_div]
    have hd : ∀ x, HasDerivAt f (g x) x := by
      intro x
      have he : g x = ∑ j ∈ insert a s, (c j * d j) * Real.exp (x * d j) := by
        unfold g
        rw [Finset.sum_insert ha, show d a = 0 from sub_self _, mul_zero,
          zero_mul, zero_add]
      rw [he]
      unfold f
      refine HasDerivAt.fun_sum (A := fun j y => c j * Real.exp (y * d j))
        (A' := fun j => c j * d j * Real.exp (x * d j)) ?_
      intro j _
      rw [show c j * d j * Real.exp (x * d j) =
        c j * (Real.exp (x * d j) * (1 * d j)) by ring]
      exact (((hasDerivAt_id' x).mul_const (d j)).exp).const_mul (c j)
    obtain ⟨T, hcT, hg, _⟩ := rolle_finset f g hd Z hf
    have hdinj : Set.InjOn d (↑s : Set α) := by
      intro i hi j hj h
      apply hr (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hj)
      exact sub_left_inj.mp h
    have hcoeff := ih d (fun j => c j * d j) hdinj T
      (Nat.le_of_succ_le_succ (hc.trans hcT)) hg
    have hs : ∀ j ∈ s, c j = 0 := by
      intro j hj
      refine (mul_eq_zero.mp (hcoeff j hj)).resolve_right ?_
      intro h
      have hja : j = a := hr (Finset.mem_insert_of_mem hj) (Finset.mem_insert_self _ _)
        (sub_eq_zero.mp h)
      exact ha (hja ▸ hj)
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le (Nat.succ_pos _) hc)
      have h := hz x hx
      have hzero : (∑ i ∈ s, c i * Real.exp (x * r i)) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hs i hi, zero_mul]
      rw [Finset.sum_insert ha, hzero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right (Real.exp_pos _).ne'
    · exact hs j hjs

theorem exp_sum_zeros_lt {α : Type*} (s : Finset α) (r c : α → ℝ)
    (hr : Set.InjOn r (↑s : Set α)) (Z : Finset ℝ) (hne : ∃ j ∈ s, c j ≠ 0)
    (hz : ∀ x ∈ Z, (∑ j ∈ s, c j * Real.exp (x * r j)) = 0) :
    Z.card < s.card := by
  obtain ⟨j, hj, hjc⟩ := hne
  exact lt_of_not_ge fun hc => hjc (exp_sum_unique s r c hr Z hc hz j hj)

/-- Zero-based arithmetic index l denotes the positive integer l+1. -/
theorem point_sum_unique_real (s T : Finset ℕ) (c : ℕ → ℝ)
    (hcard : s.card ≤ T.card)
    (hz : ∀ u ∈ T, (∑ l ∈ s, c l * point l ^ u) = 0) :
    ∀ l ∈ s, c l = 0 := by
  classical
  have hpos (l : ℕ) : 0 < point l := by unfold point; positivity
  have hinj : Set.InjOn (fun l => Real.log (point l)) (↑s : Set ℕ) := by
    intro i _ j _ h
    exact point_strictAnti.injective (Real.log_injOn_pos
      (Set.mem_Ioi.mpr (hpos i)) (Set.mem_Ioi.mpr (hpos j)) h)
  refine exp_sum_unique s (fun l => Real.log (point l)) c hinj
    (T.image fun u : ℕ => (u : ℝ)) ?_ ?_
  · rw [Finset.card_image_of_injective T
      (Nat.cast_injective : Function.Injective (fun n : ℕ => (n : ℝ)))]
    exact hcard
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    refine Eq.trans (Finset.sum_congr rfl ?_) (hz u hu)
    intro l _
    rw [Real.exp_nat_mul, Real.exp_log (hpos l)]

theorem point_sum_unique (s T : Finset ℕ) (c : ℕ → ℂ)
    (hcard : s.card ≤ T.card)
    (hz : ∀ u ∈ T, (∑ l ∈ s, c l * (point l : ℂ) ^ u) = 0) :
    ∀ l ∈ s, c l = 0 := by
  have hr := point_sum_unique_real s T (fun l => (c l).re) hcard (fun u hu => by
    simpa only [Complex.re_sum, ← Complex.ofReal_pow, Complex.re_mul_ofReal,
      Complex.zero_re] using congrArg Complex.re (hz u hu))
  have hi := point_sum_unique_real s T (fun l => (c l).im) hcard (fun u hu => by
    simpa only [Complex.im_sum, ← Complex.ofReal_pow, Complex.im_mul_ofReal,
      Complex.zero_im] using congrArg Complex.im (hz u hu))
  intro l hl
  exact Complex.ext (hr l hl) (hi l hl)

end Secondgen.Admission.OZDIAsym.DensityOne

end
