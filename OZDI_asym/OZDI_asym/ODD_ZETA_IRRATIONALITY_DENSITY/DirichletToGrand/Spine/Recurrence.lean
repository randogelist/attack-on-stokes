import LanglandsAssembly.GrandRHArithmeticSkeleton
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Simultaneous quadratic recurrence of finitely many unit phases.
Finite coverings and a counting argument give bounded gaps, uniformly
in the starting point of the interval. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace Secondgen.Admission.OddURH.DirichletToGrand.Phases

open Metric

variable {ι : Type} [Fintype ι]

def Near (z : ι → ℂ) (n : ℕ) (e : ℝ) : Prop :=
  ∀ a, ‖z a ^ n - 1‖ < e

private theorem colors (z : ι → ℂ) (hu : ∀ i, ‖z i‖ = 1) (e : ℝ) (he : 0 < e) :
    ∃ (m : ℕ) (c : ℕ → Fin m), ∀ i j : ℕ, c (i+j) = c i → Near z j e := by
  classical
  let f : ℕ → ι → ℂ := fun n a => z a ^ n
  have hf (n : ℕ) : f n ∈ Metric.closedBall (0 : ι → ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    simp [f, norm_pow, hu i]
  obtain ⟨T, _, ht, hcover⟩ :=
    Metric.finite_approx_of_totallyBounded
      (isCompact_closedBall (0 : ι → ℂ) 1).totallyBounded (e / 2) (by linarith)
  have hc : ∀ n : ℕ, ∃ x : T, dist (f n) x.val < e / 2 := by
    intro n
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hcover (hf n))
    obtain ⟨hxt, h⟩ := Set.mem_iUnion.mp hx
    exact ⟨⟨x, hxt⟩, Metric.mem_ball.mp h⟩
  choose t h using hc
  let _ : Fintype T := ht.fintype
  refine ⟨Fintype.card T, fun n => Fintype.equivFin T (t n), ?_⟩
  intro i j hij a
  have htij : t (i+j) = t i := (Fintype.equivFin T).injective hij
  have hb : dist (f (i+j)) (f i) < e := by
    have hu1 := h (i+j)
    rw [htij] at hu1
    have hu2 := h i
    linarith [dist_triangle_right (f (i+j)) (f i) (t i).val]
  have ha := (dist_pi_lt_iff he).mp hb a
  change dist (z a ^ (i+j)) (z a ^ i) < e at ha
  rw [dist_eq_norm, pow_add, ← mul_sub_one, norm_mul, norm_pow, hu a, one_pow, one_mul] at ha
  exact ha

private theorem linear_returns (z : ι → ℂ) (hu : ∀ i, ‖z i‖ = 1) (e : ℝ) (he : 0 < e) :
    ∃ K : ℕ, ∀ J : ℕ, ∃ b : ℕ, J < b ∧ b ≤ J + K ∧ Near z b e := by
  classical
  obtain ⟨m, c, h⟩ := colors z hu e he
  have ht : ∀ a : Fin m, ∃ n : ℕ, (∃ i, c i = a) → c n = a := by
    intro a
    by_cases ha : ∃ i, c i = a
    · obtain ⟨i, hi⟩ := ha
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun h' => (ha h').elim⟩
  choose t hit using ht
  let M := ∑ a, t a
  refine ⟨M+1, ?_⟩
  intro J
  let n := J + (M+1)
  let i := t (c n)
  have hi : i ≤ M :=
    Finset.single_le_sum (f := t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (c n))
  have hci : c i = c n := hit (c n) ⟨n, rfl⟩
  refine ⟨n-i, by omega, by omega, h i (n-i) ?_⟩
  rw [Nat.add_sub_of_le (show i ≤ n by omega), hci]

private theorem step_le {u : ℂ} (hu : ‖u‖ = 1) (a b : ℕ) :
    ‖u ^ (a+b) - 1‖ ≤ ‖u ^ a - 1‖ + ‖u ^ b - 1‖ := by
  have h : ‖u ^ (a+b) - u ^ a‖ = ‖u ^ b - 1‖ := by
    rw [pow_add, ← mul_sub_one, norm_mul, norm_pow, hu, one_pow, one_mul]
  have ht := dist_triangle (u ^ (a+b)) (u ^ a) 1
  simp only [dist_eq_norm] at ht
  rw [h] at ht
  exact ht.trans_eq (add_comm _ _)

private theorem multiple_le {u : ℂ} (hu : ‖u‖ = 1) (a b : ℕ) :
    ‖u ^ (a*b) - 1‖ ≤ (a : ℝ) * ‖u ^ b - 1‖ := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Nat.cast_succ, add_mul, one_mul]
    exact (step_le hu _ _).trans (add_le_add ih le_rfl)

/-- If arbitrarily long intervals miss a square return, repeated insertion
produces more distinct colors than a finite cover permits. The cross terms
are kept small by ordinary linear returns. -/
theorem square_returns (z : ι → ℂ) (hu : ∀ i, ‖z i‖ = 1) (e : ℝ) (he : 0 < e) :
    ∃ K : ℕ, ∀ J : ℕ, ∃ j : ℕ, J < j ∧ j ≤ J + K ∧ Near z (j^2) e := by
  classical
  by_contra fail
  have bad : ∀ K : ℕ, ∃ J : ℕ, ∀ j : ℕ, J < j → j ≤ J + K → ¬ Near z (j^2) e := by
    intro K
    obtain ⟨J, h⟩ := not_forall.mp (not_exists.mp fail K)
    exact ⟨J, fun j h1 h2 h3 => h ⟨j, h1, h2, h3⟩⟩
  obtain ⟨m, c, hcolor⟩ := colors z hu (e/2) (by linarith)
  let col : ℕ → Fin m := fun i => c (i^2)
  have build : ∀ n : ℕ, ∀ t : ℝ, 0 < t → t ≤ e/2 →
      ∃ (s : ℕ) (S : Finset ℕ), n ≤ (S.image col).card ∧
        ∀ i ∈ S, i ≤ s ∧ Near z (2*i*(s-i)) t := by
    intro n
    induction n with
    | zero =>
      intro t _ _
      exact ⟨0, ∅, Nat.zero_le _, by simp⟩
    | succ n ih =>
      intro t ht hte
      obtain ⟨s, S, hcard, hS⟩ := ih (t/2) (by linarith) (by linarith)
      let L := 2*s+1
      have hl : 0 < (L : ℝ) := by dsimp [L]; positivity
      obtain ⟨K, hK⟩ := linear_returns z hu ((t/2) / L) (by positivity)
      obtain ⟨J, hJ⟩ := bad (K+s)
      obtain ⟨b, hb, hb', hbz⟩ := hK J
      have cross : ∀ i ∈ S, Near z (2*i*(s+b-i)) t := by
        intro i hi a
        obtain ⟨his, hpi⟩ := hS i hi
        have hdist : (L : ℝ) * ‖z a ^ b - 1‖ < t/2 := by
          rw [mul_comm]
          exact (lt_div_iff₀ hl).mp (hbz a)
        have hle : ((2*i : ℕ) : ℝ) ≤ L := by
          exact_mod_cast (show 2*i ≤ L by dsimp [L]; omega)
        have hsmall : ‖z a ^ (2*i*b) - 1‖ < t/2 :=
          (multiple_le (hu a) (2*i) b).trans_lt
            ((mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans_lt hdist)
        rw [show s+b-i = s-i+b by omega, Nat.mul_add]
        exact (step_le (hu a) _ _).trans_lt (by linarith [hpi a])
      have fresh : col (s+b) ∉ S.image col := by
        intro hc
        obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hc
        have his := (hS i hi).1
        let j := s+b-i
        have hij : i+j = s+b := by dsimp [j]; omega
        have hsq : i^2 + (j^2 + 2*i*j) = (s+b)^2 := by
          calc
            _ = (i+j)^2 := by ring
            _ = _ := by rw [hij]
        have hsum : Near z (j^2 + 2*i*j) (e/2) :=
          hcolor (i^2) (j^2 + 2*i*j) (by rw [hsq]; exact heq.symm)
        apply hJ j (by dsimp [j]; omega) (by dsimp [j]; omega)
        intro a
        have hc' : ‖z a ^ (2*i*j) - 1‖ < t := cross i hi a
        have he' : ‖z a ^ (j^2 + 2*i*j) - z a ^ (2*i*j)‖ = ‖z a ^ (j^2) - 1‖ := by
          rw [add_comm, pow_add, ← mul_sub_one, norm_mul, norm_pow, hu a, one_pow, one_mul]
        have htri := dist_triangle_right (z a ^ (j^2 + 2*i*j)) (z a ^ (2*i*j)) 1
        simp only [dist_eq_norm] at htri
        rw [he'] at htri
        linarith [hsum a]
      refine ⟨s+b, insert (s+b) S, ?_, ?_⟩
      · rw [Finset.image_insert, Finset.card_insert_of_notMem fresh]
        omega
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hold
        · exact ⟨le_rfl, fun a => by simpa using ht⟩
        · exact ⟨(hS i hold).1.trans (Nat.le_add_right _ _), cross i hold⟩
  obtain ⟨s, S, h, _⟩ := build (m+1) (e/2) (by linarith) le_rfl
  have hle : (S.image col).card ≤ m := by
    simpa using Finset.card_le_univ (S.image col)
  omega

end Secondgen.Admission.OddURH.DirichletToGrand.Phases

end
