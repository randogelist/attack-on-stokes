import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHBaseline
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHLower

/-!
# Measuring cancellation relative to ordinary odd zeta values

Every primitive character is compared with the same positive profile.
The profile has exact order 1/(k+1), without a loss in the exponent.
The relative energy and the original energy are equivalent up to constants.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

theorem major_lower (k : ℕ) : 1 / (6 * ((k:ℝ)+1)) ≤ major k :=
  moment_lower k (major_sum k)

theorem major_pos (k : ℕ) : 0 < major k :=
  lt_of_lt_of_le (by positivity) (major_lower k)

/-- A probability distribution independent of the character and conductor.
Index n in this distribution corresponds to the positive integer n+1. -/
def probability (k n : ℕ) : ℝ :=
  (1 / ((n:ℝ)+1)^3 * node n ^ k) / major k

theorem probability_nonneg (k n : ℕ) : 0 ≤ probability k n :=
  div_nonneg (mul_nonneg (by positivity) (pow_nonneg (major_node_mem n).1 k))
    (major_pos k).le

theorem probability_total (k : ℕ) : HasSum (probability k) 1 := by
  have hh := (major_sum k).div_const (major k)
  rw [div_self (major_pos k).ne'] at hh
  exact hh

theorem normalized_moment {g f : ℕ → ℂ}
    (h : ∀ j : ℕ, LSeriesHasSum g (3+2*(j:ℂ)) (f j)) (k : ℕ) :
    HasSum (fun n => (probability k n : ℂ) * g (n+1))
      (delta f k / (major k : ℂ)) := by
  refine ((delta_moment h k).div_const (major k : ℂ)).congr_fun ?_
  intro n
  unfold probability atom
  push_cast
  ring

open scoped LSeries.notation ArithmeticFunction.Moebius

theorem twisted_average {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (k : ℕ) :
    HasSum (fun n => (probability k n : ℂ) * ((↗χ * ↗μ) (n+1)))
      (delta (samples χ.LFunction) k / (major k : ℂ)) := by
  refine normalized_moment (g := ↗χ * ↗μ) ?_ k
  intro j
  have hs : 1 < (3+2*(j:ℂ)).re := by
    simp
    linarith [Nat.cast_nonneg (α := ℝ) j]
  refine LSeriesHasSum_iff.mpr ⟨χ.LSeriesSummable_mul
    (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs), ?_⟩
  rw [samples, χ.LFunction_eq_LSeries hs]
  exact (inv_eq_of_mul_eq_one_right (DirichletCharacter.LSeries.mul_mu_eq_one χ hs)).symm

def ratio (c : ℕ → ℂ) (k : ℕ) : ℝ := ‖c k‖ / major k

theorem dirichlet_ratio {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (k : ℕ) :
    ratio (delta (samples χ.LFunction)) k ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (norm_nonneg _) (major_pos k).le,
    (div_le_one (major_pos k)).mpr (dirichlet_major χ k)⟩

def relativeTerm (c : ℕ → ℂ) (k : ℕ) : ℝ :=
  (ratio c k)^2 / Real.sqrt ((k:ℝ)+1)

private theorem compare_exact (c : ℕ → ℂ) (k : ℕ) :
    energyTerm c k = (((k:ℝ)+1) * major k)^2 * relativeTerm c k := by
  let x := (k:ℝ)+1
  have hx : 0 < x := by unfold x; positivity
  have hp := major_pos k
  have hs := Real.sqrt_pos.mpr hx
  change x^(3/2:ℝ) * ‖c k‖^2 = (x*major k)^2 * ((‖c k‖/major k)^2 / Real.sqrt x)
  rw [show (3/2:ℝ) = 1/2+1 by norm_num, Real.rpow_add_one hx.ne', ← Real.sqrt_eq_rpow]
  field_simp
  rw [Real.sq_sqrt hx.le]

theorem compare_terms (c : ℕ → ℂ) (k : ℕ) :
    relativeTerm c k ≤ 36 * energyTerm c k ∧ energyTerm c k ≤ 4 * relativeTerm c k := by
  have hk : 0 < (k:ℝ)+1 := by positivity
  have hu := (le_div_iff₀ hk).mp (major_bound k)
  have hl := (div_le_iff₀ (by positivity : 0 < 6 * ((k:ℝ)+1))).mp (major_lower k)
  have h₁ : (1:ℝ)/6 ≤ ((k:ℝ)+1) * major k := by linarith only [hl]
  have h₂ : ((k:ℝ)+1) * major k ≤ 2 := by linarith only [hu]
  have h₃ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/6) h₁ 2
  have h₄ := pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 1/6).trans h₁) h₂ 2
  have hn : 0 ≤ relativeTerm c k := by unfold relativeTerm; positivity
  rw [compare_exact]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h₃ hn]
  · linarith only [mul_le_mul_of_nonneg_right h₄ hn]

def Cancellation (c : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
    (∑ k ∈ Finset.range (2^n), relativeTerm c k) ≤ C * ((2:ℝ)^n)^ε

theorem cancellation_iff (c : ℕ → ℂ) : Cancellation c ↔ Subpower c := by
  constructor
  · intro h ε hε
    obtain ⟨C, hC, hc⟩ := h ε hε
    refine ⟨4*C, by positivity, ?_⟩
    intro n
    rw [mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left (hc n) (by norm_num : (0:ℝ) ≤ 4))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => (compare_terms c k).2
  · intro h ε hε
    obtain ⟨C, hC, hc⟩ := h ε hε
    refine ⟨36*C, by positivity, ?_⟩
    intro n
    rw [mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left (hc n) (by norm_num : (0:ℝ) ≤ 36))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => (compare_terms c k).1

theorem primitive_grh_of_cancellation
    (h : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      χ.IsPrimitive → Cancellation (delta (samples χ.LFunction))) :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      χ.IsPrimitive → ∀ s : ℂ, 0 < s.re → s.re < 1 →
        χ.LFunction s = 0 → s.re = (1:ℝ)/2 :=
  primitive_grh_of_energy fun N _ χ hp => (cancellation_iff _).mp (h N χ hp)

theorem universal_of_cancellation {ι : Type} (marked : ι → ℂ → Prop)
    {A : Type} (F : A → ℂ → ℂ)
    (hi : ∀ a, HasInverseSeries (F a))
    (hn : ∀ a (s : ℂ), 1 < s.re → F a s ≠ 0)
    (hd : ∀ a (s : ℂ), 1/2 < s.re → s ≠ 1 → DifferentiableAt ℂ (F a) s)
    (cover : ∀ i s, marked i s → ∃ a b t,
      s ≠ 1 ∧ t ≠ 1 ∧ F a s = 0 ∧ F b t = 0 ∧ t.re = 1 - s.re)
    (h : ∀ a, Cancellation (delta (samples (F a)))) :
    ∀ i s, marked i s → s.re = (1:ℝ)/2 :=
  universal_of_energy marked F hi hn hd cover fun a => (cancellation_iff _).mp (h a)

#print axioms probability_total
#print axioms twisted_average
#print axioms major_lower
#print axioms major_bound
#print axioms dirichlet_ratio
#print axioms zeta_prefix
#print axioms dirichlet_prefix
#print axioms diag_rational
#print axioms diag_error
#print axioms diag_negative
#print axioms rh_of_diagonal_energy
#print axioms cancellation_iff
#print axioms primitive_grh_of_cancellation
#print axioms universal_of_cancellation

end Secondgen.Admission.OddURH

end
