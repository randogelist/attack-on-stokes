import CollatzDeltaOne.Positive.Windows.Characters
import CollatzDeltaOne.Positive.Windows.Assembly

/-!
A second formulation needs a single set of nodes and a bound on the
ordinary Fourier transform of its centered multiplicities. It removes
the weighted expansion and Parseval assumptions. The set is chosen
independently of the test function supplied by persistence.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows
open Finset Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def centered (h k E : ℕ) (S : Finset ℕ) (a : Fin (3^h)) : ℝ :=
  (3:ℝ)^h * 3^k / (2^(k-1) * 3^(E*k)) *
    (∑ y ∈ S, if persistenceResidue h y = a then (1:ℝ) else 0) - 3

def Spectrum (h k E D n : ℕ) : Prop :=
  ∃ S : Finset ℕ,
    (∀ y ∈ S, 0 < y ∧ CollatzAP.orbit D y = 4 ∧ Inverse.odds D y = k) ∧
    ∀ i, ‖normalized h (centered h k E S) i‖ ≤ 1 / (3:ℝ)^n * 3^k

theorem centered_sum {h : ℕ} (k E : ℕ) (S : Finset ℕ) (P : Fin (3^h) → ℝ) :
    (∑ a, P a * centered h k E S a) / (3:ℝ)^h =
      (3:ℝ)^k * payoff k E P S - 3 * ((∑ a, P a) / (3:ℝ)^h) := by
  let c := (3:ℝ)^h * 3^k / (2^(k-1) * 3^(E*k))
  have hs : (∑ a, P a * (c *
      (∑ y ∈ S, if persistenceResidue h y = a then (1:ℝ) else 0))) =
      c * ∑ y ∈ S, P (persistenceResidue h y) := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    simp [mul_ite, mul_comm]
  unfold centered payoff
  simp only [mul_sub, sum_sub_distrib]
  rw [hs, ← sum_mul]
  unfold c
  field_simp
  <;> ring

theorem spectral_energy {h : ℕ} (F : Fin (3^h) → ℝ) {B : ℝ}
    (hf : ∀ i, ‖normalized h F i‖ ≤ B) :
    (∑ a, F a ^ 2) ≤ (3:ℝ)^h * B^2 * (3:ℝ)^h := by
  rw [← div_le_iff₀ (by positivity : 0 < (3:ℝ)^h), ← normalized_parseval]
  calc
    _ ≤ ∑ _i : Fin (3^h), B^2 :=
      sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hf i) 2
    _ = _ := by simp [nsmul_eq_mul]

theorem spectral_error {h : ℕ} (P F : Fin (3^h) → ℝ) {B : ℝ}
    (hb : 0 ≤ B) (hf : ∀ i, ‖normalized h F i‖ ≤ B)
    (hp : (∑ a, P a ^ 2) ≤ 10^6 * (3:ℝ)^h) :
    |(∑ a, P a * F a) / (3:ℝ)^h| ≤ B * Real.sqrt ((3:ℝ)^h) * 1000 := by
  rw [abs_div, abs_of_pos (by positivity : 0 < (3:ℝ)^h),
    div_le_iff₀ (by positivity : 0 < (3:ℝ)^h)]
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  calc
    _ ≤ (∑ a, P a ^ 2) * (∑ a, F a ^ 2) := sum_mul_sq_le_sq_mul_sq univ P F
    _ ≤ (10^6 * (3:ℝ)^h) * ((3:ℝ)^h * B^2 * (3:ℝ)^h) :=
      mul_le_mul hp (spectral_energy F hf) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by
      simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (3:ℝ)^h)]
      ring

theorem density_of_spectrum {T h k E D n : ℕ}
    (hk : 0 < k)
    (hb : 1 / (3:ℝ)^n * 3^k * Real.sqrt ((3:ℝ)^h) * 1000 < 1/16)
    (ha : PersistenceInputs T h) (hw : Spectrum h k E D n) :
    ∃ δ : ℝ, windowFloor k E D ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨S,hS,hf⟩ := hw
  obtain ⟨P,_,hp,hm,hs⟩ := persistence ha
  have he := spectral_error P (centered h k E S)
    (by positivity : (0:ℝ) ≤ 1 / (3:ℝ)^n * 3^k) hf hs
  rw [centered_sum] at he
  refine density_of_payoff (T := T) hk S hS P hp ?_
  linarith only [(abs_lt.mp (he.trans_lt hb)).1, hm]

end CollatzDeltaOne.Positive.Windows
end
