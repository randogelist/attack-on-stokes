import CollatzDeltaOne.Positive.Windows.Fourier
import CollatzDeltaOne.Positive.Windows.Persistence
import CollatzDeltaOne.Positive.Windows.Projection
import CollatzDeltaOne.Prefix

/-! Conditional window theorem. Both analytic inputs are explicit. -/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows
open Finset Filter Topology CollatzUniformPrefixBound
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def windowFloor (k E D : ℕ) : ℝ :=
  (2:ℝ)^k * 3^(E*k) / (64 * drift * 2^D)

def payoff {h : ℕ} (k E : ℕ) (P : Fin (3^h) → ℝ) (S : Finset ℕ) : ℝ :=
  (∑ y ∈ S, P (persistenceResidue h y)) / ((2:ℝ)^(k-1) * 3^(E*k))

/-- The selected nodes must be distinct actual inverse images with
the specified number of odd departures. No all-residue coverage is required. -/
def WindowInputs (h k E D n : ℕ) : Prop :=
  ∀ P : Fin (3^h) → ℝ, (∀ a, 0 ≤ P a) →
    ∃ S : Finset ℕ,
      (∀ y ∈ S, 0 < y ∧ CollatzAP.orbit D y = 4 ∧ Inverse.odds D y = k) ∧
      Nonempty (FourierInput h k (payoff k E P S) (1 / (3:ℝ)^n) P)

theorem tail_small (r k n : ℕ) (hn : k+r+10 ≤ n) :
    (1 / (3:ℝ)^n) * 3^k * Real.sqrt ((3:ℝ)^(r+r)) * 1000 < 1/16 := by
  have he : Real.sqrt ((3:ℝ)^(r+r)) = 3^r := by
    rw [pow_add, ← sq, Real.sqrt_sq (by positivity)]
  rw [he, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul,
    div_lt_div_iff₀ (by positivity) (by norm_num), one_mul]
  refine lt_of_lt_of_le ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hn)
  rw [pow_add (3:ℝ) (k+r) 10, pow_add (3:ℝ) k r, mul_assoc _ 1000 16]
  exact mul_lt_mul_of_pos_left (by norm_num) (by positivity)

private theorem convert_payoff (k E : ℕ) (hk : 0 < k) (s : ℝ)
    (hs : 1/8 < (3:ℝ)^k * (s / ((2:ℝ)^(k-1) * 3^(E*k)))) :
    (2:ℝ)^k * 3^(E*k) / 16 ≤ s * 3^k := by
  rw [← mul_div_assoc, lt_div_iff₀ (by positivity), mul_comm ((3:ℝ)^k) s] at hs
  have h2 : (2:ℝ)^k = 2^(k-1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [h2]
  exact le_trans (le_of_eq (by ring)) hs.le

theorem layer_bound {T h k E D : ℕ} (hk : 0 < k)
    (S : Finset ℕ) (hS : ∀ y ∈ S, 0 < y ∧ CollatzAP.orbit D y = 4 ∧ Inverse.odds D y = k)
    (P : Fin (3^h) → ℝ)
    (hp : ∀ t ≥ T, ∀ y : ℕ, 0 < y →
      P (persistenceResidue h y) ≤ mass (univ : Finset (Word t)) y)
    (hm : 1/8 < (3:ℝ)^k * payoff k E P S) :
    ∀ᶠ u in atTop, (2:ℝ)^k * 3^(E*k) / 16 / 2^D ≤ Inverse.weight u := by
  filter_upwards [eventually_ge_atTop (D+T)] with u hu
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show D ≤ u by omega)
  rw [Nat.add_comm D t]
  have ht : T ≤ t := by omega
  refine le_trans ?_ (projection t D k S hS)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hc := convert_payoff k E hk (∑ y ∈ S, P (persistenceResidue h y)) hm
  exact hc.trans (mul_le_mul_of_nonneg_right
    (sum_le_sum fun y hy => hp t ht y (hS y hy).1) (by positivity))

private theorem scale_floor {u a d : ℝ} (hd : 0 < d)
    (hh : u / 16 / d ≤ 4 * a) : u / (64 * drift * d) ≤ a / drift := by
  have he : u / (64 * drift * d) = u / 16 / d / 4 / drift := by
    have := drift_pos
    field_simp <;> ring
  rw [he]
  apply div_le_div_of_nonneg_right _ drift_pos.le
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 4), mul_comm a]
  exact hh

theorem density_of_payoff {T h k E D : ℕ}
    (hk : 0 < k) (S : Finset ℕ)
    (hS : ∀ y ∈ S, 0 < y ∧ CollatzAP.orbit D y = 4 ∧ Inverse.odds D y = k)
    (P : Fin (3^h) → ℝ)
    (hp : ∀ t ≥ T, ∀ y : ℕ, 0 < y →
      P (persistenceResidue h y) ≤ mass (univ : Finset (Word t)) y)
    (hm : 1/8 < (3:ℝ)^k * payoff k E P S) :
    ∃ δ : ℝ, windowFloor k E D ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  have hl := layer_bound (T := T) hk S hS P hp hm
  obtain ⟨A,hA,_,hu,ht⟩ := density_limit
  refine ⟨A/drift, scale_floor (by positivity : 0 < (2:ℝ)^D) ?_,hu,ht⟩
  apply Inverse.lower_of_frequent hA
  intro ε he
  apply Eventually.frequently
  filter_upwards [hl] with u hu'
  exact (sub_le_self _ he.le).trans hu'

theorem density_of_inputs {T h k E D n : ℕ}
    (hk : 0 < k)
    (hb : (1 / (3:ℝ)^n) * 3^k * Real.sqrt ((3:ℝ)^h) * 1000 < 1/16)
    (ha : PersistenceInputs T h) (hw : WindowInputs h k E D n) :
    ∃ δ : ℝ, windowFloor k E D ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨P,hP,hp,hm,hs⟩ := persistence ha
  obtain ⟨S,hS,⟨f⟩⟩ := hw P hP
  exact density_of_payoff (T := T) hk S hS P hp (weighted_payoff f hm hs hb)

theorem simple_lt_floor (k E D : ℕ) (hk : 6 ≤ k) :
    1 / (2:ℝ)^D < windowFloor k E D := by
  have hd : 64 * drift < (2:ℝ)^6 := by
    unfold drift
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4/3)]
  have he : 64 * drift < (2:ℝ)^k * 3^(E*k) :=
    (hd.trans_le (pow_le_pow_right₀ (by norm_num) hk)).trans_le
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  unfold windowFloor
  rw [div_lt_div_iff₀ (by positivity) (mul_pos (mul_pos (by norm_num) drift_pos)
    (by positivity)), one_mul]
  exact mul_lt_mul_of_pos_right he (by positivity)

end CollatzDeltaOne.Positive.Windows
end
