import Mathlib
import CollatzDensity

/-!
Inverse layers at the shortcut target 4.  The sets below are finite and
specified entirely by the forward map.  No hypothesis about the density of
a predecessor set is used to establish the finite inequalities.
-/

namespace CollatzDeltaOne.Inverse

open CollatzAP Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Count odd departures during exactly t shortcut steps. -/
def odds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, n => odds t n + orbit t n % 2

def layer (t : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (4 * 2 ^ t)).filter (fun n => orbit t n = 4)

noncomputable def mass (t : ℕ) : ℝ :=
  ∑ n ∈ layer t, (n : ℝ)⁻¹

noncomputable def weight (t : ℕ) : ℝ :=
  ∑ n ∈ layer t, (3 : ℝ) ^ odds t n / (2 : ℝ) ^ t

theorem one_step (n : ℕ) : 3 ^ (n % 2) * n ≤ 2 * H n := by
  by_cases he : n % 2 = 0
  · rw [H, if_pos he, he, pow_zero, one_mul]
    omega
  · have ho : n % 2 = 1 := by omega
    rw [H, if_neg he, ho, pow_one]
    omega

/-- Dropping the nonnegative translations in the composed affine map. -/
theorem affine_le (t n : ℕ) :
    3 ^ odds t n * n ≤ 2 ^ t * orbit t n := by
  induction t with
  | zero => simp [odds]
  | succ t ih =>
    rw [odds, pow_add, pow_succ (2 : ℕ), orbit_succ]
    calc
      _ = 3 ^ (orbit t n % 2) * (3 ^ odds t n * n) := by ring
      _ ≤ 3 ^ (orbit t n % 2) * (2 ^ t * orbit t n) :=
        Nat.mul_le_mul_left _ ih
      _ = 2 ^ t * (3 ^ (orbit t n % 2) * orbit t n) := by ring
      _ ≤ 2 ^ t * (2 * H (orbit t n)) := Nat.mul_le_mul_left _ (one_step _)
      _ = _ := by ring

theorem mem_layer_iff (t n : ℕ) : n ∈ layer t ↔ orbit t n = 4 := by
  simp only [layer, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun h => h.2, fun h => ⟨⟨?_, ?_⟩, h⟩⟩
  · by_contra hn
    have hz : n = 0 := by omega
    rw [hz, CollatzDensity.orbit_zero_input] at h
    contradiction
  · have hpow : 0 < 3 ^ odds t n := by positivity
    calc
      n = 1 * n := (one_mul n).symm
      _ ≤ 3 ^ odds t n * n := Nat.mul_le_mul_right _ hpow
      _ ≤ 2 ^ t * orbit t n := affine_le t n
      _ = 4 * 2 ^ t := by rw [h, mul_comm]

theorem layer_positive {t n : ℕ} (h : n ∈ layer t) : 0 < n := by
  simp only [layer, Finset.mem_filter, Finset.mem_Icc] at h
  exact h.1.1

private theorem four_no_return (j : ℕ) : orbit (j + 1) 4 ≠ 4 := by
  cases j with
  | zero => decide
  | succ k =>
    rw [show k.succ + 1 = k + 2 by omega, orbit_add k 2,
      show orbit 2 4 = 1 by decide]
    rcases orbit_one_cycle k with h | h <;> omega

theorem layer_disjoint {s t : ℕ} (hst : s < t) :
    Disjoint (layer s) (layer t) := by
  apply Finset.disjoint_left.mpr
  intro n hs ht
  have he := (mem_layer_iff t n).mp ht
  rw [show t = (t - s - 1 + 1) + s by omega, orbit_add,
    (mem_layer_iff s n).mp hs] at he
  exact four_no_return _ he

private theorem first_four {t n : ℕ} (h : orbit t n = 1) :
    n = 1 ∨ n = 2 ∨ ∃ j, n ∈ layer j := by
  induction t generalizing n with
  | zero => exact Or.inl h
  | succ t ih =>
    rw [orbit_succ_first] at h
    rcases ih (n := H n) h with ha | hb | ⟨j, hj⟩
    · right
      left
      unfold H at ha
      split at ha <;> omega
    · have hcases : n = 1 ∨ n = 4 := by
        unfold H at hb
        split at hb <;> omega
      rcases hcases with h1 | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inr ⟨0, (mem_layer_iff 0 n).mpr h4⟩)
    · right
      right
      refine ⟨j + 1, (mem_layer_iff _ _).mpr ?_⟩
      rw [orbit_succ_first]
      exact (mem_layer_iff _ _).mp hj

/-- The project uses ordinary iteration in Predecessor.  The two exceptional
    starts occur because the shortcut cycle of 1 contains 2 but omits 4. -/
theorem mem_success_iff (n : ℕ) :
    CollatzDensity.Predecessor 1 n ↔ n = 1 ∨ n = 2 ∨ ∃ t, n ∈ layer t := by
  constructor
  · intro hn
    obtain ⟨t, ht⟩ := (CollatzDensity.terminates_iff_ordinary n).mpr hn.2
    exact first_four ht
  · rintro (rfl | rfl | ⟨t, ht⟩)
    · exact ⟨by decide, 0, rfl⟩
    · exact ⟨by decide, 1, rfl⟩
    · refine ⟨layer_positive ht, (CollatzDensity.terminates_iff_ordinary n).mp ?_⟩
      refine ⟨2 + t, ?_⟩
      rw [orbit_add, (mem_layer_iff _ _).mp ht] <;> decide

theorem term_le {t n : ℕ} (hn : n ∈ layer t) :
    (3 : ℝ) ^ odds t n / (2 : ℝ) ^ t ≤ 4 * (n : ℝ)⁻¹ := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast layer_positive hn
  have h := affine_le t n
  rw [(mem_layer_iff _ _).mp hn, Nat.mul_comm (2 ^ t) 4] at h
  rw [← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ t) hpos).mpr
  exact_mod_cast h

theorem weight_le (t : ℕ) : weight t ≤ 4 * mass t := by
  unfold weight mass
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun _ hn => term_le hn)

/-- NC104 at 4.  Both limit statements are explicit inputs. -/
theorem lower_of_limits {A γ κ : ℝ} (hA : Tendsto mass atTop (𝓝 A))
    (hγ : Tendsto weight atTop (𝓝 γ)) (hk : κ ≤ γ) : κ ≤ 4 * A := by
  exact hk.trans (le_of_tendsto_of_tendsto hγ (hA.const_mul 4)
    (Eventually.of_forall weight_le))

/-- A lower estimate on a cofinal set of depths suffices, even if the
    estimate comes only from a restricted set of inverse branches. -/
theorem lower_of_frequent {A κ : ℝ} (hA : Tendsto mass atTop (𝓝 A))
    (h : ∀ ε : ℝ, 0 < ε → ∃ᶠ t in atTop, κ - ε ≤ weight t) :
    κ ≤ 4 * A := by
  by_contra! hgt
  let ε := (κ - 4 * A) / 2
  have hp : 0 < ε := by dsimp [ε]; linarith
  have he : 4 * A < κ - ε := by dsimp [ε]; linarith
  have ht := (hA.const_mul 4).eventually (gt_mem_nhds he)
  obtain ⟨t, h₁, h₂⟩ := ((h ε hp).and_eventually ht).exists
  exact (not_lt_of_ge (h₁.trans (weight_le t))) h₂

end CollatzDeltaOne.Inverse
