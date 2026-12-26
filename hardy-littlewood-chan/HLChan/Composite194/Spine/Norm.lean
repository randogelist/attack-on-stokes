import HLChan.Composite194.Spine.Cells

/-!
The energy is unnormalised. It includes the k! from Chan's ordered moment.
Use the negative of the normalized integer row since both pieces of (193)
have the reversed sign in §50.3.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.Composite194

abbrev Row := Finset ℕ → ℝ
abbrev ArrayRow := ℕ → ℕ → Row

def mass (k B : ℕ) (u : Row) : ℝ :=
  (k.factorial : ℝ) * ∑ s ∈ box k B, u s ^ 2

def raw (x : ℕ) (_B : ℕ) (s : Finset ℕ) : ℝ := chanError ⟨s⟩ x

theorem raw_mass (k x B : ℕ) : mass k B (raw x B) = chanMoment k x B := rfl

theorem mass_nonneg (k B : ℕ) (u : Row) : 0 ≤ mass k B u := by
  exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem mass_combine {k B : ℕ} (u v w : Row)
    (h : ∀ s ∈ box k B, w s ^ 2 ≤ 2 * u s ^ 2 + 2 * v s ^ 2) :
    mass k B w ≤ 2 * mass k B u + 2 * mass k B v := by
  unfold mass
  calc
    _ ≤ (k.factorial : ℝ) * ∑ s ∈ box k B, (2 * u s ^ 2 + 2 * v s ^ 2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (Nat.cast_nonneg _)
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

theorem mass_sub_le (k B : ℕ) (u v : Row) :
    mass k B (fun s => u s - v s) ≤ 2 * mass k B u + 2 * mass k B v := by
  refine mass_combine u v _ ?_
  intro s _
  nlinarith only [sq_nonneg (u s + v s)]

def gain (k : ℕ) : ℝ := (Real.log 2) ^ k

theorem gain_pos (k : ℕ) : 0 < gain k :=
  pow_pos (Real.log_pos (by norm_num)) k

def scale (k t : ℕ) : ℝ := 2 * (magnitude k t : ℝ) * (t : ℝ) ^ k

def sample (k t B : ℕ) (s : Finset ℕ) : ℝ :=
  -(gain k / scale k t) * (embedded k t B s : ℝ)

theorem scale_pos (k t : ℕ) (ht : 2 ≤ t) : 0 < scale k t := by
  have ht' : 0 < t := by omega
  unfold scale magnitude
  positivity

theorem cast_denominator (k t B : ℕ) :
    (denominator k t B : ℝ) = scale k t ^ 2 * (t : ℝ) ^ 2 * (B : ℝ) ^ k := by
  unfold denominator scale
  rw [Nat.mul_comm 2 k, pow_mul]
  push_cast
  ring

/-- Exact normalization of the signed cell array. -/
theorem sample_mass {k : ℕ} (hk : 2 ≤ k) (t B : ℕ) (ht : 2 ≤ t) (hB : 1 ≤ B) :
    mass k B (sample k t B) =
      gain k ^ 2 * ((numerator k t B : ℝ) / (denominator k t B : ℝ)) *
        (t : ℝ) ^ 2 * (B : ℝ) ^ k := by
  have hs := scale_pos k t ht
  have ht' : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hB' : 0 < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  calc
    _ = (gain k / scale k t) ^ 2 * (numerator k t B : ℝ) := by
      rw [numerator_eq hk t B]
      unfold mass sample
      simp only [mul_pow, ← Finset.mul_sum]
      ring
    _ = _ := by rw [cast_denominator]; field_simp <;> ring

/-- The order-k estimate only at X=t² and dyadic widths. -/
def GridAt (k : ℕ) (u : ArrayRow) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → 2 ≤ t →
    ∀ B : ℕ, 1 ≤ B → B ≤ t ^ 2 → IsDyadic B →
      mass k B (u t B) ≤ C * ((t : ℝ) ^ 2) ^ (1 + ε) * (B : ℝ) ^ k

def squareRaw (t B : ℕ) : Row := raw (t ^ 2) B

theorem sample_ineq {k t B : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (hB : 1 ≤ B) (C ε : ℝ) :
    mass k B (sample k t B) ≤
        (gain k ^ 2 * C) * ((t : ℝ) ^ 2) ^ (1 + ε) * (B : ℝ) ^ k ↔
      (numerator k t B : ℝ) / (denominator k t B : ℝ) ≤ C * ((t : ℝ) ^ 2) ^ ε := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hB' : 0 < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hg := gain_pos k
  rw [sample_mass hk t B ht hB, Real.rpow_add (by positivity : 0 < (t : ℝ) ^ 2),
    Real.rpow_one]
  rw [show gain k ^ 2 * C * ((t : ℝ) ^ 2 * ((t : ℝ) ^ 2) ^ ε) =
      gain k ^ 2 * (C * ((t : ℝ) ^ 2) ^ ε) * (t : ℝ) ^ 2 by ring]
  rw [mul_le_mul_iff_left₀ (pow_pos hB' k), mul_le_mul_iff_left₀ (pow_pos ht' 2),
    mul_le_mul_iff_right₀ (pow_pos hg 2)]

theorem order_iff_grid {k : ℕ} (hk : 2 ≤ k) :
    IntegerBound (numerator k) (denominator k) ↔ GridAt k (sample k) := by
  rw [integerBound_iff _ _ (denominator_pos k)]
  have hg := pow_pos (gain_pos k) 2
  constructor
  · intro h ε he
    obtain ⟨C, hC, n, hu⟩ := h ε he
    refine ⟨gain k ^ 2 * C, mul_pos hg hC, n, ?_⟩
    intro t hn ht B hB hb hd
    exact (sample_ineq hk ht hB C ε).mpr (hu t hn ht B hB hb hd)
  · intro h ε he
    obtain ⟨C, hC, n, hu⟩ := h ε he
    refine ⟨C / gain k ^ 2, div_pos hC hg, n, ?_⟩
    intro t hn ht B hB hb hd
    apply (sample_ineq hk ht hB (C / gain k ^ 2) ε).mp
    rw [mul_div_cancel₀ _ hg.ne']
    exact hu t hn ht B hB hb hd

theorem grid_combine {k : ℕ} {u v w : ArrayRow}
    (hu : GridAt k u) (hv : GridAt k v)
    (hw : ∀ t B : ℕ, ∀ s ∈ box k B, w t B s ^ 2 ≤ 2 * u t B s ^ 2 + 2 * v t B s ^ 2) :
    GridAt k w := by
  intro ε he
  obtain ⟨C, hC, m, h₁⟩ := hu ε he
  obtain ⟨D, hD, n, h₂⟩ := hv ε he
  refine ⟨2 * C + 2 * D, by positivity, max m n, ?_⟩
  intro t ht ht' B hB hb hd
  have ha := h₁ t ((le_max_left m n).trans ht) ht' B hB hb hd
  have hc := h₂ t ((le_max_right m n).trans ht) ht' B hB hb hd
  have hf := mass_combine (u t B) (v t B) (w t B) (hw t B)
  linarith only [ha, hc, hf]

end MasterPackage.HardyLittlewood.Composite194
