import OddZeta.Uniform10r3.Spine.Differentiate
import OddZeta.Uniform10r3.Spine.Pearson

/-! Symmetrize a raw, proper partial fraction expansion on the two outer
half-lines. No symmetry on its coefficients is required. -/
noncomputable section
namespace UniformOddZeta

theorem D_reflect (b : ℕ) (x : ℝ) : D b (-x) = - D b x := by
  induction b with
  | zero => simp [D]
  | succ b ih =>
    rw [D_succ, D_succ, ih]
    ring

theorem weight_reflect (r t : ℕ) (hr : Odd r) (h3 : 3 ≤ r) (x : ℝ) :
    weight r t (-x) = -weight r t x := by
  unfold weight
  rw [D_reflect, D_reflect, hr.neg_pow, (cutoff_spec r hr h3).1.neg_pow]
  ring

def fieldOfPoles (t : ℕ) := Finset.range (2 * M t + 1)

theorem reflect_sum {V : Type*} [AddCommMonoid V] (t : ℕ) (b : ℕ → V) :
    ∑ p ∈ fieldOfPoles t, b (2 * M t - p) = ∑ p ∈ fieldOfPoles t, b p := by
  simpa only [fieldOfPoles, Nat.add_sub_cancel] using
    Finset.sum_range_reflect b (2 * M t + 1)

def symmCoeff (t n : ℕ) (b : ℕ → ℚ) (p : ℕ) : ℚ :=
  (b p - (-1) ^ n * b (2 * M t - p)) / 2

theorem symm_total (t n : ℕ) (b : ℕ → ℚ) :
    ∑ p ∈ fieldOfPoles t, symmCoeff t n b p =
      (1 - (-1 : ℚ) ^ n) * (∑ p ∈ fieldOfPoles t, b p) / 2 := by
  unfold symmCoeff
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, reflect_sum]
  ring

def row (t n : ℕ) (b : ℕ → ℚ) (x : ℝ) : ℝ :=
  ∑ p ∈ fieldOfPoles t, (b p : ℝ) / (x - (M t : ℝ) + (p : ℝ)) ^ n

theorem symm_row (t n : ℕ) (b : ℕ → ℚ) (x : ℝ) :
    row t n (symmCoeff t n b) x = (row t n b x - row t n b (-x)) / 2 := by
  have href : row t n b (-x) =
      ∑ p ∈ fieldOfPoles t, (b (2 * M t - p) : ℝ) /
         (-x - (M t : ℝ) + ((2 * M t - p : ℕ) : ℝ)) ^ n :=
    (reflect_sum t (fun p => (b p : ℝ) / (-x - (M t : ℝ) + (p : ℝ)) ^ n)).symm
  rw [href]
  unfold row
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpt : p ≤ 2 * M t := Nat.le_of_lt_succ (Finset.mem_range.mp hp)
  have he : -x - (M t : ℝ) + ((2 * M t - p : ℕ) : ℝ) =
      -(x - (M t : ℝ) + (p : ℝ)) := by
    rw [Nat.cast_sub hpt]
    push_cast
    ring
  rw [he]
  unfold symmCoeff
  push_cast
  rcases Nat.even_or_odd n with hn | hn
  · rw [hn.neg_pow, hn.neg_pow, one_pow]
    ring
  · rw [hn.neg_pow, hn.neg_pow, one_pow, div_neg]
    ring

/-- Only simple-residue cancellation is required before reflection. -/
def ProperFractions (r t e : ℕ) : Prop :=
  ∃ b : ℕ → ℕ → ℚ,
    (∑ p ∈ fieldOfPoles t, b r p) = 0 ∧
    ∀ x : ℝ, (M t : ℝ) < |x| →
      weight r t x * (x ^ 2) ^ e =
      ∑ s ∈ Finset.Icc r (cutoff r - 1), row t (s - (r - 1)) (b s) x

theorem raw_of_fractions {r t e : ℕ} (hr : Odd r) (h3 : 3 ≤ r)
    (hf : ProperFractions r t e) :
    RawExpansion r t (r - 1) (fun x => weight r t x * (x ^ 2) ^ e) := by
  obtain ⟨b, hb, he⟩ := hf
  refine ⟨Finset.Icc r (cutoff r - 1), fieldOfPoles t,
    fun s => symmCoeff t (s - (r - 1)) (b s), ?_, ?_, ?_, ?_⟩
  · intro s hs
    unfold Indices at hs
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro s hs
    have := (Finset.mem_Icc.mp hs).1
    exact ⟨by omega, by omega⟩
  · intro s hs hn
    rw [symm_total]
    by_cases hsr : s = r
    · subst s
      rw [hb]
      ring
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hs
    have hEven : Even (s - (r - 1)) := by
      obtain ⟨a, ha⟩ := hr
      obtain ⟨c, hc⟩ := (cutoff_spec r ⟨a, ha⟩ h3).1
      rcases Nat.even_or_odd s with hv | ho
      · obtain ⟨u, h⟩ := hv
        exact ⟨u - a, by omega⟩
      · exfalso
        apply hn
        obtain ⟨u, h⟩ := ho
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨u,h⟩⟩
    rw [hEven.neg_pow, one_pow, sub_self, zero_mul, zero_div]
  · intro x hx
    have hx' : (M t : ℝ) < |x| := hx.trans_le (le_abs_self _)
    change _ = ∑ s ∈ Finset.Icc r (cutoff r - 1),
      row t (s - (r - 1)) (symmCoeff t (s - (r - 1)) (b s)) x
    simp_rw [symm_row]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← he x hx', ← he (-x) (by rwa [abs_neg]),
      weight_reflect r t hr h3, neg_sq]
    ring

end UniformOddZeta
