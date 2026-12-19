import OZDI_asym.DensityOne.Tests
import OZDI_asym.DensityOne.Tail
import OZDI_asym.DensityOne.Counting
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# A uniform exception bound for a single complex polynomial

The polynomial may depend on the window. It stays fixed within the window.
The finite interpolation and quantitative coefficient estimates from the
paper argument are explicit inputs to this source candidate.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

/-- In the zero-based GP indexing, point (2*K) is (2*K+1)^(-2). -/
def nearZero (P : Test) (K r : ℕ) : Prop :=
  0 < r ∧ ‖value P r‖ ≤ complexHeight P * point (2 * K) ^ r

def nearZeroCount (P : Test) (K : ℕ) (S : Finset ℕ) : ℕ := by
  classical
  exact (S.filter (nearZero P K)).card

/-- The interpolation polynomial is rescaled by the inverse of the
selected GP point to the cutoff power. This normalizes its value to one. -/
def Interpolates (K R : ℕ) : Prop :=
  ∀ (T : Finset ℕ), T.card = 2 * K → (∀ r ∈ T, R ≤ r) →
    ∀ j < K, ∃ d : ℕ → ℂ,
      (∀ l < 2 * K, (∑ r ∈ T, d r * (point l : ℂ) ^ r) =
        if l = j then 1 else 0) ∧
      (∑ r ∈ T, ‖d r‖ * point (2 * K) ^ r) ≤
        (3 : ℝ) ^ (2 * (2 * K)) * (1 / 4 : ℝ) ^ R

/-- The inputs contain no bound on a number or proportion of bad shifts.
Here B is the reciprocal of the loss constant in the coefficient bound. -/
structure HeightFreeInputs (I : Finset Index) (p C : ℕ) (A B : ℝ) : Prop where
  nonneg : 0 ≤ A
  mass : ∀ D : ℕ, 1 ≤ D → ∀ P : Test, P ≠ 0 → P.vars ⊆ I → P.totalDegree ≤ D →
    (∑' l : ℕ, ‖coefficients P (l + 1)‖) ≤ complexHeight P * A ^ D
  detect : ∀ D : ℕ, 1 ≤ D → ∀ P : Test, P ≠ 0 → P.vars ⊆ I → P.totalDegree ≤ D →
    ∃ j < p ^ D, complexHeight P * B ^ D ≤ ‖coefficients P (j + 1)‖
  interp : ∀ D : ℕ, 1 ≤ D → Interpolates (p ^ D) (C * p ^ D)
  cutoff : ∀ D : ℕ, 1 ≤ D →
    (1 + A ^ D) * ((3 : ℝ) ^ (2 * (2 * p ^ D)) * (1 / 4 : ℝ) ^ (C * p ^ D)) < B ^ D

private def hfHead (P : Test) (L r : ℕ) : ℂ :=
  ∑ l ∈ Finset.range L, coefficients P (l + 1) * (point l : ℂ) ^ r

private theorem hfHead_bound {P : Test} {A : ℝ} {D K r : ℕ} (hK : 0 < K)
    (hm : (∑' l : ℕ, ‖coefficients P (l + 1)‖) ≤ complexHeight P * A ^ D)
    (hr : nearZero P K r) :
    ‖hfHead P (2 * K) r‖ ≤ complexHeight P * (1 + A ^ D) * point (2 * K) ^ r := by
  have ht : ‖value P r - hfHead P (2 * K) r‖ ≤
      (∑' l : ℕ, ‖coefficients P (l + 1)‖) * point (2 * K) ^ r := by
    have h := tail_bound P r (2 * K - 1)
    rw [show 2 * K - 1 + 1 = 2 * K by omega] at h
    exact h
  have he : hfHead P (2 * K) r = value P r - (value P r - hfHead P (2 * K) r) :=
    (sub_sub_cancel _ _).symm
  calc
    _ ≤ ‖value P r‖ + ‖value P r - hfHead P (2 * K) r‖ :=
      (congrArg (fun z : ℂ => ‖z‖) he).le.trans (norm_sub_le _ _)
    _ ≤ complexHeight P * point (2 * K) ^ r +
        complexHeight P * A ^ D * point (2 * K) ^ r :=
      add_le_add hr.2 (ht.trans (mul_le_mul_of_nonneg_right hm
        (pow_nonneg (point_mem _).1 r)))
    _ = _ := by ring

private theorem hfHead_extract (P : Test) (T : Finset ℕ) (d : ℕ → ℂ) {j L : ℕ}
    (hj : j < L)
    (hi : ∀ l < L, (∑ r ∈ T, d r * (point l : ℂ) ^ r) = if l = j then 1 else 0) :
    (∑ r ∈ T, d r * hfHead P L r) = coefficients P (j + 1) := by
  calc
    _ = ∑ l ∈ Finset.range L, coefficients P (l + 1) *
        (∑ r ∈ T, d r * (point l : ℂ) ^ r) := by
      simp only [hfHead, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => ?_
      exact mul_left_comm _ _ _
    _ = _ := by
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
      · rw [hi j hj, if_pos rfl, mul_one]
      · intro l hl hne
        rw [hi l (Finset.mem_range.mp hl), if_neg hne, mul_zero]

variable {I : Finset Index} {p C : ℕ} {A B : ℝ}

/-- The actual series tail and the errors at all selected sites share one
weighted sum. Extract the coefficient chosen by the lower bound. -/
theorem heightFree_exclude (h : HeightFreeInputs I p C A B)
    {D : ℕ} (hD : 1 ≤ D) {P : Test} (hp : P ≠ 0) (hI : P.vars ⊆ I)
    (hd : P.totalDegree ≤ D) (T : Finset ℕ) (hT : T.card = 2 * p ^ D)
    (hlate : ∀ r ∈ T, C * p ^ D ≤ r) (hbad : ∀ r ∈ T, nearZero P (p ^ D) r) :
    False := by
  obtain ⟨j, hj, hdetect⟩ := h.detect D hD P hp hI hd
  obtain ⟨d, hi, hweight⟩ := h.interp D hD T hT hlate j hj
  have hK : 0 < p ^ D := lt_of_le_of_lt (Nat.zero_le j) hj
  have hj' : j < 2 * p ^ D := by omega
  have hh := complexHeight_pos hp
  have hfac : 0 ≤ complexHeight P * (1 + A ^ D) :=
    mul_nonneg hh.le (add_nonneg zero_le_one (pow_nonneg h.nonneg D))
  apply (not_lt_of_ge hdetect)
  calc
    ‖coefficients P (j + 1)‖ = ‖∑ r ∈ T, d r * hfHead P (2 * p ^ D) r‖ :=
      congrArg (fun z : ℂ => ‖z‖) (hfHead_extract P T d hj' hi).symm
    _ ≤ ∑ r ∈ T, ‖d r * hfHead P (2 * p ^ D) r‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ T, complexHeight P * (1 + A ^ D) *
        (‖d r‖ * point (2 * p ^ D) ^ r) := by
      refine Finset.sum_le_sum ?_
      intro r hr
      rw [norm_mul, mul_left_comm (complexHeight P * (1 + A ^ D))]
      exact mul_le_mul_of_nonneg_left
        (hfHead_bound hK (h.mass D hD P hp hI hd) (hbad r hr)) (norm_nonneg _)
    _ = complexHeight P * (1 + A ^ D) *
        (∑ r ∈ T, ‖d r‖ * point (2 * p ^ D) ^ r) := (Finset.mul_sum _ _ _).symm
    _ ≤ complexHeight P * (1 + A ^ D) *
        ((3 : ℝ) ^ (2 * (2 * p ^ D)) * (1 / 4 : ℝ) ^ (C * p ^ D)) :=
      mul_le_mul_of_nonneg_left hweight hfac
    _ < complexHeight P * B ^ D := by
      rw [mul_assoc]
      exact mul_lt_mul_of_pos_left (h.cutoff D hD) hh

/-- The bound works on any finite collection of distinct shifts. -/
theorem heightFree_bound (h : HeightFreeInputs I p C A B)
    {D : ℕ} (hD : 1 ≤ D) {P : Test} (hp : P ≠ 0) (hI : P.vars ⊆ I)
    (hd : P.totalDegree ≤ D) (S : Finset ℕ) :
    nearZeroCount P (p ^ D) S ≤ (C + 2) * p ^ D := by
  classical
  let bad := S.filter (nearZero P (p ^ D))
  let late := bad.filter fun r => C * p ^ D ≤ r
  have hl : late.card < 2 * p ^ D := by
    by_contra! hmany
    obtain ⟨T, hs, hc⟩ := Finset.exists_subset_card_eq hmany
    exact heightFree_exclude h hD hp hI hd T hc
      (fun r hr => (Finset.mem_filter.mp (hs hr)).2)
      (fun r hr => (Finset.mem_filter.mp (Finset.mem_filter.mp (hs hr)).1).2)
  have hsub : bad ⊆ Finset.range (C * p ^ D) ∪ late := by
    intro r hr
    rcases lt_or_ge r (C * p ^ D) with hlt | hge
    · exact Finset.mem_union.mpr (.inl (Finset.mem_range.mpr hlt))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hr, hge⟩))
  calc
    nearZeroCount P (p ^ D) S ≤ (Finset.range (C * p ^ D) ∪ late).card :=
      Finset.card_le_card hsub
    _ ≤ (Finset.range (C * p ^ D)).card + late.card := Finset.card_union_le _ _
    _ ≤ (C + 2) * p ^ D := by
      rw [Finset.card_range, Nat.add_mul]
      exact Nat.add_le_add (Nat.le_refl _) hl.le

theorem heightFree_window (h : HeightFreeInputs I p C A B)
    {D : ℕ} (hD : 1 ≤ D) {P : Test} (hp : P ≠ 0) (hI : P.vars ⊆ I)
    (hd : P.totalDegree ≤ D) (u N : ℕ) :
    windowCount (nearZero P (p ^ D)) u N ≤ (C + 2) * p ^ D := by
  classical
  let bad := (Finset.range N).filter fun j => nearZero P (p ^ D) (u + j + 1)
  let S := bad.image fun j => u + j + 1
  have hs : S.filter (nearZero P (p ^ D)) = S := by
    apply Finset.filter_true_of_mem
    intro r hr
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
    exact (Finset.mem_filter.mp hj).2
  have hc : S.card = bad.card := by
    apply Finset.card_image_of_injective bad
    intro a b hab
    change u + a + 1 = u + b + 1 at hab
    omega
  have he := heightFree_bound h hD hp hI hd S
  unfold nearZeroCount at he
  rw [hs, hc] at he
  exact he

end Secondgen.Admission.OZDIAsym.DensityOne

end
