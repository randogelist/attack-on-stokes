import CollatzNaturalClock.NaturalClosure.Spine.Decay
import CollatzNaturalClock.NaturalClosure.Spine.Mixing

namespace CollatzNaturalClock.BX106d

open CollatzNaturalClock.BX106b CollatzNaturalClock.BX106c

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

/-- One pair of prefix and total counts in NC8. The active suffix
    transform is compared to f at the physical suffix count ℓ. -/
structure Retained (f : ℕ → ℝ) (R : ℕ) (x : ℝ) (p : Slice) : Prop where
  positive : ∀ a ∈ p.R, 0 ≤ p.α a
  total : (∑ a ∈ p.R, p.α a) ≤ 1
  concentration : ∀ a ∈ p.R, (p.R.card:ℝ) * p.α a ≤ 2 * Real.exp (4*x)
  suffix : ∀ a ∈ p.R, p.active a → ∃ ℓ : ℕ,
    4*x ≤ phase ℓ - phase R ∧ 0 ≤ f ℓ ∧
    BX106c.energy p.T p.u p.v p.τ a ≤ (f ℓ)^2

theorem Retained.bounds {f : ℕ → ℝ} {R : ℕ} {x : ℝ} {p : Slice}
    (d : Descent f R) (h : Retained f R x p) :
    p.Bounds (Real.exp (4*x)) (Real.exp (-(4*x))) := by
  refine ⟨h.positive, h.total, h.concentration, ?_⟩
  intro a ha hact
  obtain ⟨ℓ,hl,hf,hs⟩ := h.suffix a ha hact
  have hh := (nc5 d ℓ).trans (Real.exp_le_exp.mpr (show phase R - phase ℓ ≤ -(4*x)
    by linarith only [hl]))
  exact hs.trans (pow_le_pow_left₀ hf hh 2)

/-- A finite residue sampling operator. The coefficient is the normalized
    sum of the compatible prefix weights, including completion factors. -/
def sample (p : Slice) (u : ℕ → ℝ) : ℝ :=
  ∑ z ∈ p.R, u z * p.defect z

theorem sample_bound (p : Slice) (u : ℕ → ℝ) (h : ∀ z ∈ p.R, |u z| ≤ 1) :
    |sample p u| ≤ p.variation := by
  unfold sample Slice.variation
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro z hz
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (h z hz)

/-- NC10 with arbitrary repeated residues and nonconstant weights. -/
theorem period_sum (I R : Finset ℕ) (u : ℕ → ℕ) (w F : ℕ → ℝ) (A : ℝ)
    (hu : ∀ i ∈ I, u i ∈ R)
    (hcap : ∀ z ∈ R, (∑ i ∈ I, if u i = z then w i else 0) ≤ A) :
    (∑ i ∈ I, w i * |F (u i)|) ≤ A * (∑ z ∈ R, |F z|) := by
  calc
    _ = ∑ i ∈ I, ∑ z ∈ R, (if u i = z then w i else 0) * |F z| := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_eq_single_of_mem _ (hu i hi), if_pos rfl]
      intro z _ hne
      rw [if_neg (Ne.symm hne),zero_mul]
    _ ≤ _ := by
      rw [Finset.sum_comm,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro z hz
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hcap z hz) (abs_nonneg _)

/-- The retained transform slices and the contribution of the discarded
    count and real-offset tails in one fixed (h,δ) window. -/
structure Window (f : ℕ → ℝ) (R : ℕ) (t x : ℝ) where
  I : Finset ℕ
  p : ℕ → Slice
  u : ℕ → ℕ → ℝ
  error : ℝ
  size : (I.card:ℝ) ≤ 4*t^2
  retained : ∀ i ∈ I, Retained f R x (p i)
  cap : ∀ i ∈ I, ∀ z ∈ (p i).R, |u i z| ≤ 1
  discarded : |error| ≤ 8*Real.exp (-(t/10000)) + t/(2*Real.exp (4*x))

def Window.value {f : ℕ → ℝ} {R : ℕ} {t x : ℝ} (w : Window f R t x) : ℝ :=
  (∑ i ∈ w.I, sample (w.p i) (w.u i)) + w.error

theorem Window.bound {f : ℕ → ℝ} {R : ℕ} {t x : ℝ} (w : Window f R t x)
    (d : Descent f R) (ht : 1 ≤ t) (hx : 32*t^2 ≤ Real.exp x)
    (htail : 2*x ≤ t/10000) : |w.value| ≤ Real.exp (-x) := by
  have hs := nc8 w.I w.p ht hx htail w.size (fun i hi => (w.retained i hi).bounds d)
  have he : |∑ i ∈ w.I, sample (w.p i) (w.u i)| ≤ ∑ i ∈ w.I, (w.p i).variation := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact Finset.sum_le_sum (fun i hi => sample_bound _ _ (w.cap i hi))
  unfold Window.value
  exact (abs_add_le _ _).trans ((add_le_add he w.discarded).trans (by
    rw [← add_assoc]
    exact hs))

end
end CollatzNaturalClock.BX106d
