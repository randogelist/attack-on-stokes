import Mathlib

/-!
# Real Rankin–Selberg pairings for two GL₂ systems

The analytic inputs are diagonal averages, including diagonals of isobaric
sums. The two fourth powers need not be distinct. No limit of a disagreement
statistic is assumed.
-/

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace GL2Mismatch

variable {ι α : Type*}

/-- Convergence with actual sums. The convention for a nonsummable tsum
cannot make a vanishing mixed moment true by default. -/
def Mean (l : Filter α) (w : α → ι → ℝ) (f : ι → ℝ) (c : ℝ) : Prop :=
  ∃ m : α → ℝ, (∀ᶠ t in l, HasSum (fun i => w t i * f i) (m t)) ∧
    Tendsto m l (𝓝 c)

variable {l : Filter α} {w : α → ι → ℝ} {f g : ι → ℝ} {a b : ℝ}

theorem Mean.transport (h : Mean l w f a) (hf : ∀ i, f i = g i) (ha : a = b) :
    Mean l w g b := by
  rw [← funext hf, ← ha]
  exact h

theorem Mean.sub (h : Mean l w f a) (k : Mean l w g b) :
    Mean l w (fun i => f i - g i) (a - b) := by
  obtain ⟨m, hm, tm⟩ := h
  obtain ⟨n, hn, tn⟩ := k
  refine ⟨fun t => m t - n t, ?_, tm.sub tn⟩
  filter_upwards [hm, hn] with t ht hu
  exact (ht.sub hu).congr_fun fun i => mul_sub _ _ _

theorem Mean.scale (h : Mean l w f a) (k : ℝ) :
    Mean l w (fun i => k * f i) (k * a) := by
  obtain ⟨m, hm, tm⟩ := h
  refine ⟨fun t => k * m t, ?_, tm.const_mul k⟩
  filter_upwards [hm] with t ht
  exact (ht.mul_left k).congr_fun fun i => mul_left_comm _ _ _

def adj (x : ι → ℝ) (i : ι) : ℝ := x i - 1
def fourth (x : ι → ℝ) (i : ι) : ℝ := x i ^ 2 - 3 * x i + 1

/-- The diagonal of the trace of a representation or an isobaric sum. -/
def Diagonal (l : Filter α) (w : α → ι → ℝ) (F : ι → ℝ) (c : ℝ) : Prop :=
  Mean l w (fun i => F i ^ 2) c

/-- BX01. The four singletons have multiplicity norm one. The two
adjoints are inequivalent, and an adjoint cannot be a cuspidal GL₅
constituent. No pairing between the two GL₅ lifts is needed. -/
structure DiagonalLaws (l : Filter α) (w : α → ι → ℝ) (x y : ι → ℝ) : Prop where
  mass : Mean l w (fun _ => 1) 1
  u : Diagonal l w (adj x) 1
  v : Diagonal l w (adj y) 1
  p : Diagonal l w (fourth x) 1
  q : Diagonal l w (fourth y) 1
  uv : Diagonal l w (fun i => adj x i + adj y i) 2
  up : Diagonal l w (fun i => adj x i + fourth x i) 2
  uq : Diagonal l w (fun i => adj x i + fourth y i) 2
  vp : Diagonal l w (fun i => adj y i + fourth x i) 2
  vq : Diagonal l w (fun i => adj y i + fourth y i) 2

theorem polarize (hf : Diagonal l w f 1) (hg : Diagonal l w g 1)
    (hfg : Diagonal l w (fun i => f i + g i) 2) :
    Mean l w (fun i => f i * g i) 0 := by
  unfold Diagonal at hf hg hfg
  exact (((hfg.sub hf).sub hg).scale (1 / 2)).transport (by intro i; ring) (by norm_num)

variable {x y : ι → ℝ}

/-- BX02, equation (5). -/
theorem DiagonalLaws.square (h : DiagonalLaws l w x y) :
    Mean l w (fun i => (x i - y i) ^ 2) 2 := by
  have hu := h.u
  have hv := h.v
  have huv := h.uv
  unfold Diagonal at hu hv huv
  have h₀ := ((hu.scale 2).sub (hv.scale (-2))).sub huv
  exact h₀.transport (by intro i; unfold adj; ring) (by norm_num)

/-- BX02, equation (6), via the four mixed GL₃ × GL₅ terms. -/
theorem DiagonalLaws.mixed (h : DiagonalLaws l w x y) :
    Mean l w (fun i => (x i - y i) ^ 2 * (x i + y i - 3)) 0 := by
  have h₁ := (polarize h.u h.p h.up).sub (polarize h.u h.q h.uq)
  have h₂ := (polarize h.v h.p h.vp).sub (polarize h.v h.q h.vq)
  exact (h₁.sub h₂).transport (by intro i; unfold adj fourth; ring) (by norm_num)

end GL2Mismatch
end
