import ZetaWord.Spine.Kernel
import ZetaWord.Spine.Euler
import ZetaWord.Spine.Digamma

/-! The contribution from harmonic numbers and the inverse gamma factor. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace URHConditional.ZetaWord

open Filter
open scoped Topology

def atom (t : ℝ) (i : ℕ) : ℝ := node i / (t * (t + node i))

theorem atom_positive (t : ℝ) (ht : 0 < t) : Positive (pick (atom t)) := by
  let b (i : ℕ) := 1 / (t + node i)
  let d (i : ℕ) := node i * b i
  have he : pick (atom t) = fun i j =>
      (b i * b j + b i * b j * cauchy i j) + (2 / t) * (d i * d j * cauchy i j) := by
    funext i j
    dsimp only [pick, atom, b, d, cauchy, node]
    field_simp <;> ring
  rw [he]
  exact ((outer_positive b).plus (cauchy_positive.diagonal b)).plus
    ((cauchy_positive.diagonal d).scale (2 / t) (by positivity))

def archConst : ℝ := (Real.eulerMascheroniConstant + Real.log Real.pi) / 2

theorem archConst_pos : 0 < archConst := by
  unfold archConst
  have hg : 0 < Real.eulerMascheroniConstant := by
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hl := Real.log_pos (show 1 < Real.pi by linarith [Real.pi_gt_three])
  positivity

def evenTerm (n i : ℕ) : ℝ :=
  (node i / 2) / (((n : ℝ) + 1) * ((n : ℝ) + 1 + node i / 2))

theorem evenTerm_half (n i : ℕ) :
    evenTerm n i / 2 = atom (((2*n+1 : ℕ) : ℝ) + 1) i := by
  unfold evenTerm atom node
  push_cast
  field_simp <;> ring

def archPart (b : ℝ) (i : ℕ) : ℝ :=
  b * (URHConditional.harmonic (6+i) : ℝ) -
    (Complex.digamma ((node i : ℂ) / 2 + 1)).re / 2 + Real.log Real.pi / 2

def archPartial (b : ℝ) (N i : ℕ) : ℝ :=
  archConst + b * (∑ n ∈ Finset.range (2*N), atom ((n : ℝ) + 1) i) -
    (∑ n ∈ Finset.range N, evenTerm n i) / 2

theorem archPartial_positive (b : ℝ) (hb : 1 ≤ b) (N : ℕ) :
    Positive (pick (archPartial b N)) := by
  induction N with
  | zero =>
    have h : archPartial b 0 = fun _ => archConst := by
      funext i
      simp [archPartial]
    rw [h]
    exact pick_const _ archConst_pos.le
  | succ N ih =>
    have he : archPartial b (N+1) = fun i =>
        (archPartial b N i + b * atom (((2*N : ℕ) : ℝ) + 1) i) +
        (b-1) * atom (((2*N+1 : ℕ) : ℝ) + 1) i := by
      funext i
      unfold archPartial
      rw [show 2*(N+1) = 2*N+1+1 by omega,
        Finset.sum_range_succ (fun n => atom ((n : ℝ) + 1) i) (2*N+1),
        Finset.sum_range_succ (fun n => atom ((n : ℝ) + 1) i) (2*N),
        Finset.sum_range_succ (fun n => evenTerm n i) N, ← evenTerm_half N i]
      ring
    rw [he]
    have h₀ := atom_positive (((2*N : ℕ) : ℝ) + 1) (by positivity)
    have h₁ := atom_positive (((2*N+1 : ℕ) : ℝ) + 1) (by positivity)
    exact pick_add (pick_add ih (pick_scale h₀ b (by linarith)))
      (pick_scale h₁ (b-1) (sub_nonneg.mpr hb))

theorem archPartial_limit (b : ℝ) (i : ℕ) :
    Tendsto (fun N => archPartial b N i) atTop (𝓝 (archPart b i)) := by
  have h2 : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro N
    filter_upwards [eventually_ge_atTop N] with n hn
    omega
  have hh : HasSum (fun n : ℕ => atom ((n : ℝ) + 1) i)
      (URHConditional.harmonic (6+i) : ℝ) := by
    simpa only [atom, node, Nat.cast_add, Nat.cast_ofNat] using harm_series (6+i)
  have he : HasSum (fun n : ℕ => evenTerm n i)
      ((Complex.digamma ((node i : ℂ) / 2 + 1)).re + Real.eulerMascheroniConstant) := by
    have hn : 0 ≤ node i / 2 := by unfold node; positivity
    simpa only [evenTerm, Complex.ofReal_div, Complex.ofReal_ofNat] using
      arch_series_nonneg (node i / 2) hn
  have hl := ((tendsto_const_nhds (x := archConst)).add
    ((hh.tendsto_sum_nat.comp h2).const_mul b)).sub
      (he.tendsto_sum_nat.div_const (2 : ℝ))
  have eid : archConst + b * (URHConditional.harmonic (6+i) : ℝ) -
       ((Complex.digamma ((node i : ℂ) / 2 + 1)).re + Real.eulerMascheroniConstant) / 2 =
       archPart b i := by unfold archPart archConst; ring
  rw [eid] at hl
  exact hl

/-- Pairing odd and even indices works for every real bias b ≥ 1. -/
theorem arch_positive (b : ℝ) (hb : 1 ≤ b) : Positive (pick (archPart b)) := by
  refine positive_limit (l := (atTop : Filter ℕ))
    (fun N => pick (archPartial b N)) (archPartial_positive b hb) ?_
  intro i j
  exact ((archPartial_limit b i).add (archPartial_limit b j)).div_const
    (11 + (i : ℝ) + (j : ℝ))

end URHConditional.ZetaWord
end
