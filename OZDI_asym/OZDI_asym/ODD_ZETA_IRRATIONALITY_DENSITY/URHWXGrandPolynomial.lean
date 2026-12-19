import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandRoots
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandReflection
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Recover the full expansion from the same finite polynomials

The three approximation inputs are stated on polynomials. They concern
values and derivatives at opposite anchors, the roots inside fixed disks,
and an inverse-square tail outside those disks. Neither the full series
nor an equality involving the arithmetic reading is an input.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

open Filter RootWindow
open scoped Topology

private theorem sum_balanced (b : ℝ) (s : Multiset ℂ) :
    total (balanced b) s =
      (((s.map fun z => 1 / ((b : ℂ) - z)).sum).re -
        ((s.map fun z => 1 / (-(b : ℂ) - z)).sum).re) / 2 := by
  rw [total_apply]
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    simp only [Multiset.map_cons, Multiset.sum_cons, Complex.add_re, balanced]
    ring

/-- Finite logarithmic derivative subtraction, including repeated roots. -/
theorem polynomial_identity (p : Polynomial ℂ) (b : ℝ)
    (hp : p.eval (b : ℂ) ≠ 0) (hm : p.eval (-(b : ℂ)) ≠ 0) :
    total (balanced b) p.roots =
      ((p.derivative.eval (b : ℂ) / p.eval (b : ℂ)).re -
       (p.derivative.eval (-(b : ℂ)) / p.eval (-(b : ℂ))).re) / 2 := by
  rw [(IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero hp,
    (IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero hm, sum_balanced]

/-- Subtracting before taking absolute values is essential. -/
theorem balanced_bound {b : ℝ} (hb : 0 < b) (z : ℂ) (hz : 2 * b ≤ ‖z‖) :
    |balanced b z| ≤ (2 * b) * (1 / ‖z‖^2) := by
  have hn : ‖(b : ℂ)‖ = b := by rw [Complex.norm_real, Real.norm_of_nonneg hb.le]
  have h₁ : (b : ℂ) - z ≠ 0 := sub_ne_zero.mpr (by
    intro he
    rw [← he, hn] at hz
    linarith)
  have h₂ : -(b : ℂ) - z ≠ 0 := sub_ne_zero.mpr (by
    intro he
    rw [← he, norm_neg, hn] at hz
    linarith)
  have he : 1 / ((b : ℂ) - z) - 1 / (-(b : ℂ) - z) =
      -((b : ℂ) / (z^2 - (b : ℂ)^2) + (b : ℂ) / (z^2 - (b : ℂ)^2)) := by
    rw [div_sub_div _ _ h₁ h₂, ← add_div, ← neg_div]
    congr 1 <;> ring
  have hd : ‖z‖^2 / 2 ≤ ‖z^2 - (b : ℂ)^2‖ := by
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [norm_pow, norm_pow, hn]
    nlinarith [pow_le_pow_left₀ (by positivity) hz 2]
  have hp : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz
  have hq : balanced b z = -((b : ℂ) / (z^2 - (b : ℂ)^2)).re := by
    rw [balanced, ← Complex.sub_re, he, Complex.neg_re, Complex.add_re]
    ring
  rw [hq, abs_neg]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_div, hn]
  exact (div_le_div_of_nonneg_left hb.le (by positivity) hd).trans_eq (by ring)

private theorem total_bound {b : ℝ} (hb : 0 < b) (s : Multiset ℂ)
    (h : ∀ z ∈ s, 2 * b ≤ ‖z‖) :
    |total (balanced b) s| ≤ (2 * b) * total (fun z => 1 / ‖z‖^2) s := by
  simp only [total_apply]
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have hs : ∀ z ∈ s, 2 * b ≤ ‖z‖ := fun z hz => h z (Multiset.mem_cons.mpr (.inr hz))
    simp only [Multiset.map_cons, Multiset.sum_cons, mul_add]
    exact (abs_add_le _ _).trans (add_le_add (balanced_bound hb a ha) (ih hs))

variable {Z : ℂ → Prop} {D : Completion Z} {E : EulerData}

/-- Convergence at a point of the polynomial and its first derivative. -/
def JetLimit (D : Completion Z) (E : EulerData) (x : ℂ) : Prop :=
  Tendsto (fun X => (E.poly X).eval x) atTop (𝓝 (D.H x)) ∧
  Tendsto (fun X => (E.poly X).derivative.eval x) atTop (𝓝 (deriv D.H x))

def AnchorLimits (D : Completion Z) (E : EulerData) : Prop :=
  ∀ j, JetLimit D E (oddAnchor j : ℂ) ∧ JetLimit D E (-(oddAnchor j : ℂ))

/-- The remnant estimate is independent of the anchor and of the marks. -/
def SmallTail (W : ∀ N, RootWindow D E N) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ᶠ X in atTop,
    total (fun z => 1 / ‖z‖^2) ((W N).rest X) ≤ ε

theorem finite_full_limit (jets : AnchorLimits D E) (j : ℕ) :
    Tendsto (fun X => total (balanced (oddAnchor j)) (E.poly X).roots) atTop (𝓝 (D.full j)) := by
  obtain ⟨⟨hp, hp'⟩, ⟨hm, hm'⟩⟩ := jets j
  have hpL := (Complex.continuous_re.tendsto _).comp (hp'.div hp (D.anchor_nonzero j))
  have hmL := (Complex.continuous_re.tendsto _).comp (hm'.div hm (D.neg_anchor_nonzero j))
  have hl := (hpL.sub hmL).div_const 2
  rw [D.opposite j] at hl
  have he : ((deriv D.H (oddAnchor j : ℂ) / D.H (oddAnchor j : ℂ)).re - -D.full j) / 2 =
      D.full j := by
    unfold Completion.full
    ring
  rw [he] at hl
  refine hl.congr' ?_
  filter_upwards [hp.eventually_ne (D.anchor_nonzero j),
    hm.eventually_ne (D.neg_anchor_nonzero j)] with X hx hy
  exact (polynomial_identity (E.poly X) (oddAnchor j) hx hy).symm

theorem balanced_continuous (j : ℕ) (i : D.Root) :
    ContinuousAt (balanced (oddAnchor j)) i.val := by
  have hp : (oddAnchor j : ℂ) - i.val ≠ 0 :=
    sub_ne_zero.mpr (fun he => D.anchor_nonzero j (he.symm ▸ i.property))
  have hm : -(oddAnchor j : ℂ) - i.val ≠ 0 :=
    sub_ne_zero.mpr (fun he => D.neg_anchor_nonzero j (he.symm ▸ i.property))
  unfold balanced
  fun_prop (disch := first | assumption | norm_num)

theorem inside_limit {N : ℕ} (W : RootWindow D E N) (j : ℕ) :
    Tendsto (fun X => ∑ i ∈ W.sites, ∑ k : Fin (D.mass i),
        balanced (oddAnchor j) (W.root i k X)) atTop
      (𝓝 (∑ i ∈ W.sites, D.pair j i)) := by
  refine tendsto_finsetSum W.sites (fun i hi => ?_)
  have he : D.pair j i =
      ∑ _ : Fin (D.mass i), balanced (oddAnchor j) i.val := by
    simp [Completion.pair, nsmul_eq_mul]
  rw [he]
  exact tendsto_finsetSum Finset.univ (fun k _ =>
    (balanced_continuous j i).tendsto.comp (near_limit i.val (W.root i k) (W.near i hi k)))

variable (W : ∀ N, RootWindow D E N)

theorem sites_grow : Tendsto (fun N => (W N).sites) atTop atTop := by
  refine tendsto_atTop.2 (fun s => ?_)
  change ∀ᶠ N in atTop, ∀ i ∈ s, i ∈ (W N).sites
  refine (eventually_all_finset s).mpr (fun i _ => ?_)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |i.val.im|)] with N hN
  exact (W N).covers i (by linarith)

theorem disk_limit (jets : AnchorLimits D E) (tail : SmallTail W) (j : ℕ) :
    Tendsto (fun N => ∑ i ∈ (W N).sites, D.pair j i) atTop (𝓝 (D.full j)) := by
  have hb := oddAnchor_pos j
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := (ε / 2) / (2 * oddAnchor j)
  have hδ : 0 < δ := by
    unfold δ
    positivity
  filter_upwards [tail δ hδ, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2 * oddAnchor j))] with N ht hN
  have hl := ((finite_full_limit jets j).sub (inside_limit (W N) j)).abs
  rw [Real.dist_eq, abs_sub_comm]
  refine lt_of_le_of_lt (le_of_tendsto hl ?_) (half_lt_self hε)
  filter_upwards [ht, (W N).partition, (W N).decompose] with X hs hp hd
  rw [hd (balanced (oddAnchor j)), add_sub_cancel_left]
  refine (total_bound hb _ (fun z hz => ?_)).trans ?_
  · exact hN.trans ((le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 3)).trans (hp.1 z hz))
  · exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity : 2 * oddAnchor j ≠ 0))

theorem full_of_polynomials (jets : AnchorLimits D E) (tail : SmallTail W) :
    D.FullExpansion := by
  apply D.full_of_pairs
  intro j
  have hl := disk_limit W jets tail j
  have hs : Summable (D.pair j) := by
    refine summable_of_sum_le (c := D.full j) (D.pair_nonneg j) (fun s => ?_)
    apply ge_of_tendsto hl
    filter_upwards [(sites_grow W).eventually (eventually_ge_atTop s)] with N hN
    exact Finset.sum_le_sum_of_subset_of_nonneg hN (fun i _ _ => D.pair_nonneg j i)
  have hsum : Tendsto (fun s : Finset D.Root => ∑ i ∈ s, D.pair j i) atTop
      (𝓝 (∑' i, D.pair j i)) := hs.hasSum
  have he : ∑' i, D.pair j i = D.full j :=
    tendsto_nhds_unique (hsum.comp (sites_grow W)) hl
  rw [← he]
  exact hs.hasSum

end Secondgen.Admission.OddURH.GrandReadout

end
