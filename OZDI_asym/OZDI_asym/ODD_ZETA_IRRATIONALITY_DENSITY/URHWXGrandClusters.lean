import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandEuler

/-!
# The local Euler bound supplies the shrinking-window rate

For a compact disk the error of the polynomial is exponentially small
in its degree up to a linear factor. At a root approaching a zero of
order m, multiply the error by d^m and use the analytic factorization
at that zero. This removes any quantitative separation requirement
from the local counting input.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

open Filter Metric
open scoped Topology

variable {Z : ℂ → Prop} {D : Completion Z} {E : EulerData}

namespace Taylor

theorem remainder (D : Completion Z) {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B)
    (hb : ∀ w ∈ sphere (0 : ℂ) (2*R), ‖D.shifted w‖ ≤ B)
    (d : ℕ) (z : ℂ) (hz : ‖z - 5/2‖ ≤ R) :
    ‖D.H z - truncation D.shifted d z‖ ≤ B * (1/2)^d := by
  let f := fun k => term D.shifted k z
  have hh (k : ℕ) : ‖f k‖ ≤ B * (1/2)^k :=
    half_bound hR hB D.shifted_diff hb k z hz
  have hs : Summable f :=
    Summable.of_norm_bounded (summable_geometric_two.mul_left B) hh
  have he : ∑' k, f k = D.H z := by
    simpa only [f, term, sub_zero, Completion.shifted, add_sub_cancel] using
      Complex.taylorSeries_eq_of_entire' D.shifted_diff 0 (z - 5/2)
  have ht := hs.sum_add_tsum_nat_add (d+1)
  rw [he] at ht
  have htail : D.H z - truncation D.shifted d z = ∑' k, f (k + (d+1)) :=
    sub_eq_iff_eq_add'.mpr ht.symm
  rw [htail]
  have hgeo : HasSum (fun k : ℕ => B * (1/2)^(k + (d+1))) (B * (1/2)^d) := by
    have hg := hasSum_geometric_two.mul_left (B * (1/2)^(d+1))
    have heq : B * (1/2)^(d+1) * 2 = B * (1/2)^d := by
      rw [pow_succ]
      ring
    rw [heq] at hg
    refine hg.congr_fun (fun k => ?_)
    rw [pow_add]
    ring
  exact tsum_of_norm_bounded hgeo (fun k => hh (k + (d+1)))

end Taylor

namespace LocalEuler

/-- At a moving polynomial zero in a fixed disk, every fixed power of
the degree times the norm of the completion tends to zero. -/
theorem root_error (h : LocalEuler D E) {u : ℕ → ℂ} {z : ℂ}
    (hu : Tendsto u atTop (𝓝 z))
    (hp : ∀ᶠ X in atTop, (E.poly X).eval (u X) = 0) (m : ℕ) :
    Tendsto (fun X => (scale X)^m * ‖D.H (u X)‖) atTop (𝓝 0) := by
  obtain ⟨C, _, hc⟩ := h.germBound.estimate
  let R := ‖z - 5/2‖ + 1
  have hR : 0 < R := by
    unfold R
    positivity
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℂ) (2*R)).exists_bound_of_continuousOn
    D.shifted_diff.continuous.continuousOn
  have hb : ∀ w ∈ sphere (0 : ℂ) (2*R), ‖D.shifted w‖ ≤ max 0 B :=
    fun w hw => (hB w hw).trans (le_max_right _ _)
  have hpow (k : ℕ) : Tendsto (fun X => (scale X)^k * (1/2 : ℝ)^degree X) atTop (𝓝 0) :=
    (tendsto_pow_const_mul_const_pow_of_lt_one k
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).comp degree_grows
  have hlim := ((hpow (m+1)).const_mul C).add ((hpow m).const_mul (C + max 0 B))
  rw [mul_zero, mul_zero, zero_add] at hlim
  have hz : ∀ᶠ X in atTop, ‖u X - 5/2‖ < R :=
    (hu.sub_const (5/2)).norm.eventually (gt_mem_nhds (lt_add_one _))
  refine squeeze_zero' (Eventually.of_forall (fun X =>
    mul_nonneg (pow_nonneg (scale_nonneg X) _) (norm_nonneg _))) ?_ hlim
  filter_upwards [hc, hp, hz, scale_grows.eventually (eventually_ge_atTop R)] with X he hx hr hd
  have ho : R ≤ outerRadius X := by
    unfold outerRadius
    linarith
  have hu₁ := he (u X) (hr.le.trans ho)
  rw [hx, zero_sub, norm_neg] at hu₁
  have hu₂ := Taylor.remainder D hR (le_max_left _ _) hb (degree X) (u X) hr.le
  have hu₃ := (norm_sub_norm_le (D.H (u X))
    (Taylor.truncation D.shifted (degree X) (u X))).trans hu₂
  refine (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp hu₃)
    (pow_nonneg (scale_nonneg X) m)).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hu₁)
    (pow_nonneg (scale_nonneg X) m)).trans_eq ?_
  rw [pow_succ]
  ring

theorem resolved (h : LocalEuler D E) (i : D.Root) (u : ℕ → ℂ)
    (hu : Tendsto u atTop (𝓝 i.val))
    (hp : ∀ᶠ X in atTop, (E.poly X).eval (u X) = 0) :
    ∀ᶠ X in atTop, scale X * ‖u X - i.val‖ ≤ 1 := by
  have hn : analyticOrderAt D.H i.val ≠ ⊤ := by
    intro ht
    have he := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero i.val D.entire.analyticAt).mp ht
    exact D.anchor_ne (congrFun he (5/2))
  obtain ⟨g, hg, hg0, he⟩ :=
    ((D.entire.analyticAt i.val).analyticOrderNatAt_eq_iff hn (n := D.mass i)).mp rfl
  have hl := h.root_error hu hp (D.mass i)
  have ht : Tendsto (fun X => ‖g (u X)‖) atTop (𝓝 ‖g i.val‖) :=
    (hg.continuousAt.tendsto.comp hu).norm
  filter_upwards [hu.eventually he, hl.eventually_lt ht (norm_pos_iff.mpr hg0)] with X hx hlt
  by_contra! hbig
  have hpow := one_le_pow₀ (n := D.mass i) hbig.le
  rw [hx, smul_eq_mul, norm_mul, norm_pow, ← mul_assoc, ← mul_pow] at hlt
  exact hlt.not_ge (le_mul_of_one_le_left (norm_nonneg _) hpow)

end LocalEuler

/-- Qualitative local multiplicity data. Inside a fixed disk the branches
need only converge. No speed of convergence or choice across disks is
required. Each branch is counted once in the multiset partition. -/
structure Clusters (D : Completion Z) (E : EulerData) (N : ℕ) where
  sites : Finset D.Root
  covers : ∀ i : D.Root, |i.val.im| < (N : ℝ) + 1 → i ∈ sites
  root : ∀ i : D.Root, Fin (D.mass i) → ℕ → ℂ
  converges : ∀ i ∈ sites, ∀ k, Tendsto (root i k) atTop (𝓝 i.val)
  rest : ℕ → Multiset ℂ
  partition : ∀ᶠ X in atTop,
    (∀ z ∈ rest X, (N : ℝ) + 3 ≤ ‖z‖) ∧
    (E.poly X).roots =
      (∑ i ∈ sites, (Finset.univ : Finset (Fin (D.mass i))).val.map (fun k => root i k X)) + rest X

def Clusters.window {N : ℕ} (W : Clusters D E N) (h : LocalEuler D E) : RootWindow D E N where
  sites := W.sites
  covers := W.covers
  root := W.root
  rest := W.rest
  partition := W.partition
  near := by
    intro i hi k
    refine h.resolved i (W.root i k) (W.converges i hi k) ?_
    filter_upwards [W.partition] with X hp
    change (E.poly X).IsRoot (W.root i k X)
    apply Polynomial.isRoot_of_mem_roots
    rw [hp.2]
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_sum.mpr
      ⟨i, hi, Multiset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩))

end Secondgen.Admission.OddURH.GrandReadout

end
