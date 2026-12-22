import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT.Spine.Reflection

/-!
# The polynomial limit for an arbitrary real shift

The germ estimate gives the two jets at ±a. The inverse-square estimate
on the remaining roots does not depend on the choice of a. This generalizes
the odd-anchor proof of URHWXGrandPolynomial without changing its polynomial
sequence, growth envelope or root windows.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

open Filter RootWindow
open scoped Topology

private theorem rr_total_bound {b : ℝ} (hb : 0 < b) (s : Multiset ℂ)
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

theorem rr_finite_limit (a : ℝ) (ha : 1/2 < a) (jets : ∀ x : ℂ, JetLimit D E x) :
    Tendsto (fun X => total (balanced a) (E.poly X).roots) atTop (𝓝 (D.rrFull a)) := by
  obtain ⟨hp, hp'⟩ := jets (a : ℂ)
  obtain ⟨hm, hm'⟩ := jets (-(a : ℂ))
  have hpL := (Complex.continuous_re.tendsto _).comp (hp'.div hp (D.rr_ne a ha))
  have hmL := (Complex.continuous_re.tendsto _).comp (hm'.div hm (D.rr_neg_ne a ha))
  have hl := (hpL.sub hmL).div_const 2
  rw [D.rr_opposite a] at hl
  have he : ((deriv D.H (a : ℂ) / D.H (a : ℂ)).re - -D.rrFull a) / 2 =
      D.rrFull a := by
    unfold Completion.rrFull
    ring
  rw [he] at hl
  refine hl.congr' ?_
  filter_upwards [hp.eventually_ne (D.rr_ne a ha),
    hm.eventually_ne (D.rr_neg_ne a ha)] with X hx hy
  exact (polynomial_identity (E.poly X) a hx hy).symm

theorem rr_continuous (a : ℝ) (ha : 1/2 < a) (i : D.Root) :
    ContinuousAt (balanced a) i.val := by
  have hp : (a : ℂ) - i.val ≠ 0 :=
    sub_ne_zero.mpr (fun he => D.rr_ne a ha (he.symm ▸ i.property))
  have hm : -(a : ℂ) - i.val ≠ 0 :=
    sub_ne_zero.mpr (fun he => D.rr_neg_ne a ha (he.symm ▸ i.property))
  unfold balanced
  fun_prop (disch := first | assumption | norm_num)

theorem rr_inside_limit {N : ℕ} (W : RootWindow D E N) (a : ℝ) (ha : 1/2 < a) :
    Tendsto (fun X => ∑ i ∈ W.sites, ∑ k : Fin (D.mass i),
        balanced a (W.root i k X)) atTop
      (𝓝 (∑ i ∈ W.sites, D.rrPair a i)) := by
  refine tendsto_finsetSum W.sites (fun i hi => ?_)
  have he : D.rrPair a i =
      ∑ _ : Fin (D.mass i), balanced a i.val := by
    simp [Completion.rrPair, nsmul_eq_mul]
  rw [he]
  exact tendsto_finsetSum Finset.univ (fun k _ =>
    (rr_continuous a ha i).tendsto.comp (near_limit i.val (W.root i k) (W.near i hi k)))

variable (W : ∀ N, RootWindow D E N)

theorem rr_disk_limit (a : ℝ) (ha : 1/2 < a) (jets : ∀ x : ℂ, JetLimit D E x)
    (tail : SmallTail W) :
    Tendsto (fun N => ∑ i ∈ (W N).sites, D.rrPair a i) atTop (𝓝 (D.rrFull a)) := by
  have hb : 0 < a := lt_trans (by norm_num : (0 : ℝ) < 1/2) ha
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := (ε / 2) / (2 * a)
  have hδ : 0 < δ := by
    unfold δ
    positivity
  filter_upwards [tail δ hδ, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2 * a))] with N ht hN
  have hl := ((rr_finite_limit a ha jets).sub (rr_inside_limit (W N) a ha)).abs
  rw [Real.dist_eq, abs_sub_comm]
  refine lt_of_le_of_lt (le_of_tendsto hl ?_) (half_lt_self hε)
  filter_upwards [ht, (W N).partition, (W N).decompose] with X hs hp hd
  rw [hd (balanced a), add_sub_cancel_left]
  refine (rr_total_bound hb _ (fun z hz => ?_)).trans ?_
  · exact hN.trans ((le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 3)).trans (hp.1 z hz))
  · exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity : 2 * a ≠ 0))

theorem rr_of_polynomials (a : ℝ) (ha : 1/2 < a) (jets : ∀ x : ℂ, JetLimit D E x)
    (tail : SmallTail W) : HasSum (D.rrPole a) (D.rrFull a) := by
  apply D.rr_of_pairs a ha
  have hl := rr_disk_limit W a ha jets tail
  have hs : Summable (D.rrPair a) := by
    refine summable_of_sum_le (c := D.rrFull a) (D.rr_pair_nonneg a ha) (fun s => ?_)
    apply ge_of_tendsto hl
    filter_upwards [(sites_grow W).eventually (eventually_ge_atTop s)] with N hN
    exact Finset.sum_le_sum_of_subset_of_nonneg hN (fun i _ _ => D.rr_pair_nonneg a ha i)
  have hsum : Tendsto (fun s : Finset D.Root => ∑ i ∈ s, D.rrPair a i) atTop
      (𝓝 (∑' i, D.rrPair a i)) := hs.hasSum
  have he : ∑' i, D.rrPair a i = D.rrFull a :=
    tendsto_nhds_unique (hsum.comp (sites_grow W)) hl
  rw [← he]
  exact hs.hasSum

/-- Use the actual Euler polynomials, with windows from the cluster theorem.
There is no full-expansion assumption. -/
theorem Completed.rr_expansion (A : Completed Z) (h : A.OrderBound)
    (a : ℝ) (ha : 1/2 < a) :
    HasSum (A.completion.rrPole a) (A.completion.rrFull a) := by
  have he := A.localEuler
  let windows := fun N => (he.clusters N).window he
  exact rr_of_polynomials windows a ha (fun x => he.germBound.approximation.jet x)
    (he.germBound.smallTail (A.growth h) windows)

end Secondgen.Admission.OddURH.GrandReadout
end
